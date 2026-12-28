import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15deb4566)) (leaf 0x1762b45588b)) (.fork (leaf 0x1aa1d42a815) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0xea19431825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1568fc)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f43d875) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x16f6d729e)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21642b855) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2744d893) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3382f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e478881)) (.fork (leaf 0x15629451883) (leaf 0x14ee9628c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 49 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1656c3584)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1ae17c2b853) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d439855) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14622c41803) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a6ed2a4)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xf61742d84b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ce31c53867)) (.fork (leaf 0x19e27c4888f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a233448851)) (.fork (leaf 0x1021c43786d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1a5) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x161ebc296)) (leaf 0x17a2b45582d)) (.fork (leaf 0xbe1642b847) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be35c69857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1a432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2b3)) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6384f)) (.fork (leaf 0xf61ac3184b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be2844f81f) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x151872)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1b21642b819) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5b036)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1696cb594)) (leaf 0x1762d459893)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf21dc39857) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1a232462889)) (.fork (leaf 0xde1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10e1ed)) (.fork (leaf 0x10d197) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5589b)) (.fork (leaf 0xc217c2781f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc214427849) (leaf 0x110a1f)) (.fork (leaf 0x1422744c821) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1816fb2a8)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1151dd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3346288d)) (.fork (leaf 0xf21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a2544681d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023045e8b9)) (.fork (leaf 0xe619c31843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b635469853)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15eeb656a)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61ec39833) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xea1b434865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a25449815) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1578fe)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021f43a85d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61bc3584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2844f897) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1508f0)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b21642b855) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d893) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f851) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae15429843) (leaf 0x87)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 49 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1686c929a)) (leaf 0x16e2d459893)) (.fork (leaf 0x1ae15c29817) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d432855) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x121892))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f22e45a839)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e6394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1101f7)) (.fork (leaf 0x1822844f89d) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17def42a6)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1b617c2d853) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3446684d)) (.fork (leaf 0xd219c32829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe619431823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239c728c9)) (.fork (leaf 0x11018f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c434851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14c868)) (leaf 0x15a2944682d)) (.fork (leaf 0xee1642b817) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e324638c3)) (.fork (leaf 0xea1b432845) (leaf 0x120810))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x10e195) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bb)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742a84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d639c728e3)) (.fork (leaf 0x2022043f879) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1776e72a2)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1b21642a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43a839) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d636c6584b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619c32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x10e18d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 56 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16c6d129c)) (leaf 0x1e62d459893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219c23827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1422644a889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e63ac71863)) (.fork (leaf 0x15623445883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b42682d) (leaf 0x129822))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844e821) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c237c6789f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3344684d)) (.fork (leaf 0xe21a432849) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3ac6586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc31833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xda1341680d)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15e6b5568)) (leaf 0x1d62b45588b)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e61ec39863) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1aa334628c3)) (.fork (leaf 0xca18c22825) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x188f0a2ac)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21742d855) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021f43d85d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43582b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1706d929e)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1dc33863) (leaf 0x123816))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778ed)) (.fork (leaf 0x17627c4e89b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2444688b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc35867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x85)) (.fork (leaf 0x15629c51883) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x165ec4586)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xee15c29817) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439855) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x153876)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a433865) (leaf 0x12589a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744d88d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619431823) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1626bd296)) (leaf 0x1da2c45682d)) (.fork (leaf 0xb215c23817) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x10f1c5)) (.fork (leaf 0xd219422825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2b7)) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021fc3783f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x176ee62a2)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc21642a819) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d636c658c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17627c4d893) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c71867)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1a233c48851)) (.fork (leaf 0xde19c2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb615429813) (leaf 0x79072)) (.fork (leaf 0x16a29451825) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 56 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14e8ec)) (leaf 0x1762d459833)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6989b)) (.fork (leaf 0xf21dc33857) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b234464889)) (.fork (leaf 0xee1a433827) (leaf 0x122814))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2d857) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227448821) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15587a)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf616c2984b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a433849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1c61cc33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac718ab)) (.fork (leaf 0x14224446889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635469893)) (.fork (leaf 0xf61d439833) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1616bb296)) (leaf 0x15a2ac5288d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x18c7112ae)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742d855) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43685d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1736df2a0)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xf21642b849) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1762744d88b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1021842e821) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da39452865)) (.fork (leaf 0x19a2744888d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5702e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x168eca592)) (leaf 0x16e2d459833)) (.fork (leaf 0x1ae17c2b847) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x19231c62889)) (.fork (leaf 0xee1bc34867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc217c2b84f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1d639c718c3)) (.fork (leaf 0x15224444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x154878)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xbe16c2581b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3446684d)) (.fork (leaf 0xe21a433849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2744d81d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2023045f8b9)) (.fork (leaf 0xd619c31843) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1322240c809)) (.fork (leaf 0x10d1a7) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x164ec2298)) (leaf 0x17a2b44682d)) (.fork (leaf 0x1ae1642b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2bf)) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x20220438861) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x152874)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e434839) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3346584d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xce19431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13e2444788b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c234466891)) (.fork (leaf 0x10716f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 57 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14f86e)) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1dc39837) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e3346588b)) (.fork (leaf 0xee1bc33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1722844c889) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da39471865)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x10e1a1) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda19431845) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61d439833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5294)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2744a893) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021f43d86d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16fed829e)) (leaf 0x1e62dc59893)) (.fork (leaf 0xb215c2a849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc39867) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d636c668cb)) (.fork (leaf 0xee19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2444688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe214426811) (leaf 0x5)) (.fork (leaf 0x1c629451883) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x165ec4298)) (leaf 0x1622b454831)) (.fork (leaf 0xae14c23817) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a81d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1b435865) (leaf 0x128820))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17aeee2a4)) (leaf 0x1722dc53897)) (.fork (leaf 0x1b61742d84b) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744d895) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619431843) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e27c4788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11620c05803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x161ebc576)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xee17c2c857) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ca1d434865) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2744a815) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2b5)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xba16c2681d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ec35863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1518f2)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xc21642a849) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021e43b839) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce19c23827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b62744d81b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10218428821) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2744680d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e86c)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1161ed)) (.fork (leaf 0x110197) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c22844e891) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x181efc2a8)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3346284d)) (.fork (leaf 0xf21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c31823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61d439853) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b8e6)) (leaf 0x17a2b4558a5)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea35462855)) (.fork (leaf 0xe618c29833) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1a432845) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x18bf102ae)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43a83d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x172ede2a0)) (leaf 0x1722d452895)) (.fork (leaf 0xc21642b849) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee19c2b837) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62744d893) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842e851) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4e01c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x168eca29a)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xbe15c23817) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d432855) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13224444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be33c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e6f52a6)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf617c2d84b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1161bf)) (.fork (leaf 0xe61ac33863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c728a9)) (.fork (leaf 0x11518f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c434831) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12222408809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14c8e8)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee35c63897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1b432825) (leaf 0x120890))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2644b893) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2bd)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742a81d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x2022043c871) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1be27c4b81f) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1776e75cc)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21642a819) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e434859) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da374668cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xce19431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x10f18d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1a233464851)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(prev h 56 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16ced229c)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1dc39857) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ce1a433827) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722644a889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d2394718c5)) (.fork (leaf 0x13623c45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1857032aa)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c634c61883)) (.fork (leaf 0xea1b432863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16626c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb6294)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec39853) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca19431825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15787e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc21742d84d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021f43d83d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc35863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2844f897) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x150870)) (leaf 0x1e62ec59893)) (.fork (leaf 0xb215c2a819) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc33857) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d63346588b)) (.fork (leaf 0x1ce19c31847) (leaf 0x123896))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfe17c2781f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7)) (.fork (leaf 0x1662ac51883) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 49 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14d86a)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc32855) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e31c61847)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x121812))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2d857) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e6394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de37c6788f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1538f6)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b61742d81b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3446688d)) (.fork (leaf 0xd219c32849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe619431843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10d18f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1626bd578)) (leaf 0x1da2b45288d)) (.fork (leaf 0x1ae1642b847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1151c5)) (.fork (leaf 0x1ca1a432825) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2b9)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023846e8d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x176ee65ca)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21642a849) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43a859) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d636c6588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x124898))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2d44e83d)) (.fork (leaf 0xd619c32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ce38c63867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 56 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16bed029c)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc2b837) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x122894))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1762cc5583b)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1da1b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844e821) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1558fa)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b616c2984b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a433829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c631461883)) (.fork (leaf 0xe61ac31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1a224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1616bb574)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca354648c5)) (.fork (leaf 0xea1a432845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18ff1862e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x173ee02a0)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b21642b849) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1b62744d88b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021842c851) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5a034)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1696cb29a)) (leaf 0x1762d4598a3)) (.fork (leaf 0xee15c23817) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b232463889)) (.fork (leaf 0xde1a433847) (leaf 0xce595242))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d639c718a3)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f821) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1548f8)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da374668c5)) (.fork (leaf 0xe21a433829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x2023045f8a1)) (.fork (leaf 0xd619c31823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1b635469893)) (.fork (leaf 0xee1d439833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea15429815) (leaf 0x15222414809)) (.fork (leaf 0x1101a7) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1656c3298)) (leaf 0x1da2b44682d)) (.fork (leaf 0xbe15c29847) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21d439865) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x63e)) (leaf 0x1822e45a839)) (.fork (leaf 0xba1542681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ce394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1528f4)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b61742d853) (leaf 0x20238440861))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e42c839) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c619c32863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e2444788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e234466891)) (.fork (leaf 0x108a0f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e1a5) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(finish h)⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f8ee)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c31847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea394718c5)) (.fork (leaf 0x15626c45883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc60881)) (.fork (leaf 0x14e29451883) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15687c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10817b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d638c6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6442aa444f97aa20dc21fcb7516b910c60bd842a885f0a6c3e787ff0f9110b61618c37057910ae223844304dd109e10d8bcc884726cc64e89b688432dd45bb8404883b2d845ea441b95622acc133441992a62cf44d7441389b21872200ca57149e2f821f4c3e707d2098a1fec35904c50fde5e88641013e09d21fac145028e09ba1f1c3e507c6098a1f9cbd104fe309c13d43f197a60fac24f826306260dfa1f7c3d507a2098a1f5c49f076f023408343b5893e0244083434193c60d021d9c3a7075a09ba1d8d08f213d0ce619c8edc87570ce476d43a986723b621d2c3391dad068e0d18df08747068c6f743a1834637b21cfc1a31bd50e760d18de885e30bc46f1439b85e237821cac2f11bbd0e4e1788ddc87230bc46ed42f385e637121c7c2f31b850e361798dc087130bcc6df437b85e636f21bcc00b1b690dde1848d5e86eb0c246ae43738612356a1b8c3091ab10dbe17c8d3c86030c04696436d860234aa181c3031a3d0c461818d1c85eb343c18882f51a010dae1888cfc86d32f243f54367978a1f721b2cbc50e2d0d2e5e486e486932f1436a4347948632945234345814a130409b434393f20d0653d8a40867f1d7445e433d87be098a056c0ad04c50cee149870713de1bfa19cced100023b4a182c21717990bfe09b802b02790bf655a8ab704cd0bde5e9837f00b60e1a179cdb9053636ea178cdd71bb2064e0c98bcc85c3371c6108dc885b337cc6fa81c71799068e6f282a11bcd048e6d28da3183635ea08cc1191b1d002e0058d9f1b1e068c00583070612367c0918d4f1abe35c4005830905f2367c0918da11b0e36246bd8d6d1aba0ce46a641a39ac6305c6b241239b1e35146058d4680170cec09183091ac20c1c6a983051a860c0469981a305c20bc417982f705b2002c84e909b1985002e0058cd085b30b6466f42f785fa33a2179c2f719ed0bc61798d0685c30b8468b41a385fe3492091c309060e0be418083031aea35dc6b18d651abe353c6a88d451a7e34b468f812305ea0bc467f8d0119f633bc0d18cec8247343c0918d0886770c2418382f91b1636346bd832f1ae2357c6a883399a7a34d46028d36865f35ec6b18c131ac90c461888ceb050e33b2188c2f119dd0c266aa829d1aad0c1e17c83051a810be6183830905f20bd41788d111a26342c67f8d0119f633bc0d08cec86130c0c6904307860234ba182c30506060bfc6914305860234c2181cd190006346a180cd27052634a217fc2e105f23452170c2f305c23412179c2f705e633d217bc2fd05ee339a17ec2fd05fe426c84c8cc085ff002c66742fd85b2337217cc2e105ea340a170c2f305c233ca179c2f705e6339217bc2f705f2426484b8cbe85f3002c66642f785b2336a17ac2e105e233c2170c2f305c2338a179c2f305ea425c84a8cbc85eb002c66542f385b23362178c2e119c20bc41799093212232e2179c00b198d0bc616c8cd485c30b841789095212632ea178c00b19910b8666b82d9978e334a005cbc3198900260048c6f00150ace0048c6d00150ab60048c6b00150aa60048c6900150a960048c5f0015001e0048c3d001500160028bf1000d0a860028bef000d0a760028bed000d000e0028beb000d00060008be900050a6e0008be700050a4e0008be500050a1e0008be3000509ce5e48bc517b909be5e38bc317b5099e5e28bc917b1098e5e18bc717ad09860058bc10011097e5dd800a84bb2edc005425b9756002a12ccb490015091e5a3800a848b2a5c00542439526002a120c933000d08fe4988006847b23ec00142378fee001a109c7f5000d081e3e3800283e71f0c00141f18f82000a0f7c7bf000507b639d800683cf1bf400141e58df6000a0f1c6f3000d0736378800683971bbc00341bd8dda001a0dbc6bf0005069e35e8002834b1aec00141a38d6e000a0d0c6b50005067e00186a90001067600186a70001066e00186a50001066600186a30001065e00186a100010656001869f000105c6348800882df1a2c004416d8d0200220b5c659001105a632b800882cf1954004415d8bce00220adc5e5001105662f0800882af134c004415589a200220a9c4cb0011050e1a58004826b0d240024133868e0012098c345000904a61a18004824f0d040024125867e0012090c33d0009046e19d8004822f0ce4002411586120002081c30700010406182800081fb0c0c00040f98602000207bc2fd000103be17a800881b30bc400440d3834a001205dc1a3000902e60d08004816f067c00240b5833a0012059c19b000902c60cb8004815f065400240ad82e20002055c16d000102a60b58000812b05a4000408582ce0002041c0bb0009020605c800480ff02dc002407d816a001203dc0b3000901e6058800480ef02bc0024075815a0012038c0ab000901be054800480db0214000406b81020002034c07f0001019e03e800080cb01e4000406380ea0002030c0710009017e037800480bb01b4002405b80d60012027c069000901260338004808b0194002402d80c60012015c061000900a602f8004804f00b4000402580560002011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x14365ea861b186e185214ec50d027d02f614e80bc8c3318645ea46118c222f5236cc61b17a91b5e43f8bd08dab21ec5e846d390ae2f3a368c855179d1b3e42d8bce8d9b21f45e846cb90f22f42003c00711e91a3e00088fc85670acc347436983260da2364c00106151b160538bc90e5d1b0600186f88d7f0a6c0b946bd8526021a1bfc37f17a51aee143802e843b08745e646b986fa2f4a1a6c0050699086610c8bcc80e7000c03946b785361f2213cc27917a109ee13d8bd084ef09dc5e842fb800e0bea13ec27d17a11ad61c38bd2870b0e145e9438187022f4a359c2b317691ac65b08bd4801300245de46af96b62f52356c853179d1a5e5b18bd48c272d7c5ea457196ba2f522b6c61317a90e3614986fe86e7002434b43038ada15c45ef40c7871a031c6d68da51b460532063c6ad06e6031c1818d811ace0dc42ed85eb06da0c44318836b19f22fdc67d46ad86e635ec6bf8303018f358c0638d648d5729643a883468d53036c06b82628d4f2f340c2822504411a961758051026d139627282628d47002433886968923018402284908d43017c13746318c623432263c4c720c51a7e263906086e70dcc6cc45eb8bd634e22edc5db1a911a765e9803d00c20e0234dcbd1014a0bac13a4699979e1c3c34acbcf1112215a349cb15163e12e2348cb11162e12e2346cf43075e3d12345ce7b111a39f2344cbcf110e1f5c42d46879f2628947ca468597a60dfc09383808d07001413746819d6e0ba475a467f9d123a2c73d8e7d1cde30e4733467d90ee2f421c1c38317a519be0838c0f0209198e0c8855c812b2f4c1c38bf50705021604a8085060919865e8864b013a09d232fcbd104fa09d42ae80750af9197658d85c68cb710ac32cc3c70916103232bcbcf17aa2d7c43088568cab037433c82c4843f087c5e64653831a2f32324cb6f16d22f82321c7090e06123c083463d96ee0c7c290463b97aa12e45f08b6916bd18de18d85670a4918ce0878bf5021516565e880a508b3192c13a437997a21cac22c43758b9e06c42cf436f8ffe2014133432f975e1b62184c25704aa098a183c8071012099a17cc5d50b290bce14386c085e32f3c42d8c8910ad0b865e78b730fa6214a0d1c9ef13d6099a08cc13b18120502089c44508822f7a072ca4519522902005c2e10c66068c17883011baa0bcc1ba836f00160be418383091b6a368c6db8d63065e044c6b18da31a6a0392089cd3d1aa204646b18da30226351208ccd5f1a9a35746b98d870232366a1b7c36f1ada0de40918d8286eb0de409183751b0e36740058db68c670b646ff42e19c22383c31982e11c0118ce1808dd107360e8c1c7c2d91bf90c061c7863306e6367418083751b1118ce6d983731b2e363c6d88da5183a368a1b9c3011b0a360c197830385ea35a2180c2f506de35ba17ac3730c6618dc18083030c620bd231bc5eb1a7518ce2ed8d4a8c63342402c8d0a8c2f3b0c0038ec48c073bf40028efe8c033c2c4ac8f0c8bff3f3c2628fcc8be740cc2bb90348bdb41fc159908086ef421c004908886eb0dbc6b983770bb60c1c6a7436f86ea17b42f5836e8bdb176c6a645eb9a6a34dc04845e99de20cdc777427584ea2f422f3c47304ce252452045e589ae11822f1cbcf16e61f6c42945e1830e089410f45df979a08a402584268bbb11cc5ad45db9a8a029c6a3421b9e7a3d447a98f431e8a3cdc6288f2e842f2f3410b80b104351766139829d04dd17465ea8b7310562d822e5c00106ae172a2e1c9c70b85173658f8b068b970c5418545c79616329c58345c590b22f3a2e1c9cd04e516fe3a186c70d8116ee5e78b7510a916de4288bce8b630f141de826e8b5f0a241418bde8b5b027413745a99cf639f44548bce867b0f6c19e427f84fe2f422d0c61717a916765ea8b9515562d6a2cdc433024210e22cac3350aa9164e5518aa504cd163e5e9838705ee14a42908135017209ba2c6c11b04dd162646188c7007e04222c3c94b12a2099a02cc0591799160e2d384e30a4115fe26d85230afb159c2b4826e89f30324066826289ef13e427b82628af32c9418f837e89bf137c58245778b6e2f4a2bac17b092d15ae2b4817b0a4915462b4817b0a4d10b617181ad0859153e19685670a8f157c6128558899b0f2c266454594ea2a045f0454394061d7c5204473940611ca29ec74b1406290a29dcaaf155a099a29cce2d1c8514de5418a4c89a7136426944b9971612e229acbcd04423094213453385c60502154d0470552412215dcc330575146616f814088933e4c2248f948a270bac0a0450d980e04ea282cf671ef5140e7ed82a51fb913ee83484fa89ff0b8c09d44fd91022f42156c2ad20e513ee156907089ab2b9c5728be089a7189c30d44a7847a129a268c62917bd133e3a086fe899b189c30a44cb8812310c20544c9a03215ac80d44c7a0ba18b482f42ada0da0ab483744bf88362d6a256c9ff095912e65c98be0896b200c58544b195562c32256c9fd04cd08861108bcc89531d1c5418a44894f07cc13344978a4a310c29344918322172411144899406210c3a586fe890f156c624855c88f727e453d8a4a88e72804133446d855a1982231c61517a90d561aa834f04c5118629085290172159c137445b979a06442e4830487fb0d7c1fe445997a22e6443b4455853620dc3e787c888a3)) (q (ReplayFast.packedGroup 6 0x2e64395837904261b32422c7370eea1ce47da873b0752211242bc88510ad1f9e5e888870fcd21e6383826690ef0244388810690db0ccc2a342e585ca174c1b9485b8b822f7a42cc2e3026d215e4458be090ab3e2c7d0485381121af2428cfa11f69212e48f89b8908f2c5458f8be0908b1cfc7fa838f2006404480f484392562cf44dc43a3a07a175c81f438f8bfe16341568617071e13ec1d145638ac62f7a216c2cb085921064448272906b0b945ef48238e0e0e32408cbdf02920b24085480f8ac617042ae480d91121c8c366480b8e060e3215fc2b918560afa3fdc72707191fe65e8864b03221a6a3fbc0dd05be04da0f6c6ad03da17123fac9d3139e2f82390c72117a1032e06580cf04c51fce46087d7117909ee59b8b11161909e613c8c2304f51fc606580cf0f411fbe31f864d0d5d1f9e3f386d680132cfc0044247956a0bf418382f2848b09141238be084b309343284247848e096458447c38c4e1f0a3f5c1f9183e07fa3f2c31d088610323f1c6850f2e07e23efc90312321a3a3eec4b7018a120a3ebc8010ffa099a3eac4dd09b6098a27acab909ea2f523e8c38118820e123e6c7d90da10d9604883648f9723043e4c80311791c8639088890f8f13f464586cc8f7f2a743df47c58c5a189c309465181a21e2211ac6450ca21aba117c22f046a10aa2fdc5fb0f8509fe5e8827d181a09fa3e1c62d0ae11f064018b1b161d1efe48486fc89cb138c27247bd8f521e5c04784ca8f770c4c36447b98066033c0d786ba8f6f0ccc36444d389a62f523dac17b03f902ae05580a90c211ece5ea86450c221ec6129825104c51ebe5e980370f211eae18b86c88f530894114842a8f4b062c35f47a189e613c4131479b83ea30a40fb4797844a08a4137479581ba12dc241479197a60c7c2da837e8f1b189c30e478985ba0b2c0d682c48f0f00f411481fa8cbb200c32e478397aa2dc455085708f0300d40e486ba8eff1d541c6477d954e2aa4133477b92461a3a3bcc4a117a51dd62248fa08ee3043c60181088edf192c0c785548edb023c085476b9ede3e223b4cf6f1f051d9e7a48f5e8ecb3c7c79943959e3e3ce21b8c37107291d8e7408e948ea73a0474d4743872239aa38cce551cd51ba672a8e7085b30b64721402f805e387a301ce051c3d18060178e188be7381470c45ed8bd6180c74b45eb873a1804741439d872217cc7364391872217b472b439185b217ac72242d980a60e747174053805e0e4470d402f86f60b64703400d801e0034143805306aa00ba043c2930192023412580868bb30f144e589d5077a1762267c9ff0e060a4c41c8727099d1a065d88ba88bd32ec437445db975e1f7a263cbaf0e310bd617a868086d70bd46c9836b0bd236aa1bdc2f506f6176c6ca42a98552131a2ffc5ff098d1d0680b90248e7f4054811473d9fee402239dcff7200d1ce67dc83aa8e6f3e447d347359f1e3e9a399cf911f491cbe7c78fa48e5b3d9c7be471d9e7e3d5238bcf411ea91c5679f8f568e273d047ab470f874a3caa19ccea106711c3675183388e1739e474647099cee3a32382ce791d1d1bfe7268e628017002c71d469f801638e2340cd9306f50bd634082f51ad51a066b38d8086ef41dc1bb43a3a0ea0dda1cdd07720f50e3e83a907a818f031c711436d818e3882005c0c700163892180c36d1c11031e340838f07460e6c06383011ba51a061b68e0c8c630db47054377a0f20dda156d06b0559131e82c84c68c2f415434f42a9a0620aa22ffd02f05511636815858c87573f2c1d543a99f920ea2281cfc70a0617fc7ea45038a063f8a1d2ceed07490e8677583a0873f3ba41cf43959dca0e5219cceb306710e4e758839287133abc1c443719d560dc2301ce7f0c0339a42f9ce530bdb39042f5ce2b073b385c1c8c2d91c050dee6d4836a85b317a416c839d0722372c6d3837a85b30b646fb45e99b22176e6b38d7c862333ec18843b199f20c421bbc3b106ee17b4842437786ee42321d8c3b10bb617b484145db86ee422a154c2a9208a17cc81d42a98552413a2c6c58d208617cc81c458d855241321d5c3ab0bfe3f621d5c5031fcd0ea61d485ff1fad0ea62818fe4874b0e941d485e91df50ea63018f08874b180478b43a187420e942f48ef8874b180c78343a18c023c521cfc39f074217a477b43a18c063c121cfc6011e250e561ca839f0bd23bd21cfc6031e050e563008f1086730ce41ca86811d810e5630b8ece87270eac1c986811d7d0e4e30b8ecc87130ea41c486811d790e2630b8eca86e30e941b886811d750dc630b8ec886db0db41d080c71b9e0e521b6c2d91bf50dae1b5839f07260e246e6436b85b237e2188c3710bb617ac1b6831106d618c21c3caa90fa620dc35b430b80022f4c1c382f70b1a0c2a1becbd3007e0424083837d180216c22dfc36f0b0e099c37185be8dfb00044a4892511f91bee5b98b77063e14a20b9c29b09ba05e40b9463d852602fc04f80868c372dcc31e44cd97aa0f2c31384cd186e186a37cc4cd17a91bde14385be8deb15a42ba46f3852602341e680868de30a6c0df818d02e51bbe14984ce8ddb2e545cc8b9b08a22f42244c29309110d861ad836106851bae21c8c4908751b963af883106751b7621e8c09086d18565e7885b18f62162093c127026a14920d4c2a10ad2061c112817b0351) (q (ReplayFast.packedGroup 6 0x238445e4a39929a2a0c5204a3796fa1aca428cf8b10a20ea251ac94d142d28ce2c98a3192121a3a517cf4318a23d12516c955060d18665ea856d18b2186229dc7610ebe14ea425ca7b109528ae4038aaf160928a65418a59149910664958418944f28541338955148123de3a58703105223da512c1b50372098a0b2cc8f0b6d05862b1816102ca15f2511c13304dd287e5e88e650d1639bc74249719af625c22f0c5e11799286e1a18c8308f528661148200942f292c6418a40824b1554092855c942b27dc4fd826691ef27ec394838c87af0f5c189834f11ed047e08f8770942700d41bf43038292052c18183f48cff3a2c33f8e651cdd093e126824f0d5d13e613184f90d75226636382f2912b225444c8272942327b4507ca591485035606a8a08941b0adc74848a39cf6228c73e4105859607e202dc05b00be0412504c0a10d79281e05f80c104c527265ba89c88d3b1a1434e826e940b3e8480f8fb520220ea44ffc74d2005278661f840893bf17242aa49dd8b9215724edc7610ebe099a4ecc31d13a1275e09b8c0f0271274e5cc8b6493a310346018406939b0c7413749c9863e127c20649c78ef2290a026c04d053927162d589be938720cc5ba8b64935326a45e649c1907e2e5c5b249bf807e07da4decbd3063e163a4dbc34314f6253c2f3421d979a08745fd821e936300ec24f810c930b127c4c240d981b2044a4cdc99b179d26a602589a385d60c12463c8c7007204224cfc17d03f526760528138933720cc2f1452b82f615a42954997827601c409b49938ec211ca4c8c98b05fe166c137498f9e5e3d3c78d8764905b20b41278bd0931b2e5c357498b828a026c09e4989820e01e40844987814a10ca210c31f084126165e9831f0b4a0dfa4c1c1f7016a07e24c0cbd306321ad24bfc14902962f7a0c1c1830d7d25f61e483330f7525ee0a1826e92f32534478497781461bca48ed00b0e7e17fc1569011203e163430b84fb123925d60dc81f6897f2f545cb84be92e7127c5e94971921a0dea4b7c6790f0524865e986b9189e0e1248fc40318a61012478ca830eba2902440c779098a117452543b1979a061c112821c85430a84139432186422f4a1d1c3a3123e24847a98f651e9a23c2180c3b11c2a2f34700822d0602387471848458746247c49088448e730e8c440438f87460e3a318c91f0e71140e48f85028bd70ec431843718aca0dc21cfc565073d0c461d883110bd63a6a1d0c56507411c3e2b2870e86db0ec41b6496d87620c02017c311076200ba063c3b1018d1d0e1d883110e850e761d883110739180618883b10c0117b61d883110bd90b661d8831105b1014e1d8831100a50dee1d8831106f5048e1d8831102450e461d88311072239c237fc00b0dfd17fe1d185fe85530e8c154458d8746163239ec9210e791cee490873a8753247c1d443ab923e3eec1d5496b92423fca3a6c9211fe91d263a4874d05f925a60c786be8b0b16142bb8b088eaf1d5c5018a4092cf098c19e8965866610ca4b1c1bf0386098a160c2c118320b0a4b0c67f1c9e39624afcb11162e2f82451c8a7114609ca4aecbcf104a2224178495b821a2fcc085495393e627d413349518b9206341824947818a04f24a2c3c70856132a4a1cf430bb23d124a0cbd3075a00ec1c2493f86ae0d74131493d97aa20fc5cc86ae9277123c26547ad9b4a1eb46d1436b9ed611241b5493997a2192c0c88276926f0c441d88e1505b124d652c874f148524ce53d8a4c926320ac4198bd1049e0b74161492f855a185c27d891c925b1b2c647867c924f0c1c582482d905a2f3a34fc8c1179d002e1d8869f001608b4709400b86da002a490cfe909ea3faa1d8cdc702fa37221d1c3a317990c465e983b100860c4248fcfbf1f7a128248ed07d06ed246e3ab87250719246606182e31105033606682cb0066041a48bcbd50c7e134a2ebc5d70b922c2224dc49b09462f7a3dac2250f6910b6061842c922b22cc3f2826e92272e5c5558b649223175c2e48b0c921f0cb422186dc921b36940a68da29217123c24149078eae1d6c133490584ce14ec3f4842e901b20345e8490395422d92480c0330d7523fe5ea8b990c2523f65cc864d0879011e3ec8c790f9900c601880470d7523ee2e4859e8ddf1c9437747cd979e221c3e647d9979e221c3ec85c484d3156c134855e91f30c5c47b4055979a01545e685d50322070c18242378d5a08dc36948f786621b22250c4a117a523d601b86ba90a715f42434097812e214a479c5550aba0cb4069826e91e33d8c422cf791f162112477c6410c3923b604f808691d70d741ab889091d31044265423b9c4e08ec71448e7830e15a424348959cf6225473e48df9c2a17ca466cbcf119a221430a48d98c560aca1b5cf731f0e3e7217acbcf0da2321c369412385ea048c1b548d78afa21b246ac08f0f2d234e37186f6919f06b445848b3811e111c265422d9c4e08b471448b184de1e5c01c87ea8c9f193c320861291531564623855c914b029409b48a185fa15c244ec64d0c7e184a44dce511cb1226673d88991cf9084e36682130cf9225e19985549127175c5e648918492092c131488f9366326c4da4883859606b415e4881a016132439f9011203e0e3a2b2cedf06463b822b1c5650ac521fe73d88a31cf921f616782c917bd21ee1fa810886f3) (ReplayFast.packedGroup 6 0x224c2e48b04978b2a0c4a68a44978718d43238aa697831c645dfc75307112ef601f8bb0977725344784bb98aee2c1a5dbcbd516e629aa5dac05906092ece62586b8976305e45d7c5b503ed2eb61e789ed08152eae199843680bb238441287ca805700ac02e85349753020402f8a228fe728043f94ba597a2064413f4b9f97a616d435c4b9d97aa27b45384a2f945e3cba5cdd0650c9a419a37fcb871c921bfa33fce750cfd08c65ea8aab0d6108be117823102252e463138bd50c5a1f0c65b8612851f22341478bd0971f06cc5e64b8d82f21e925c3ce3d105a38fa4b0cbd11cce39cc4b04b4997aa2d243084b8580ba09ba5c0c9ff20212dfe4a4894f04cd284e24f8a1296fb00d42bc4b7b8ec60dc25bbc31f16ed021e05183cd010d2dde313852896df0c7c35a443b8876303421e4b6d863e147a5b4ce7b051639f25b1c0d1035a0b2c49842bf85be037415f4b61811e127c4ad4b5f85be06ec16580c30cee0b125aec17b03f5014e5ab8d8f121a014a5adc267142a1a3a34dc6450d350dee5ab837b12e12d5e6b180df1ac92b7672d8e6f15b92b2e0528aca8e6323e479d44c7898e1cc25a8c2631697028c2194b4998ca16823d6c82f1062099a1bdc37b02461eb46c74b478f421bc25a2c8070d6d2d060228029070529ce49a8a72866b192c0528435066e0cb419a83f5168226d24bac03312e92d0e5ba882b11392d0602c813e9677029c052848917a10bfe16f82fe967309bc18e8460966b051c57b49878c96261a598c05f15ed27364e6842b166209ba599c44701361baa598c57d06992cbe0be816482072f4c18a833306fe040c2194b2d9e8616c47a24b2b8792098a594c0bb04dd2c9e1e58ab8964b05e449f4b23920e28e258ecb1d08652c8637a8ab8963b314c21a46978d2e1aba55cc42b121e10e404d826e8d1b0e543464a8f82f615a428f46958d2a2a3a03ec40500fa10320c7c18f02e50e2655c838886e32ae41b8439395720e4a386cab90e190ce655c833885ff12dc1e380a50dd60bfc215487b930621ea34bcc910d2d28a63a38a28963309bc215831908152c4e13181790d931f542be8496871b02441c68839179d0c961e483250d912c2e5558b03967a2c3235dc439086e131419b89b885730b7415c40db81b6014435d48d5881a102418c88d4960318843128aa695f318941594af780721dc24e9c9f913a52bd621e807708652bce31f864d0d612bc624583c709052bbe1e383cf068d10fe5ea89ed087d2bb65ea89f90d5d2bae3a288c311792ba65528a6091373a2433f868b11352b9e552865c8007000c2be4ae597aa20fc5c9861295c32dcc5e74abd8aee2af427a852090ff21fc5e749d59e8627547a24add9d0e393c38c4ad982fa148256ac197032a1d844db4ad3800a09ca568c0b30abd2b3e05c8528959b0b543564acb85be09d24efc19113bd1d6e4ab875a906f20dc41c826695931fa435b4ac78b6a2f4a489c82b122511ee4a6847a8eb71d6c3a64ac3929a0d02560c3cf0d5d2afe31686270d612aee05284b7086508e65ea8aa104712ae675382d51d49031e0638e151c392ace7ad83cf1eb10cee5e7883316ea1c440be88c30d59081e3a5833a83cb079410382668be318b42f886b09563123c4e3414392461b8c1334121822e04842054131828604c420543b784c6032c1db4327864e1b22554cbd30b4a0c541bf4759893e00fc33747558eaa1d641334aa78456089c5ef488b97c2222c5bd86d2953b2c346468b04952f2f3c5ba882b05e92a5625b82fe85f30be42ea833518c2155a549c02b00ba0862273c30909ce1afa15ece010c0638c4719822d1c2617ca15dc0d105960aec15e4a0f8346283a548cb9710562dcc4814a8f846e09ca546c0df08e629023e4c8e10e8a1f224c7c30711c21da63a288bc8d0f3e747cf86871efe1da237bc1990ded08e64f6870a846308c411c842a8e9b27e453f8a408def0dbc37b468d9e9a1a344c7470b96e21cea382c70b0e0a39ec73e8e731cce30e4732473d92ae2c1a39dcbd50ae2325434b46318eaa1d6417e45658c6215921d5c3ab0ac90e7e1d5873a87130e241cf436d86da38d2063c0c71c6d15963a6873c874b1d3480243a1874215941d28f2c94670e8479448f987423c9a1d4cfb70751038e07080e286430674519419f833e2ad42c383210d1d0d8e1b183d111f127264f689c2918f230c46349518c5a27220e0c1c112a1011e0238bce86f30de45e842598cf20962544c8310e0e1dfa3c0c35f0f011eae26d83330f552a1e3208662920b067c4824a5180a229421ebc4f107ad2a161ac84ed12f90a864e585b113aa0a822e5c4db07b60ccc2e5471b905e1f3c3fe86b68e0320c438d87010efd1f463e88bd28f7f27ac3df46038bd6180a53ec099027924b64968bd094f3255c4aa826694ef2e5434b4a738a7a0bf2538cb750c2529be5cc861294db056c5ef44ef89da13bc1314a6b906615c2534c7cf0d59178e46885e294cf3ed41d4444f97aa2adc22748ff97aa279c5ba882b11fd038e071826294cb03440884a618fa61ada477c24d11dd139e27384e904c505965e781650d59297e0288532920b066c0cb88271209297609e8bfb027d2956318873a94a303040d78900947f014c16c8539045a384a4b5ca59148d1f0654c8b3d0f81140e4b58fb10a0509e613c8bd09477)))) (q (q (ReplayFast.packedGroup 6 0x6e65e78e4f1d22307c63b846506e22f440dc8c1f04722f420dccbd30b6a172c5e7871117aa2dd44158613168612dc0dc852f149e14940be81790b76219c5c3828704c602841fd86ea8373037425b8bd30b6a15ac2e586dd187e2bd40dc838302f20fec290437197a21a2c700896d018e2fac72e8e651ce63a2474e83931e3623e437f870506720e84536900b17aa20ac8288f7f204e3ea411c8ff9087e113c2648ab5144635ec4b882bd17d2396450f8e9907123c8c10d8f3d17ce1c4c3968371108911967488bcf1c9e307c232847917a21a2c700896d018e2fac72e8e651ce63a2474e83931e3623e437f870506720e84536900b17aa20ac5ba9051204e3ea411c85711ff2113c55a84c914461a32232cc1f17aa2f3c5e8882b1c9e3a443b1896f18ee2d0c2324a738e5e3e2c62c4a2397aa29644a68a7287072f4c131893f006e23d41c18b41144511965e985b50ad611f4238846505ee2ae23b1cbd10d1638044b680c717d639747328e731d123a741c98f1b11f21bfc3828339074229b48058bd510562dd482890271f5208e42b88ff9089e2ad4264868d17aa29644a68a728d1b35ec4b882bd17d2396450f8e9907123c8c10d8f3d17ce1c4c3968c3306e32fb43468b2306e2363c3b1890d18d531de60f8bd517a22f3c5ba882b09ea15c25fdcb57149d038633c83dd0c7e184412a825701c224fc47a8bfa983f10b45e64a4f8a52307c2914623949e29d452542b38b66188c159449585c60b12159c49505a60aca5c6c1ab17192fc60a3822900e51c8639087e704e52d8e33c857116ea2f52536cbd516ea29b2445c88b179d29263458e6694130234504428b85162fc215fcb7517a22f34524824d0cf20afa524c57116c508564a68bd11492284450b80df098a0294565821510b11b6e0d586da98eb029417589d6982330445cf4c7391762f340728215098a2162638c065020d31be4a680e298db253407143a797a600fc4a68b8f074e0b2c1838983124a0df436c4c1b844e306a597c2cb171e22b459789be95b3052c0a482cb02e20ad43338b5712fe21ec2bd8528869701641a54a618fd21adc5308ad8939f3d0c4e78f44982f209c60b4c658a4a319428f4c6b947e1c62524ca5914911a3678d868d17a531a619b8b1c905338045e68e15045a20a2631c2cb175d317e79b8c44987f12dc61f4c5d878e044c3754baf807e2eba62dc3c7022610f20b1c16302c131667d08a5514ce315e4ff891c837306e40da833d188e289243ace9d072521ae43588750c251e0e0dc81b516a11c2e3c1870b105a1fe45e64c5597a600fc5cd49658c7e098c1f1896498a31b74627caf500c2288a624ce3117d10e2e1c5837e81c72c246588b0481c303840718c47927e1eda5a8c33d16a11c2e5ea8aa10e152d2e1f28b4a874f1c1c1d34c459e9a2fb2621c03f02090d16175834487170e2c35c49c791620fd460a491b9736271c1bf48298be614e21d3c82912350d361d3834c987f02842194c3d8a72396a55ecabd161116b629c871882bb0f1c21585ac82b305640ae81fc94931d1c5244c339efe3de461945ad887a10e419485ac98773a641c44c35887a2bd44bd4c339f161cdc3ba8a5514ce1cfc4ff9011203e0aa62c682a8906f2f5441b843e985f02943524bf997f22f4a233c46706fd2fe635a8bf9070930b62bb8b0c8bdb17b41b840d781ae028409b4c2b8b922f32613c9db1585308e3bc8c0c98431a64139484b9396212a60ecf751f0e11247ce461f8c3e2d5c5538c1b85a207e260bc7e914c1305604d8a5c8f03014406087808db709445c645e98bd21b6a489cb751225003601a800c982702944eb4c11898a29ec09e83f51752046c21a4c0d94f625345254c0b905a1f2c5e747278e4e2a223b3c7650ecd301e1ee84930f292e6e5e9849306fd29ae5ea8b7514d510062008b9a980b39ec1478e7c98072b2c5e84b6796ce184a3facf430fea3d12600c3dd09261f723e4c83f0f9116fe14385be97b314a4292862d17b12ff60538822949325345418a4897f72f5431f87b7061218425fbc03711ea082c0fd49098b0e1dee4848aa30ef52fd6484877a97e30a3c137493393c624ca5cdc5451499228653c8a7f14991d2e3a588a0945325345144b8789122282536c82b172e184a377c17d03f91b664da8c77137118be41486ee8c2f2f5430f862f0db113ee30b84fa82a70dfc1c1815314d92d5e30f862317bd2ace3168b830a4125c65ab89708e732e6c1d28738947f2e1c5ab8a3e923b2e6c48e43a395662e6c1d14937970e2d5c49b4845973621125f7cb9b0e710e3e5cd838e8ecf2acc3b3431196ae2e1c188472d95661cb2282cab30a0900be5ab802e8e872d5c5c38742873b2d5c5c3839c8c032d5c30045ed96ae2e1c2f642d996ae2e1c16c412396ae048a29ccb870a710e465c38b570721002e5c3800b1c96398a156cb9b055913ee5cd84fa97db2acc7b14beb970e39225f4cb871c8d2f9e5598f64926725344994be58dc626ba5eec2f117b914b6294852d0db12f8e5ea86d9186a15b2443c03706fd2106443884097c329643a88a4297bb1b4c30a862d15b12f6e01b80da97b305f4356418183021afa499ca590ea224ca497c75111790aa65cd82a9125d2f5e448865097972c6c4018b06937f2f4c2bb8b1b137d2f265ea89ed0f05277e32589de978f) (q (ReplayFast.packedGroup 6 0xaca1deca9f182d0e9e381862e801b03040064325861e0c921b1c4db06c507060e08bcc87470f243d5436782fa0d9a1c5c17d12d109c61388220809b051c02641f5973e2f4c1de85b513120df43cb817b03e90dc61ae837087130944129893e870b06bc0d5826286e306bc5ed4321929a2c1213ec825117901d613a807504f90c4638f882286033a145df416982d22b7217fc31107110b7e53d8842858711fc23342bd8c4e1862147ca7b1469097629c86e8846f29643a388a084172cd421541b983fa2fcc0fd40e186022fa2055c2bd17d1018e7a78bec806f2f4c0dc8037179e018c5e981b9006e2f3c44980ab03ca16d462a8959046e2f4c05585b5037231545e7803703ca15ac2e583dd0c7e2e3c5e6820b01c21b6c065893f0146094c04686bc81c300dc5e78bd3015616d401f81b909260e2c5e88c550d7209745e78825171e00fc2da81e50ad60f7431f871111862f6429784b7187e3144070893e84bb07942b5863f11262f345e985b518aa00fc249847f074e0b2c4c4854f119d08de5828bcf05862f4412c8bcc80c72f545358b751066227411b8bd3154216d4249803f071613d42b5889317a616d462a835d12b2124c01f86b901a20b2c0da837d020e042449f833d1752018c35d425b807e0b7a11bcbd5179e29ac55084f50b6a15ac4198b750c262aac55a889d089e1c44461874906762f7435682370c6e0d9c12d87e10d020a3c45e865704ba2e9a147cb8f060e2f343c3882304de029c433828f17a20b7449c42c397a616d462a835d12b2124c01f86b9071615ac1ee863f112603441618371179a082c108820f02310b7e1658108858720945e985cb07ba18fc4708aeb179a0b0c45e8679061218c45a442c397a616d435c82d50b1226241be805f0db209bc56b854e841700fc2da80c5096e082c10481fb02f224fc61f80a1065a07fa105c4b7018a16d44c8898b014224fc0bc878708c907fe1fa8a5c81c305e40fd40cf964a1e1a055c89318da06e41058037179a03846128b8f17a60b7c1ee8893129a033c055847108de31542bb8b0d09ea2a843db87b300a223d2055c94d019e2f341618a2910122e3c5e9803f09260f7431f8bcf05fe2a842c982930dca1c0405384330b360cdc36c82cb13120a843cb838503fe11f4055893e85ff25345e68809171e2f4c5e7863f161a15dc62a835d06ae0bfc190833716962d443d0825102f21e9217fcbcd060e0a4c37282dd127e029c1288274819f0f743f88481019e11fc62a87b70aee1ecc5508b0c84172f44070cbd3006e224c6368bcd171e253401f81b909262f3c5c180c3059622b443b8165165e05f458681ff09ea2a8410580e085bf17545e642c38c7e0f7455d8333096e029434d825104a61aa43528966857f2f5417e8a6a852b27fc5f7421b8ac62fea0f2c4f509b229aa0dcc1b90c9600dc5e78bd301860b2c01f80a505be079410d80370d5625e45e981b9059600fc0f285b505be02944a680c3049a13645e685c1035a1e243f5820b1826144c4408ad884372f4c2da803f129a25e45ea8a6b089e2ad427a89db0ad6039424f8c1083cb25e416f80a5129a030c3258bcf112631b438588bb115a22dc639824d068e2b2c1408779187221dc17841b99c0225b406386ff17d6393c72e87051cca39cc5e78bd10d163a2438680370d5625c415e8be91cb2287c74f8393074235ec14a8979121a363c51f87190ea60e245198f2f1e761c4c0dc84c91ff20b2c06181e51f523dfc8138bd31e3616d4791821b1e6e2f9c39682c317a616d401f82cb01862f342e085d3035a0b8c3f5820b044e08a415f8118858741445358a6d09ea402c2b5849f07460df47a242bf828a0aee0a58238852b17545e641b5859606d45de41b9806e2f4416580c303722f4a0f2cbd1179a2f4c01b89790b820adc15382b5053e05c45e786ab007e06e42da87eb041608a40f281190cce13640a2814b0c3e11820f2cbd51686079211cc4d916ae11820dccbcf007e25344498b8318da22ec45683470ef221dc5978165158a2c320b6cf2318bd05a65248e8482a705b40b48bde806f054c16581b90c962f3c60f8bd516ea2f4c01f8bcd035a07940688493057621dc01b41e5835a00fc1658bd5129a113c0618931087e13d45558ab50a9e2c8c2da87b5119e271c440898882a706e460f81e4806f30645e985cb0b6a06b40a988eb052a224401b82ff11e9054e16e81ad184a3064335817117a6172c2da864b031e0b0c16a82c7047209d45d280a3127e098c01b8bf702a605f415f42ff841607e215fc2910b6d08e65ea8bcf1056184c43486d2842b313c21e41e597a62f3c5ea8239042a2f54227864b11262f24550883914f2038c15f8a59142224d452581e5098a0c840528c68842b16d410a8a29057e13d406e856b05fd085652c8bd50c962dd41a3874b105a08545e64239979e2f542278a590e22192c5ba886b105608e439d8489170e184c3a584f514f20a1c49a8869149a16d42e585bb098a22440be85250a5e14c45a8878302e51d2e3a7874a8d1b0b2c0d6854f11610dc65d4837107e9119631b826e87f7098c1c1c93f11e90dc619686dc837331dc7278e91179e2f4460f8a6d17aa2d0c5e9846506e20e0c5e78e4f1d22307c2328371078e06e21c1c0d10596124c01f8109131208e42da8b9f0ad6017c137854f1799) (ReplayFast.packedGroup 6 0x1b7205ec4470136051405e440f863e103a46fc6770c251f8e5e9803f13121f8a46cc09b0dd6020409c48d5986a151a0b4c37b0bd638746248e5b072205a45e748b7866613b44ef48ad8666261a450cbd513da15c2092cbcd043e04943cb487996362c1a1bccbd111c20de234dc7d310f10e761ce869a912b051460a41ed82fa07b2300cd8f121a180211dcbd508e615c2119ce271c522f3411d82328f33029c3cc8136911f2f5441f898c910f02bc05a821c910720fc357486b8fd6260c5c2459d97aa27e42ce486997aa2e54576484b879e110c4e8484588562742421c98517a520e621587a916b920d62da8bd290631f542a348238b6623623f0c66b0ce62f7a3e6c347149625244ed42a9a0160aa23e4ca57146d157e3ae827c88c71904231432b8afa0cac2af445997a2064422c47c7959e14823e0c41b15910e2e171838a8e530ba4394427d91c209f202ec75d00b91ede05082748f67026c09c419d93da06723d5c1c1140d0dce17783728f4b06c43cb822285af0b5c41a478390fa0b123bdcbd5106610fa3b4cbd510662dd42c5476391921da23a9cbd5107e29ba3a5c1c50cf6167a119c23304dd1d065ea883314e105fe4ed80e4802b05dc0bf80148e5b02d429340d3905e29a2059c0b301a60872394c19306091bfe5e882eb0dfd1c7e1168c488bd3015c17585e88e2b061c4ee46cb8d961b546498bd08e1f25343e0470d90ea0c4226ac4d515c51bfe5e88641032209d21bac5ab06e91be630188df0bf5185e0c38569115117a62608c12890712cc241456d9c9e39642b68bce8b17184c65b85708b13051453e454b818a0bac05284b7132114de797871d0e2a3d0c7a289d51e76272c47c8895021b3a141c94003929a000a01bcc4704c5000e0018537021a224c2a5858b043600dc158863f0df114de08689ed17a904360018bd1021a2f3a001c0030b6a2f4a188c8f9062114b62f4834a843727ac4f7830709bd000e449854b1856000c10d837793d627bc161c30718d9086e37f84d91126152c6158003129a00dc4f886270a59055e01f84930211050e3e38bd0806f27d44f983070e19000e615803714f625345e9803f0e1e224c5e88bcd0a961bfc6158037043617542e085d3000624cc5e9803f179e20945ba89d3156a2adc613849305860b2c0a1810880072f3c4998bd3007e253441284d900062f4c01f894d09b214dc4bc81ad05961de415982c308ee07e408486b90c2e055a001c1430e3e0ddc24982c308de1ae42c4895b14ba212c048806f0d2a000c5ec471f926600fc4a68a7b14962b0c3bc80df05960422387cc5506fe1de4525415782ae2a9a37fcbd1179e1c3c2e48bcc84632f5441f8b970461152e37f854a80a735ec029470f97aa23fc4f680368e1b2d64582470b8032005c00d88b08e033d4431746ff97a22f3c08689ed17aa18fc26c84cc821b162c08688ff006d152e5e682e30a951bde3f5899f15991a9655e8b0488bf19dc4f68bd487d3396450f437789b22f4c5e785b515661a940bc847708be221c1f442ad855a0dda374c14708c11b6e461892e827f026c09f46bb86120f021c7c73f1ee60e3c7c68a048d5320b441986108d4b18b45ba852c8d372efc52482fe8a6f1d7429b43c181860f0232aca331e7518f6129863c8beb31fc27e419d96e2067210dcc2b043515b637481688ad71f643e682d5012219ba0b8c0bf02e1152e0618882892b287c61d44718a961504308446b98ce15b21fbcaa30ad50f0616581ad09290e2609185f286233cec11ccf510c31086e1c4831117a600dc086821b006e224c18882390e521b945e7421b97a22f3c1e08bcd184a0bac10d8c008783224c636438b861219521c4c311112600dc561875f04710c462168bcc8577210436842398d4a31ba0fac82515d504362c5810c833b2a6c4e04171814204fa0adc04b0af900265d08008828705140a48147057504363548bd302e200dc449869b02b6201c5e685d50b8207d42498665184a2f3c01f80c5021a1aa40b8803711261a6c0ad8807179a17542e081f517a6124c6128bcf0d4a25340a180370d362f3c0ad86a50e521b920a1cbd105d6086c5fc88310e4e0674062847113b61b9418880a714ba04dc0a280590542223a086c4d90b6a2e7c62a894d047211ac084810d0b120b4404883890ac60f041df888f0afa01bc52e872702861b621c4ca4f17b231942fa882502f20fdc49f421b97a21904352870710622e3c1c4838b04ea22ac5fe41f597a600fc6138ac3181a29ec4a6892301be1de43bd89b903ea13645cf82d105a60f0410d415b8cf21aa45e9803f0d3600dc449817118da2b0c60680df0ef216d45cf815b04720a7c0844239828a017c0ab814904711aa634d8933006d0e2e1c4835d17061a941498831127e1e841c586ac8d4b201c484830687ef2f4417583f68d3710b45e643a59732240a154c3a52022132480f87410551139e24f88d4802b005400884e68d0309540088b468caf23243e443a18e1a0e821cdc70d0e1d0ce619c870e855b0ab41cd462f97ce1cb230fcbe71ef118665f38f7686db0db45f540c7818e2faa1c9ce9f072517ee7198be88b7719e460345b793da28a22b5c9e517e914e634d8bd08a63284c5e944e9849a2d7a244c1950ded067e0ce819e8903135c0d885a711f5119e27a85fa88cb13a436d42b38cca))) (q (ReplayFast.packedGroup 6 0x277c1318145029201446178033098625cc33780910862082c48a826f05220fb40be82010a3e15ec55342918c9a1b3c1488aa717be16f421342918af60a442364431844a05ec100428987920c5c144843113a102e605c89d08b07277c13186a707e90a2618b858285071adc22a817d109a1ed44ba88cf0dae224405e831711e9059e0b389d084ff02443ac8bd2840b169c45c875f0ec21d443ae82b1054e19c4334829f01be22ec0dd827f179e1d7c5ea876108361dec3ae80df040a04640a2814b05061e5c55387a905120f3c31489d885132f5420d858b097e2edc3168bd1031a25dc18e89d90af60f2429482630b222942141c75f17aa1d8420d819301be1bbc4c989db097e00045e8818d12ee098c3c08bd284ff2f5420d86710cd2214c22f8b35179e2f5423981bb129e089437787e917a209fc10e80a505060a242de89ba929f10ac5ea847305360f3c5368bd5129e27844e883f512d126ee09e8bde90a72f5420d84bf10a61aba4b4c31713bd253e3168abf13ea214e3268c02840b064c3af8bd50ec2106c06f8051040a1bbc4c989db097e00045e8818d12ee098a377c6b708aa1bba361c62d0bee1ac2353cbcd035e0bac02886a68d6b135c429446397aa189c26c8462875f15dc2d28968836f1b0c36f82f2812b27e453d894f012a06dc5264381929e1b1c5da82f2836f2aac04a8bd3129e0ebc20c83610ef224ac53d8b3d161e15dc0db838088332aac59e8b04875f065c04a8195136e2f4c4958a7b034e10640d3877917a6253c35a8afb135e26ec1d78a288d6b1de45e98b0b167a15dc4d789bb075e0c7c35a441986a210621c0cbd3135e26ec17983af0701249e0cc81950a932aac59e8926836f02540cb8195136e2f4c1b0867b00b21b8c5e681b70f2910a62a48304836f0374234842910b102564a781a5036e0252518cb9514ee32443574353912626ba04acbd3125629ec5558b3d12122c1458789bb06a60ebc2bb831f012917462248f9c8b432f5455085d087ef252c1fb446b97aa11ac2d049e989b219f24cdca41142e292c06f877912e119f6137857d159103b60c981910cf9039e07380ed0809263e32280a505d6166c09c843904dd25c61fa897104dd1ebe5e9835f0f5d08d6322823508e62f524a4c62d0c4e08ea441c17b044a06e2425cbd512a629aa413c1b111f502ce05988870a3d0db625b8af086930db471380c712da38046188e2880872f4c021834884d30514134410182022af221dcbd5087a10ec326888317a115ae4138a60873b28b4518433d873a2f3a01bc33d006d011e023856a85ff05a417f423793c608da16cc83f131d05a616c81688f83065c3e0469f93da212a1d2c9f9074918f634f899a830b27e41e78948802b06145e6400f801e00521bac35306e907d647081f487cb2f543588caf0ae10f661ec863c817b023c05e40c987ca095c064809689470b4c25145f597a217d436b479985d21e62393c9e90e4d1a06007868094ef29dc5ea44358c9610d2518c809060e201c0d18a30964b0ba4470827495bb11f45e68add0ca12bd6501880a8c3718b430d8c6116d907de07f81f695c703e408a855495bb2b741ae8bd295bb22441ab8bd2852b3fe414a445191262cf4325845095b3192c2a74089828a02244ad42698afa09a4243832d03120fd2056c115004e02b256bcaa1176d2b464418bd4959f087c0168b288b17162c5ea448d862e0eda242c48d090a2a9a566c07b00de09da565c08300ee09da564c31d149d272e4198b730d610e06021838090bf0244047857d17b1145601f89ca83bf217c2e24163979a0b8c2ef41618a2a05ec28889d100fa25ea0afc16102c6057c2be41dd83be0774083455b828a1db2098c1310242156a562c48f011a101217dc2db029e0bea140c08300ee0a0255ec31701f20c2a509caab142500b610f802d06092ace3ae8a8301c914ee59e853b06412a7e2be854692d325a45844a798e5229c661482188813111c2044a6f807e2f4a536c08d01a929a60a687a294932a845e54a3f97aa27e43a98cb31279178e20580910bc62f3a51bcb71114118f6046863c946b223c5e8499b8122266a514cbd30b4a2dba511c9fb051d287e2248fa094272cf44a68a9c9413131425b8a44940b2b442aa46118c9a2e6430849f597aa20ac5cb841c9303046c4c0413d829612bc09e432b865609ba186c30d064d27ce137831b08c127c601d8147021127be04886ac8e2b09bc2be871484f32f44052827893d7024434f86ac93630c4c18c8a0704de0fd44d849e5809200a409c49e193da0c7442549df940e098c028811893bb2f343cb826f030e08724eac19105d60a024e5c98313951bf63b0875f0df9274e4bc8807101211ca4e5c3f50ee11bf620d826708e61bf24c6c9ed0d55261e443826e930b08943cb83f512e3023c4ad48d58f52139a0c2c22503091b162398a90830b061410f413f828a04fa290c08d12b502e652785a70a4202e421544c7844a08a43cb832d11a90d961b284c70d8925be5038a511412098a496c07d0b1d208e5e888e11259118e2318bd48947128c4114969996a2c1a4b3c49f131110e604080710871101e4f0840692c317ac5e68e151c3a1c7a44dce5912c239d444d4949803a005c04d842b087124d60378077080d242653d894d125626ba47ac08300f6101a36ec3c90666) (q (ReplayFast.packedGroup 6 0x15b670e8c4887d30fa41c942a7979e393c2b6824d054d29de08989d094c3048c1bd8d8f0e8e35ea0c1c4dd030528ee56e87dc94632f4c1af85309453238c42b48f3805a23cc10f434d8042006c1a64685803e008400d862713d1138e084868509c528663f181ab035e0fc2119c2331e45281626c88ee90d704244c4886a93df231c4f7895a9377276c1a1497f97aa18fc26c84cc92ef298c41049759ce63a22286cbd50c7e0f2c286491797aa0f2c48b496f82c627724b5c8db117913de27b837492d3127c5e9478594b21506388878488531504214495793da25aa4a7cb3d129a2c3225acb1b09690d36215831906991bbe45f86ee91fb193432286b091f705f43cd48b794de15dc45b8bd286ff2f4c54c849f06fe0d64259403d807a08a40fc48dd816e02ec0fe48d594622f52464c8c91195078e0f189b89197200c49748b991ee0c1c36d48b797660dfa45ac4f50b022ee2451c30709650dfe2bb8a6f06fd1ace58b88cb14c62dac359486980b2224c1824821948a32b452147db8fb620821dec807077908061008bd489672cf4190415d896605722f8c64d0be121964a684188ec7200c3b1411589422912012c115004a098a41fc5b5107d21364a6884c8d072da434188a290a710ac203484d93a6106241fc7b50f5210ac01e87ea857b0af45ea4837979a08a43f580290a69104e3138412830705dc0c145458a8a294c52247fb8b4a23ea256cab705fa12b43fd47e98c5a189c1f247cd97a6127c01f87908e333fe44ff46f9878e1f9217fc41b146108ce49b8e4f0e320dec37c856d179e2efc17f8c051146001411940d381a62f3a3d2c03d14311d2e316889c8ddf237419f46d797a2064432f4573929a2aca0c0c177030115be4ab82f28553299c28183ab05510c0e181856f0ae625fa35ecaf3157110260478408820b09bc3cb803902091ade46a81f883172f440c585388d4318b418f891e820f0b5401f81068ce31bd40b3801f12e119be06280df1481104e31f84128cd305f43e78bae88a32f3419984508c6713642b185268b7b06342434591979a087c5ff822080e301c413bc07f04ed15ee5e685d303222a4a2b5c83f14751496184861c89db25544ab883689cb2c1c3ab82fc89c7262435087d087d309345e78e4f07d1129e133892316b511ae0bc84dd0a490806550820082df05145b0416b835a310a077c0ef02d605bc5ef4455865a110c21b43ed959e061c1374387891e25121b2c07317990a9e5e88e650d162f02148c63f0796243a144c3cb0ae1082e0508a9484032dcc1f241e7891e25c2049c08b01261af20b3c6f50cf903b631686270ea502e659b8b3f10ad01ce05c84d70b92239c076848112b222e406f807302ce1d743af876105c607cc31f87ef05fa2f520b3c01f002e037c3ae8751112a22044b84073979e02e40768201079e245c0f382cb09ae172447388b901be082c07683cf122e264c05c84d70c9a03b410083cf122e2d4c5a685c911ce01cc5e888b9115e059c1e788b3093e2f4a0b3c68d0e361f3c0b3420b8ec21d4417e820b157e274418f8bd2840b1c6c3e788650c2907ce26b85c911ce07ca100c20101da135c3b089ed03462f5414d83c104ae06ec5e9420181da08041e084d704aa095c0dd8bd284032f545e780ed07821d843af84d705fa29ac12a825703762f4a0f9c54f0e2a0fd40f6c04b023103b6076845f0cf61d443ae867717aa0a9c14f80b909ae172445c88af01be239c0f680ed08be19dc05c84d70a9e19343a08bce83db0fd408c804b04de262c2628bd3007e18cc5e78109012229ac5ba8a5b0d5a07cc3e640ed84021d443ae87610ebe19dc5ea82b1054e0a7c05c84d70b4e01cc5e885c9117222bc06f88b5179e2cd437a828913260f3c4fc829b14da081400f89e10ace0c742a786b50c5a125c5ec864d01da07b41b242898172135c10085a70dea0a7c06f8751166a1d843af867717aa01cc5e882fd15a219342a7897312e108161fa826f13be02f41028289111a193431685f1094e1712141c7c5065a23f2100c7610ebe19dc5ea877d179e08045db427f86b61d2a134cbd5061211aa102c145088e1b744ef420183ce02e445c80df11760a7c33b82a705622f543ae87610ea227e44c983cf0efa29b41008ae115e5080614d85c9121e081414d820103260e1c5e7420592de13b419986dd140a082a100c5c915c6098c4ef8051028a1e920f7c4c30d4506ee2d583fd104d059e43285c480e702e40dd82dd02ce0924125875d00e6135c2e488b704d2277a0b3c0b903220b742e481bb0eba01cc0b986b5116e021c0a289de80e708a402581470072124403940b981be02e433b8167049a1e220b3cbd1017219dc1e0825504ae059c1fe8bd282cf02e433b83c104ae2f3c45d8a510d7613dc00089db0b4e189c18b8aaf0ad502e65e785a711721d7c5ea8761083621a43ae82050ea20f0416582e3115e037c45a88bb03761dec59a80b90ebe2f543b0841b11721d4416588af176e11cc170827e8173128c10082cb166a0b8c5ea81bb079e11cc14d80b905360b2c17181bb0c9a2d345cb8bd1014a021c09e816703de09fc35641678d6e1154377817d0f6a25d43d4899109ca098c2618497062e059c55340b98d622afc4f082830fd22f440438583062e138c05c4201897e1abc5c88bd1014a021c124813d0512) (ReplayFast.packedGroup 6 0x3cf2324c8f90e250e4e743839286930d2472e460f8692397a005c3490015031e0638e5c8c07031c72f45eb818e002a2f4c9371cb50dee1bd86028a430dec2f541238246180a102c83b04090e063a7838087db209445c4105835a0412080c3ed179903f607e81008027004c290418f944a063a17fc2ff17a9129e26b87fa867b2dfc253416982d20cf22e1c64917a90c3e1e3830e8b7328dc5ea41079186041a2d4c9cb17a9104e5ba86a085cf0f2c20941ef85ce07ba2bdc3cd14d909e632682788ad72b5c5ea42ed85da2f520b9c1ab02e514ee34b8bd489d329f45e6434d893a16e2194c32906991396392883d0efd003e0df800e8843363c4868390883718c42b5412f825e3c6a1edc4b718e90cfe316864e867318dc3cb423d89ea2a8431b412f847a0e6c0978e0112da031c7278e5d01c2226a11ec12f1c0225b4063800b0e0a393c72e412f825e38541a4412f8016393c72e870506720e6c748889b025e08f419f83db067e2f5411e86571b1e048c4b043db97a2399c7398e89179a2f545e7841b01b60d6c33d849307b62f5a20dc8031066036c24989610246363c3b1803f035a23943c7879f083625643c8441b9cfa39ec453889f180a21fc2d4841b0b7e171c54e8815103e211c44985c302c61b04341441b8526172c0c7433f883619e419f441b88322f3a19fc24d0835036e01a81c306ba036a11ecd7b06f62582097c23d1d222f3c19f812e847b35ec1bd8960825f2f544b088030246363c3a88419049a14ec7338e731d1239ec73e85a9113e13a44a68bc512f210840978a5306422c24423823d11ca1eb436d433f8ca23a445e78833118210646c78bcd12c20dec19f8d7b1cce39cc7448e7b1cfa16a444f803f09ca1e042f4860f1d221d74541849f0eae179c14d80870af6098a272ca830eba200c4a688cb178a10844728a53108e1392328c12312c1183e40088d28bd300fc4ac88428af70ff45544549824617aa29dc12306f6363c0fa8d7a87b70f6c3ee448990ee2172218caa10cb910863718488883719445e6433f904a2304091837b14c2363c6bd88e1067e2a0c3fe880108e60e9c2f342f983220be220ccbd11cca1a2c4ba419b904a066c3fe87cf0f810f0e2da843085db2aac447402f9b1e24340174125853606340d584f30b0e2abc092429586ba0a52101c203090d05ce0c68172852b123c1ab81d1807e0eda0e7cff90e662954428829482bf057c5e68bd105da06442bd80710af9042e252810a821f07440e7810e86cb16c45cf42ef979a0ba40c98a78837301e452e419f82f206e20c5c88307e903ce5e9836501be253420c8aab167a2a745c78bcd161615dc20d83cb03161d743a889db13261bf400089251382067c3138bcf093e00fc4a88a0b087a1ae4210898510f602340dc82d301e620e40bc89df07860bba20dcb3d129a28aa1bfc44313b10bbe16d82ef14ed0d163b586868317062c5e6430f891e28ea0c5c7f917a20d1429d818b0ec21d7c20d8bcf1392183c2fe860d0eba037c59e894d060e2c3c2f48577014a0c3c2a4831706fd152618b89d10f8e10ac1fa85488bd30d145e887b10f022f4a2a4c04b0a2514ee00086a70f610d165e88bcd05d60d141e5875d0ebe25342a48001140224941ec8627033e1fe421e82510b050d16555818b13922f3a02bc0570689062e3db8b9717a214ec5cb818b179914ee1ec853b13b600042f48263179a2b3a3dbcb9717a217a429d89db00021ec45e686a78f022f4a2f4c53b172e2f443ae8b55196e037c571825104a6276c4aa80010f622f3461785e905d6277c2628881167a051449287b7033e26e42bb8bd30d4e00cc5704ae3972e1fe45e64ae18b621ae2567c78117a514ee5cb829b17a214ec1ec87cd07fa2f4a29dc8070a752af60bd879a89db2bfc2764a71979a17540c88abd05d6015c5384845879621122e8cf6b0ed61742290c0cb0a4125ae41288bf12d5078e0f189ae95932f5417e843e8873026c21c8a5c8ecb030c1fa851880c731140318a2f0ec92af65e680570baa268a22bcadb15be26e2229c45708a62a9a33ac35b0cea167a241c0c309052ace01f83ea94fb06c4010801d003217244ee456997aa1dec65b8b9c831306242b48558831f22440c7826282ab36946d1814c82a71014205815502a509de53e809904ed2abe44985c901c51d065ea89e70e812a561b882628dff12842458bc4825f2f444498bcd05d61bfc0c8812f131729c418247b7929a2c0a03dc08300f6102a2dfcab505fa2adc2df46ab8c9a2e643db464997162d9a20ec6490839117e33d845f0d55228e0cc81951145056e2b3856907ea12dc08c898b02b5002642b8a290011241654187568bbb2e5c4158aab120a1772549c4c51506275a414c3071609199e4948b5a8b730b3433385b915f11e8e2628881142e256a38bc3cb04c60c2453647138e261c5c5178f3a8c4b18fc59346219c9e226a2f9c6210c4a2f7a187c30f08790f9e1bd85f2815702ac5e742a78e562a2c3d140ab815609345e840ab986e2f340558bd309260dc418483e706ae1e52055c0ab06f635ec0918d8f179a10b446188e1186e245c0918d8f105a274c19f40ab815620a415340fb81f60462332c6650cda2f7a181c3f506060cb42a349a3979a06444d1443d8042006c42241f980fa10143cb80ff03f1045e08b81290879))))) (q (q (q (ReplayFast.packedGroup 6 0x16b21a5c48b0695166e1e9862711dd14b603e81668a1b020426544e7929a286a195c617065507860f081d30a690c464cc89ad062113461ab87ba893b0a3c51189f70585097e7a2825e8933393c72c447f9cce39bc0d08392874b2dcc1d243738c7212f41b94435863e189c03e43c9893e02342a9435b9e46081a1a5c31f0c4e049c03e8790842f189c29a802b044a27a20d1c3c70fca12dc2ef8217034609ba17cc64b05f10cbe2f8865a85c31f54131865302f21afa130c1910baa1eb212fcf2f18bd089e25b80a50fed07c611487a9081a214c18c81f10f2d086e3148aa6842b27b448942078ca218620e0cbd512a61da20d1c0790f65068672785ac8273298c529863a822f2cdc58a8b0881ff0bb407d88a517a103ee26284b7142d03c61ad848b0f2903ae59e8a2a8087253402183cf01d60f1c5f0404397a603ac02180f10f3a25342498a590ea22912078c05905d203c4021c0eb0ea22964021878b11c21e743c9850d17a2081c0d08ac9129a086a021c1ad01d629643a882e900b225345048139022e2f4c3a880eb14b2070417480591412089c07d835d06ae035c23f826302320a6c10a81a101fe0d2c0d186e7149a0cbc4d3804310262c2207dc1ad01d61c4446180fa844f089c33c8794844f03ac0d688c30e2203ea09cc569087e2e7427a864d0a6a153c09c421b94b21d4412c8a44827304e43cb40ff8342207c07f42158ea2230c3c2411783620ba402c811711c2116c5e841c1839606f42864117929a045a09cc2e90136275a08bc0eb14b21d445048bd30b5606c44618711007e0ba402c853509d203ec1ad869d1266236207dca590ea2282450880e5148620845ea8bd305d2016429a863f11b208a41128797134e166c1968117014230d410a8bf901f60ddc10d883b17b103ee0e083fc81d71d4407580fb09422bba07dc94d17a603ac1e583cf00b20ba424c90271e360b841e683c9070a0f1c7d48c531ed61d445218a1714c6294c70a800b045a1e746c785491c3a3124307870504be13142b5831f1ff2414422482e900b21324727889b1cb20e6c53d89ab132a3dfc07d82270456268c05285d3086a0cb429f852f0f2e293c09c849c81f73cbc7a28bd11cca1c7434588db1cde141431d810d0e5e098452a80fb1f163e8453382ed18ad03ee4d587f501f5127631584d0893307043d780b085c303ac1e683c9070a0ba402c853481d703ac170848b17a50b864a680eb17a6127424c82e109421d444108a45098a0ffe112822917862ae2188cf4501f73cbc18840f181e203ea170c05905d206b429a41f797aa2a6c2d4413981360544257813883e32f443228acc824f0c7c313840c81ff14b402140eb97a6227c5ea82e9118601643be809101fe069c09384e70c5a1ab40f8847301d603d42b8811905fa1e4c3bf412781fe06cc17480590a6903fe3be8091113e2f5446181ad114e1ea4273862d07fe1ab40be81270bc60b8407f81f70aee15ac550873d08e5049e461877d0122229c273862d0d5a05f41ff81ad113e2f5417480590b6a030c4598797007e0b2c07a86b90cd2046409384670dc611ca453c1ad05d2016429a477d8efa1ea4265477d85d201640d685348c272f542d4861314061df244fc89f17a507de01f81f6913f227c31384e6913f0ba402c81ad0a6903fe07f89c490b70894114885b131d139e3d484e690ff06cc29a485b898612bc5804553863e189c202454d8a9a154c3d64851979a06b43d485348f33029c42c42f18f3201445e6423392b22cf458241559b1e3c6c30c81550465050604c814502810b565e78b8305e20bd416a86d090873134611483d898a12dc4ab459789ea2e3c2cb8b048b0313d42c085770b8d20ee2da8bd28ffb27b45b24785829a1e123fdc36b0551078e49281e28b1703cc2c547dd8b4e220a2f9c5c90d69158613187a10d7e084424343bb967a242219ec4d90a9d04d63ae848f0ef22f1208dc02100362c345e9857714de0c6424f8c1b0d720ee41dd8135023615842e985f310890c8e6368809129a007c0108a7b142a292c52087790ebe276c2c9833d12462c341918bd3137215dc5378ae08dab201c58345d192b213142378a408a830e145e6450d91861502085c0910ee6042a253c62d16e614320c1c1830a9e09ba0ffc4b703fd07261af81c9094d149624f8412868b189c29241fb868a1742058c3cd165502be05880af03f50c9e13183ef064d0bbe36682ef0da919d62d586748f6f3dfc60e4701965a2f4a317c7010f6e18ba3b5c4930ed51f0618f835d0a61186611c86190f6f28bc79b47198e322472026c4bb009900a6027802904311ca6047891e83bf2f3c3e781df0e351b2e4498bcd05d6064402587ac8bf71b3439486ca83db051c0f6437b86f617ec70a83e68f6315444f947ad93162f323cfc5d310b51bde2da86f68f23114c3cb42d585aa23ea3c7cbcf07ee1eb413387d30c291dae01d87d08eaf08b4624474f85d626720aec229044a0572226c3c71229112e3cb844b089a2a9a22ac63f08a91c4e0ca8b7f17c91bf62628a7b0c491a9e53d89fb1481149e1f788ec80f30f1c4a287e500f209ba291c5271882148a350cb770f8e25ea34bc191090d1a1e0358c708247048c2fd8e1507111a0e4f78bce8b07160c5e646199ea6186230fcf530c3d18be7a9862e8cf728cc38946519466) (q (ReplayFast.packedGroup 6 0x19c4eb410589de06ea04fc7070dca0b544338863110a1352023c50506b61ccc52a838e800f2f4c1e08059129a001c370810507820b2c02c8047070606cc04f4105893e00fc4168aaf05960a8c3d681930322061c5e888e1035a109c1578229131209bc00288410bea13f405383cb08a902ae14a87b912fa098a04fc03f093e1a1c12a829512fa13e2023c1b3100e001c3718979142a001c02c82cb007e0a443ac808f0f2e14d4095811e800f001c5508916800f253400383c100b2011c5e8825304a2064417583b3023602ac04f8bd0815702ac27581ba81572f440c882eb0766253402c8c6d14e2069c4038229044a1bf45e88191093e02ac06f898506460a42055c22517a20bac1e58a41142a216c0f84047929a011c1f68bcb018a127c01f83c10156011c1e08059036601ca055c2a3052e171c58283b30d0e15dc0c6893f143101ce1b8849f04ae0954184800d0f4224fc1898326808f1a2c1e08d7b0a4200bc6c787570c06001c727889b07d23964486894d093e00fc0978f6b045a01647d48047032a066414381a7034a1b7c55782a3052e38543d687590d0e18040c88187031a023c3d0825d1cca1c0413181bb0b5a0f5c18990271796171c16183011e5e38042bb89a70cf619542f681551e3629042828f250ece097c7ba81fb1f1a287c1d485030e6e0eac39c90530bfa1a7c0824047808e01cc1e0894d1796037c416863f079622ec2e3857701560e9448b40ab893e243c4c2816a808f0f0402387810b5613ac41383590611011e1e0894d105a18fc1e58047079618fc24f8807036602ac0d983cb0c7e253424f8059099a243c00640ab815629ec51340ab80b2243c0064047960a0a8c4d383b31482064c574847309a5003615182af130a14d2003cbd30782001c1268bd0801306bc0064007800e3004003837106ae1aea003c573000e1e042d584eb104e0d6435d40078782011c00380590011018e4628b170f91002652882570f4205fa003c1bd039a12747d48e150396001c36f868b00b2409c78d8009154a2a845519053184e018a004cf1b204e253402c827b0156414c7d48e15129a1a2c5c1882d00c6278c53d84cd07ee303442186230cde099c52b87d30011018e1268e650b6a018a055c94d13da0e7431184b4808f011c600804706e20d5c35d40479e360f04055860b0c1a17e427584f1008e294413440ab81560f0402c817f94a20a8c12a82af035a0c2408c853507c60c34083c22507e902ae1e080470f020d6435d4047929a00fc5c1882d0156011c732817f13c629ec266834107ee303442186230cde069461382c314ae041a0bfc51d20a61a2c7d4902700b238542da8062820f1f4c59b800980121e3c3688091020d011e4a6882d00b209ac132826d18ea0ecc549837701c6039444081a7100e1d7c4ed88ab008e164c3ef8c20815725344018bcb15ce31b455189a702fd018e0978d7b0a42363c01787570c0618841f4864901563c8c328862f1c023dfc486803f045a393c2f6839500c6187c7c587370eea0aa43db82a304ae095414b82af035a04641aa8983028a3cbc38087668a3b25345c1882d13da2a844818b930c4609ec1ce8b17096a215c45f88db09c2171436986990fb21a6c3ef8272873b2a844a68b0d160e26944d385430739146628e8bae896b1a444e1449d96361272111cbd3007e127c18f87cd18962e7a08dc11b10fe038a08dc5c90362088a04fc3d905d6064432083ed06e2027c25a87a1129a0c840d9853502361e5a1f6c5c909d60fb2279cbd1104a1c8c44485fa800f22fc46d8885000d13860d381a5117913363af86a6893b230440187da88e31a0c13744379cca064417583b287db06c433a4383807e1fc427981ad05960fac1c187a08767016444987ac84e30ecc1a788250db6069c4a68271079601645e9862705ce0c7c151885113a10ece5e884d9049a19041e5878c873301241d9821507310ece5e8824d032214e21ccc63f09b2133211fc23f105a20943fc423f869e25341cc41e388e6290a024cbd3069e0e5c3a88049079618fc02c84d90c4e134c173831f0d52093460586db05560a8c14b8bd1034e16d4428854d106e1b140b38935086d0126238804917a62f44412834f1746203423f8825072e1b6c47b83ed034e28b455689290cce0ecc59e8a7b03c626e411f827288e301241e9849d106620b4238819100b20b743d6449d87a6093416e8641069e016436d81c70852189c30e408589b2166a024c04917a20d3c1f689f7051d0126042804889170b8c061811889072f5455580eb124e212a23fcbd117461f9a231c2eb11490eb65e98351075a1daa0dcc09b037106860d08b7a878b03743cc43b38cf2122c1e983510905097e4cc89ad04bd0ebe2628a8311490e6636d81a704e31d441cb8a0e810b138431383cb09ce2f8a027c3990d160432024c7510796253459e834f072e2f4c02c8a7b1256288c4db828f093a208451389f709420a1c0d386e307da189c18f8435024e137c1d786a517a2030c2668be30f8e24b435082e3056a02144dc83c50d72012402782710a310e6661e847e872f20bc40386da869f010c4198bd5105a20941e5846317a1027e0628140810b2f4c1d98399072e0d3c35c808504c6027c4f245a989923fe44d68f2f0e3a14143978a55123a27fc5338fa11f1608e432a83011c9e) (ReplayFast.packedGroup 6 0x19bc52085430ec20bf470a8391009e0e84056894d098a22ec52040ad958e2f1c5828883134626645e88e651e8a1a2c056829120a215ac2d440ad832a005c4b8406b929a3ea406084491ed613246c785491c02048c301890d1af617a433f8053008e17ac382822d00b2409c7bf8c7517a239943458e6f021a0e840568a0d01be12540358ab10cf6194431782070e5e3e2c7d08a670aca035c07340ad80b203046c785491c02048c301890d1af617a433f85eb0e0a31d47328e6f17a21a2c08683a11f5211247b584c9045a409c7bf8e150e860c0433d85050e5e040c0568567052241442b58ff914aa24744ff8a671f423e2c11c835b0caa3c641948f2e820704fc3cb82e30a69039e828856b0e31035e30486070bee05cc503831705221ef407340c1818212dc02c80c5027e035c4198b75113a07942a78194818320cc5ba889d03ca153c02c894d01821314604866f1482150c5e9876105fa04a40d98bc711ce0fd429940c1835a25344198b75113a0164095809b028a04fc0b880c101be290c1658bd314b62ef42da803f0206098a095c83316ea22740f2854f032904a601f85b5095e130c440887b0316306c16981190f46158c04886f70412080a023c027008e12dc09483c7166620cc0d6805901ba118c5e882e3027614d401582250f2e2ae40d886470c6a1212094c833035a2dd40f2889d0a9e009c023883316ea227406e84b7078e10e43cb805905c614d2023cd8f0a9217ac70081230c061c14116900b00b2409c7d482710ea22534828856b1e36290450880fb1ff226ac7b58e150186118c26489951e5e11241c48bd11cca10647278f45187a16b412e868b07360e4c180853702da011a056c021003e1c02013c12b00b20f6c06284b717a2009c555888f07ba242c4ac817f100608ca013c12b018a016425b813f07b62f4441980070346200c42c80a105c6056c0f68129004e02844198b7503ca22744368962804f0f1c247890b129a06c401380ad04de0044449858517a605dc3644129818a01641ed8bd105c607b40ad8803096e20cc42c80a1027e069417181ed10060164419813f16ea079444e854f04de061c473894d10d2045c2eb8a9d163e2adc55a812913b6170c572896b080106961e3848f121625340d8826f030e21a458484df17a615dc0bb8496834706b402c812b07b62f4406284b7027e20cc0d1812b018a016425b813f10662dd40f2889d03421a320d1c3c7091e06940ca417f955601641ed8bd1042a123c4198b97157e1be4062817f05c604640d1818b112630b20bbc177127d06c61e381a4834f01643cb82e30a69035e062883316ea079444e854f01ae0e14436815b041e083444b40d7896e031405080d703fe083c47341a588860a0c37c41a1910620ea0ccc797018a124c01f85b5133e220c0c58470832b1e5c02c82e30a6905fe0d9886482ab136419e8010825706b44bc8007025620cc46080c317a60c7c02c85b502de0b8c16581ed0eb215f442f846703c2147a09ac94d1066030c4018b7511422e7422781e5113a2ad42a789db00220b8c5208a430bae090c1d78bd112d61a4a095c12b10ca001c6c7812720a235ec290802f0e3e380402981551ed635ec2908603121a38042f4867f045a3ea48138bd3025e393c12e804f1c2a04d20aac83316ea079444e854f17a60b2c01f85b5093e030c435412b824e016409582ed17a231d4262894d11762902095c0071af61484017871f0c06049c4868d8f1c0217a433f85eb0e0a014c1168e150722013c1d0812b1ed641447d49027026b11241168e01121a3dfc6bd8f1b0c92393c2828169013e073a095c1a7106601645ba88a1057e2bf42a186e5014e0b8c54941298186200c02c894d0c7e079419e80110b82174c2eb857705c604640f6814b028a05241fa857d0a6a2d5c3964127800e0164171848b028a085a073c91f01ce03a43f5411f98ea13144a68a40800f06b4003411b91661ad204fcf1b06b5001e0038059013e064408d82dd08b5046e5ea856b1402280c16182dd10d1041e7328e6f17a21a2c1808e4f0b59041602c86e317aa20cc16581050b9215ac5008a0308e60c1c574819305c60c12082cbd50ad62a844a6847305361b540688bd3052a15dc537890107e1027e04f8bd1000e28fc5ea8b7310661b8c309864d00b215ac09a83cf121e00341e040af97aa20cc100409f800e0f045e88a3f00b215ac2d083cf0c9a0a8c157890f0a6a041c08c407397aa2e5c0fb406b83423c92033cbd510662a842dc406592ba2b4a008c8e707ea122a003c073000e016416e8260800f001c5e940098796127c01f85b5024e1c2c41c400780e6001c1a88c00800f0f045e88073001200fc003870f00ce16d424f809f036213dc1ba85cf002201b40358065011217e42038405025226c44c280af0439027e24f8a99129e22dc189830880e70f041268bd3013e001c1e0805915320fb425981b300e502a601f8883063e0d9204fcbd307820abc0b7803f000e253424f8bd1077a01640828ba305be027c0d885c909e60a844908bf109d202a2082c0070e1e16d424f8291130a05aa054c31912e1027e4a684cd14f62a6445184b31176289a033c007077a2cf454c83c1105a01642b9870f129a018c5e987bf0b6a00fc4ed80e5098a268453a8a81013e0b0c151829703621e044e280a9020a))) (q (ReplayFast.packedGroup 6 0x16d444188b1175e14042a740e98b6a220c18f85cb091e0f1c48f837f122a2b1407a878701d205e41fd40cf97a616d4441831f0f9a123c1e38915158a033a087c32d0ace155a081c83300220b2c5ba89ed113a07942a781ad17a603d62e580d7892600fc2da8bbd019621aa008c011000e1d7441987cb05d201745e88803032225e450180d7010e21a44b184db08a1004600880f510c903fe41986ee81eb274c0034011800e004450180f50dc60bf207ac83300220b2c0d680c313da0f3c56380c117a5035e37182fd064103063858883085600fc24f8baf12a221ac48a816115e60cb42808546802325e4003c00700222804501830710c902d62e58a94815b172c1b885b5070a098c3ea819902f218da03cc5f11571011e1b885b51626220c0468386801b2a8459a89dd12222f4c2bb8514800f003425b8833002228045018307004e016417180c5023227b41658b3507b62f4424783cf166628f4023800708fa1f32023c04709ea2d3c17e80790b6a2f4a03cc57d0dea125c1c383f502fa024400286df0575011e25b88290766061c03c862d0d79003641980111402280c1838027001a00444a68a490186280450189ed079e0164171811903da05142be804709ea06b40f080ad0a69011e5248833060e01644148b07158e0ecc40d8bd303c2061c24f861b008d02b60f58496808f27ac58c402780861b6a006c0c31f5200444f6894d1402280c183800d20a2009c1e78059016a3ea400889ed129a28045018307001a414401380590d16011c27a82cb166a0304175814115b215f4056826e818300443458a031f5227b44a68a01060e003482880271ff2363c2a48e010246180c1168053187a19fc2248f6b1efe3994737804f1c2a01aa05acbd105d6192c0c88141023207b448783b30afa0fd426f80ad907615d2035cd8f0a92048c3018053187a19fc2f58705074239bc264890d1af6409c3a183010cf614143978a55123a27fc5338fa11f16081c7928e4f0bd9011e7d4801113da25345008a03060e003482880271b1e152470081230c0608b40298c3d0cfe24346bd8f6b10523854210804f086e363c2a48e010246180c1168c3d0cfe17ac38283a11c2a13247fc8449204e3dfc3a183010cf614143978a55123a27fc5338fa11f160d6c78d40279b1e152470081230c0608b40298c3d0cfe24346bd84491ed6409c7bf80e317a63c6c70a812f0842393c0278169062219247918f8b0a0a097c39a8fa10ff500360088a0114060c1c4a6800d16b22c1c2bb89ed052217dc1e78bd3093e10243cb816a801b00445008a03060e25341e78059000e01ac00690510186011c25784c3000e128c02c8627004e2b1c0a2808f024e046408782db0c65003602384af09861a2c00889ed094611247b5894d140628047d480591efe02b455b899314121de417181ad0782003429a821b13c102b60038d8f0a9238040918603045a014c61e867f1af617ac382830700b2409c4148bc7133238547a28421009e0e842d48e65035a268a035cbd105d602943258191121e0ecc26f883b0dea1d92023c0c300b200441e784a305c606b427f853502960ffa013c63f067a06b40ca4011804e200c4328010804f00445558059008e12dc035802718ea2f4433c888e80d712dc555805901ba118c5e8888f0cf20e62023c011008e2192024c83312262dd45e8858b023d011e0088aab00b22534023823f01820124171888f01fe0abc3fc4047929a20240d9880700222aac02c8833004e011c0358c0f01be2a3455884c501ae1d3c51a406b802220cc013806b172225340d98aab00b202b44198011004e011c4a681b300b203cc303829115621ef41718534815b223c3578bd115b631d417584b1110210a40f685770ce1011e5558913008e10fa035caab176e2a44023c6090ff1004641980471182200c0088043125d004602388c11066009c15b806b05c610c40ad801100b20f6c5e882e310660adc25b88590862056c08c814b02922dd444e81e50a9e151c1fa8415030e239c4078bd301ea113c53585c315ca2ad40814011878e123c0568011063e2f4a008c94d00b2200c15b811907ea061c0a481ed023a224c008821908ce22d405a851e825315dc2eb411d89be2c2447385770b82174c42f81528207200c4a689db0bae045c4b58b1f080103d62fb86650a4602dc236406b808e25345248027056e016407a894d1066200c15b8b7503ca04d444e806a81eb03d44a68803056e18fc302806a81eb03d44a68a49106613146048a410a8614cc3b0811d05fa2f4c0f08571158e186a07ac859027e03d405081d703b6074c0d78b350d9103d6023894d149220cc4018027056e016442c813f05c6069c2b3831d015a10942a78467116a078428f406b8a9e17dc0aa85d705c615dc08c855107e9011e02c883300d6010c46180470182138441980dd096e06b43a88479078a0b8c339866b0cf22bd44cb853508960bf43cb832d087503064198043118613840d680590ea225345e982e3056e290c07d81370276265c2508535014e1e5c57a829105fa15c420980f480d706b441980c100d60f1c05684b716660652073c8830aee22d42eb88e680d706b403540ad863a243c3a5843c80d725347d480c108923dac6c785491c02048c301890d1af617a433f80530bd61c141168059204e3dfc03584c51102) (q (ReplayFast.packedGroup 6 0x20cc0068bd100f22384575802f0e8a1bfc05089d2816b170408940a1878e20cc0d685b51166040c2f8811c80d7003403c883317a22384575806b13a501e6017883301820f1c25b8b33129a01ac07a80dd096e0f1c17181ad0b6a0c7c03c829702e602d405080d504161bac1fc8104818338044b68d8f0246180c20c802f08923dac5e8868b1cca17ac384822d001a409c7bf8fa91c2a0e2461e8e6f021a0e840609051019e032414f8e4f0b5a0362064c0c120a238044b68d8f0246180c20c8bd10d1639942f58709045a38541c48c3d1cde04341d08fa905c606b401784491ed600348138f7f099216d441b87b5022a25343a8883316e615ac2d08af3079e28045018b8b17262ae41838a090b8e25ac06441159ff2393c2d6830101950416547865a81eb06b44198b730ad62bcc5008a03121e0c1c074caaf12dd01ae1e384b7166603741b882e3035a18fc33c834d052201ac1b682e512de1e5c163829706ae30942e0853518ba316c02580a10a5e004413181750ac1033e4a687510d6609ec2b585a11402280c5c58b93060e171c4b5854512bd032e33d809f0a0a29ca064ca5312bd03064a6800d005e00f63a881ad007a0a7c14b82e6807b189c2da84d9063e14ac1e5883f007a103437e811480f30c7c2da84b7078e20fc01e87b500f2196205dc4c9204e41445db8718805f00342db800d17a6263425b8bd110662dd405d8af301ba10e40d6837110662dd4579833b0b6a172c3c3802f053e27b43bd81e5068901ae0d680dd06e212dc33c838b06ae2bc2017c4b70f6a07f413784c7065a30fc3ea400d97a200bc02e80c3001a13d455080c117a50036006802f00d62f4a060c1ad05961c2c24f803f12ce16d41e187eb10d62ce4346832d0c5218ac32389cd07722a9a035c2cb035a030c41985b500d603041e7897880d700fc2e585b5078e1e6c0bc80cb023e0302006c02f17a201740178573001a01aa05dc3dd07c21cea035c1ad00d500365e982cb018615cc249803f13120032056c03f059606b41e18baf0a0e1a32035c0c516ea20cc5e9849300d6051412d406b97a616d401f8493096e0664056831b07be028435c81330dd500be5e9802f018a0b8c25b8895001a056c06d831f059616d423580ce801b0314419843116e62a841e38af3035a0b2c0358bb7147a243c006406b859606b406d85bb06ae0e2a023c5cb008e006c02581990c5a03a2017c1ad17a2000406182e303da3ea46bd8521005e1d5c30184190d16399441980bb1ff2393c72c8e6f021a01ac46080f509ea032207ace6517a21a2c7d480c3000202ec7fc8d7b0a4200bc3ab86030832393c72c8e6f021a01ac40188c1129a001c41985b50b8e2f1c18f849f059600fc0b7804306fa206c40a881f0ee20ed44b786cf029a0014360884081b30c0433d809f0a0a073a064c31f059616d442f875880d711247b58f7f1c0208b4165800920a2385403540bb81862534419843116e62a8457982cb02de00344878291079e2eda000c1ad129a27b4311883316ea227406182e303da001c0f2854f00662304401811700022adc55a89db068e03944b588bd14ae13145408a29112a09bc47385d7111618543838817048d000640188c110662dd44f6889d03ca153c06182e303da1ff421f85cd178e12e40aa88e712d6014413780c9040a23344ed817d00021a041314043859600fc1e1403398c60b2c01f85b502f621ac44089c680230f1c25b8ab8800f2f4c02c8007002220cc021876315d6071c01982cb017603d401f8bbd0746036404684f881eb2f4c0038011006602ec41980430ec60b2c57581c700b22ef406c808d127d02ee00885b7000d00ce419804313a62baa008c03314262f4c165803310ca016400881b3017603d2081c03f0d6d03d61e3803f09262ec438583c3175e02ac14a89150f72140419283b6817700440198007017600444038809006609640e040bb97a22e5c47088330dc21c8400282cb007e2aac07a81af036606ac11980d10b6a0fc2055c7bd0fd500ce5e98059002200cc40188c1000e172c37180ab0322192c16e810305320a5c4348535020e13d417e841b0a9e0a4c3308ba5017609bc030876b06ba0b82081c0331006001c05582dd0322016400886e30b9620cc46080d102062adc31882fd117a0a4c3c98963060a14d42e98105078e049c335822f127611cc1c6412785ba124c162894d11d622445be85d6820f200c190410592a62a22081c5cb0206021c4b1410390060b740c88869064102ae003803300ba2f42019c0111066040c0558033036602ac08180110596192c02c8bd3091e0f1c459811d01d100ce1658033035e06ac0678bd28067123c1e388b3006613d456c81a11161033e24785cb03a102ae0088103106602ac6bd85211c020dec30184190bd61c1470a83e7045a399461e8e6f009e0e840d981030022123c1e388b308923dac2648007204e3dfc5e98f1b044616d408386491e460d6c79780a90a0a3cdc7c58f450e5e31143ba836b07520eac067862720a224744ff81051ff102ae06881ad0596016401984f501562f4a08fc5cb007e0fac1c240ab807e2ef41f580aa8067123c1e388b30e1615f42e38577110622c448a8387065a17c404688310a8e00cc280879a81b31c2c24783c7128a132c112817b11060ec40d4853502b216cc2e980d8823b) (ReplayFast.packedGroup 6 0x203c2ae88e7016615f421580510ab6162405e808f0986005401e4001802210c418f894d1006230400580a50c96001c41980010ea2011c4498bc70bae137c06085770a861c0c2628bd90a5e2c72000c8330022230421880c300160bac015831f129a200c0528007027a127c02788930ba617045e385d709be2adc55a85770166276c42f80510002247c314862b1021013e24f82eb014a030c09e864b03220c14028804f002a014c27a84d918c21f543bd8557011a23a2029c4c3093e203c2aa88f30822156c05e808f0079013e1758191060a014432580a5163a162419988f301461f52023c0c305d600ac052864b0322043c1828051008e136c26e87d5112202c44ea80930201011e1758191060a01444018381106623243a880a50c96225c47988910b2a2754437887100fe2bd452e80a7098a10bc2f3403d81de103a00ac3cd0162107c3ea876e80232f4c005864b002a089c0258011078e029425b86eb15760bac0c881ad0b6a0c7c0d487a90882087c41f85d30b8214fc077852a802b00540238bd3129a263418f85b5007a280450183070186002c32583cf121e06b44a682eb032200ac02784f509b62f1c3d6896f00a21f544488092809f280450183070016192c1e7890f035a1d444a6898d0322203c02984af09862824250804f129a263400580a505d62a8406780f500f624e2027c6f50a5a09bc314862b00f62a9c0278bde80a70f3c487818501d22c82027c2c705f5011e005864b014a00544a680fb163a0cb43a88a4309422f4c41981ad131a0bac0c8831f008e119c29f891f0f5a00b44ee808b009d011e00a894d17a616d418f80fb0016030c023404f80a21f52023c64b014a2c7419981ad05d600ac617804716420f340c7404790662a842b587c30a56189200ac0c3002a280450183070016192c1e7890f05d6001c02384db09ba021c2c14047929a192c4878191101e02cc02382eb03da0294137899101aa02f4142828d0986126a00ac01517a5011e073821111cd00ce2d985d30b5d005600a800b000e030c2da831f129a127c175864b032220cc0f6816f0afa00cc27a84d908ce2edc5e38a8f021e0352019c94d05d6064456c80b3090e035410880e6802b00cc00580a505d6192c41981b3009e0f1c18784b7018a152c4a385890dd604f400a8149008e11142e086650ad5013e2248f7f00663dac6c78e010246014c11685490c0630f433f8e4f04ba013c0978d7b121a38540b4867b0a0a1cbc04f8f8b1f423ea453383ab0366127c00582eb0b6a220c06180d515b20a4427a80ba81ab07b44b8403393da002c0f2894d0065029e40187490181028e44886f2806320cc06a85730b96200c06181e515b223045ba8833083600c405380a31512258c17e828711220b8206ac57309260b740f2864b032229ac2da8b6307ba09345028107112615742878add05ee017432f403189260b7422c8939052e224415588eb006a00c443b828b05e9000600582eb018607b44a6864b0322039400084c50ff209dc46b88908197224c0874033835a030c56c89ed00662f4a05acabd07e902ce17581ed15b202943258141152609bc0c488e7066e0d4a03cc4dd0b7901ae55f82cb035a1c2c4f488cf15820dfa005c00b044500be1e782888017002c5558b3d005e253454e402f97a2002c03582cb035a08545cb8833005d01ae00682ec805f0f2c0798aab106a2afc441870b122a123c4a684a501d6249c0f1400d95562194451880708e5002e5e8800710660034461802f1006195c21882e3001613d43a487cb12d6030c47180c10e06253408b806b0526030c4198b59014203ec405802b014e0bc4312800f12c901ae0648bd3078e12dc59982930b960c7c4b1802b0afa2f642bb85d711ce10ac59d86ea80172f44006802f0cae363c2a48e151c3a1d5c17184311006171c5e9857700d6253454e8893167e02d4005875110661f2c2e580c300f20aac4b1857a80f30c7c461865705c6200c419802b00f2061c44380b30702186c0ef8948801741445e88e150cae363c2248f6b0d16399400587090a92180c20c8f1b0736200c2e38b15086213247fc8f2f1066409c7bf8fa90ea225ac24c8e6f021a14dc39885050e5e295448e89ff14ce3e847c58239139e1a4c20e40c98a7a280c09c40c1956e0bf42c38898816b030c18f83cb0c7e189c19e84d90f8e1d44050802b0dfa09bc21a84a10cb62912015c04b00560462050c2b505560b9a03cc32f002101ae3888a9710662dd43fe8861119100be00688c317a220cc0178ab715422ad403588e105b21c0c1d38725169e2d4c411821306d21fb42ed836702c901ae5e98bd1001a00bc7bf8e650d1608b427a8aa10892363c7008e150712048c61e8e6f12da180c20c810d0bd61c241d0806b20a201e47b580a1096e0f1c59984c91ff23cbc81385b51c9e1bd42d6870106021c7404f85051f161cbc7d0839f123a27fc1d4836b188a3cdc7918f1a81433ea405083011c9e16b2050c4c91ff2409c0654079835a1d244c6883d06760f1c5998bd30b6a0c7c11e800312dd01ae550894d05c606b427a83cb0c7e2d6431380fb1666131c29a804b02ce20ea017cbd3005e2f44006883300f223845758745035a1bfc403880913a601ac05082c7059a0a7c1e38833096e2ccc239823b0fde18b448782e5063e103405a896e8143)))) (q (q (ReplayFast.packedGroup 6 0xf45e8882517a6127c5508a8503922bcc01780930a9e019c4598715015a0174029404f801e01cc5e8819d16e62a6c4fa8825005e2f4c24f804f006101ce0008bd5007a0af412a8257004d013e31e8552807b2f44027800f0562000433b80730b9200f414f80c317a62acc013404f801e0ac4000867700e6172401e88e7053e030c22f8bd3004e127c18f803f079a023404b89210222017c58c403d80f2145c378400f801e00f4024c0c300021e2412587890492009a01ec00f0002021c158802b971a009e0278bd2801f000400785c9014201fc4bf88330186009c3ae875f0ea21d8417181ed0056009c3ae897f1066028400080c300fe003c17181ed0ec21d7c01e83cf132601240c982fd0e3501262e484870be6142c28488f5017900f606182fd129a168c2e488e705c607b421587c30fde07bc0f98303112a023c04d8a5f1102132c48f80b10a1601e2015c02b079e264c3e782fd168a064c08d849f17a500ae06185c911ce0b8c0f6842b05fa00ac3e187ef052e0b241678b3903de0c0c36e857b011500ae4a682fd0f862ce444a88810ab5009e0508bd100ba0284460897f10662f4400780010b92239c03f80c3038a0b8c0158085004e021400081c50186003c05088c112fe20cc171802b0b9201fc158857b17a6127c18f8a850f02217c48f826300f214443784027929a167c5e9849f063e2a1401e885f123e17443158049004d02162d38000807b280450187d7079e10ac45984cb122a09bc048862d000a034c34a81b708e5009e2e488e7004e1f14326854f15721c541e6809b132e29740288151029e02141314027807a1792007c0a112fe2f440cd8833001e03cc053400f814225fc5e88001129a01fc419802717a6169424f831f146202a406182e303da02ac1e788b3001e028c316823081572e443e3884505d902a647088f1120a1fca051c7c71229003e31389e104de1f1c00783170e2d012632386a2804f009c00083c701e22f4a013c0a112fe2f440cd8833000219dc053894d004e02844bf8bd10002028c061829f172e20cc0248bd3093e0c7c5e985a50b322aac361858e814f1d7c3b08993097d028e33b8bd103362e5c460883311c2157c4008473097e237c2728725109e050a013c00112fe19dc050802717a100f60dc891e804f20cc40185dd004e00f2050c07f000207143ee82cb0e1610ac051848117a606d405040a3800207143ee807f05961c2c21582b102e62f4c3e680a1893e0d7c1fe80b1011a132a024c8950092156a049c30905cd01fe4bf8833018600044f6807f0ad22e74326809309da23c417181f3112a13142a180e50ec22b22049c0010b922f4c2d2827e80ff01fc00086770781022e44a89df095e02162b1807880ff000412a825700fe0ff45e9407f800219dc240407b85ae1e0a038c0710ed9015e175815a80a72a1402582e30f5607b2027c3fd0f9901263bc8a08808f007c00e8017018a079a020c357000d00c60d682cb001100562da816f02cd0006000897e801714940174007807e16d418a8b9a8003002c3258007002a213400081ad00160b740ae81910b210056000800b0186015a003c00105f2002a000c0011426001a006c6790109001e4a680010016001c419800d00160054000848304b2263200ac0011066001c0058015001b20d459e8aab10ca2534451800d100e06cc11a8b91014a00c45e98037093e0c7c394403797a6127c0544031884626d42628c68802b000400a81b310c9005600a88350062007c01b895918aa2f4c18a82cb01ad00de0058001002a09642414035818a07fa018c83511060054018895918aa2f4c18d82cb116100c6000800b04b2120a00ac00b106600045558b7511fa20d42b98865129a1dec4f681b301e61194520804905d602940288883098a2f4c1f18991086600fc50380f701f2246a000cbd30002001c0058015093e00dc1e38035006222ca01bc803010e127c18f82dd0c9606442b989790eba2a0c1e78a03116600dc4a6880311262f1c4d784df136616d41238337008206245704037808e0c1447985810faa008c298403193da00c201ac803010e172c4b182dd0c96064401a85770b0223cc4a685d6806b00dc401831f010e00d42e58963093e0b743258191129a014c18f84dd0faa013a029c8f30b96258c18f864b0bae15e435c88eb127e01840c1404f927e14c201bc803063e021c2e58963093e0b740c880370aee087c4a685d6806f00d42e5896305ba064410f85351126172c4b1864b129a2e6c35c8a9d11d624fc02284f5030500d62e589630c9600d401d87d5006e22440c140478386258c3ea8896802b002c00a8add0f99005600580010ae6274c24f8979079e16d418f82dd0c960644052890f008e005401f82cb017e04b405588ad0a81011e4198aeb03ea06b45928939052e237403d883704dd00562da803f059602d43b84001800212dc00580a5078e1bac222844105d60f6c4a3805102920c3c3258191002a137429387d4802b203c3f0401191ce04a4294400197a60044401894d022e002c1758191000e20cc00080150ea2232405082ab0b2a25ac43988e310de032405386af085e00f423940158002253400880c31006002c00380151126084426f80b2802b002c0618001129a001c00a84db010e258a01ec6c70add005624f82eb014a04f40f6864b0322) (q (ReplayFast.packedGroup 6 0x3b43e28bd10c9a198a014c011001e1a14014801700320282014c00112fe27e453d894d0cde0044007862712e600a42e9802b0ce220ea015c4e70566018a014c9f914f6253434288e713360acc0578062802300044bf8011001e015a008c97f106600044fc803b002213d426c84db08ce034c5768bd10c9a0b740c8805511222f4c3ea8275093e0c7c04680690809004601d85d5000200444bf875d106627e402e80c30f962f44174819100aa017c31587c50c961bb4454815f12d20cc428888910cbe1bc4014802d04c60a64015405f802201745e8819112fe20cc3ae87cb05d2030c01d85d5000229fc4fc805f12fe20cc008805d17a21d743e582e9007601541b188910baa06441d6864b0cbd017e3ad874d148e2f4c4ac8779063e250434b857d011e100c03b808301022b2c1f9864d052e093c08584ac807700444bf8833000227e401d80a912f100ee03a819112fe0b74008800113f200ec0e285c9005a029c5dd403b80ea06444bf883311820b74000801114fe27e44b9875d001e200c02e8979018625343e580ff149a23945e980610c5618a43e2864b1712022c0c8880f17a60c7c038803b05ee1ae423e846f11d60d5c1df805f05ca01ec4b1887d011a2992038c191101e2f4c18f894d10be01e444985d30bae2c7c4238245054a294c36c887d066e01c454f407997a60c7c243865f0afa23ac1248acb0a620fbc205406180ea2f4c18f85b5001e00444bf800113f225e416e897300f200ec17b86b908ee0d5c0228061158a258c29a40798f8e113203ac01100ba2f42008c97f0002003c008805793f220cc5c88bd3063e127c509809509ae16940678361137a023c48f404f929a150c17e403581922f4a008c2e312fe20cc000880300f2064400884f509b22bb402781c300a225345e389a2802301e40c8880317a625fc419800113f22304007894d0022015c31686270c9e02140458bd301b6026c3e2819101860c7c24f803505c62f4c18f81bf0556258c1f7893f04f201d417b830b016e1b2201ac07d028e00d203ecbd301b6026c0c882e3063e127c42f807d04921bc40c080750a2209bc2ac898108ee048203ecbd3093e0fbc131893b01562b2c07e817b0d91015e008897f10062534000807903220b8c00780c317a60c7c24f8833118202fc02b801105561fe202bc0850136036c02b85770bae26a403e82490c961b5a045c5770a3614242eb809280fb0c7c1f78263012e01f44c3857e810b253403c819110060b8c00780c317a6127c4bf88c1000213342738ad505fa0214045405797a60c7c29485670f8e0fd424f803510be118420284690b1100d602582f708de0a72008c97f100625340008079001e030c5e9831f093e27e45cc80ed017e2b4455a8ab71376015c0088034817f25340c882e301860934320800d018213342738ad5017e0bf4042cbc7010901e64bf800113f22f4403c80d389ea136449e407997a616d40078bd3063e00044bf89f917a203b424f8833118201e442f891e80f30b8c0618078819f27e43af80f305fd032601d8491124103060478281080502fe26c857d08c22a1c2bb85d681732e0405c40bb90aa02ea05ecf1b0c9102ee39f8a67016a2e0415680b9a03e163405940b5a0a217fa059d05109f5010e0d68042815f19b41b940ad832e1c4a055c3d109a1029e24783c70235022e5ea8833014e2e6404540a9900616045e9831f0f820052053c31f17aa20cc3f4808b014616d4326857d10be2b2c20140a397aa20cc1f285b50df5022e560808a81430b2c467407f8b6a0dc418f8bd9002b13d43ea87e907aa2b12009c0470afa0c7c2da837108d60fbc03f8371008e15f42da831f08d60fbc24780c5002a1bd4315862912e2025c0468013026205240a5879e80e72f5400089e700e5026e1ea88ec812f24fc19340938aba0cfc291407380021d040f2864d00e5022e18f87e90b6a01f423040858052051c4d482990ee101fe27a87d50fd22b1203cc1470096046201ac0a515b200d2039c5d50655019e0628145011e297403b893a80cb123c459400797a611940038262801f003c00080af04b22f440008825074a25fa031cbd307a61f342da83c906960d5c49f8385033d00c63aa827c801f003c4048001100e285453d894d11762902007c94d00622f440008067015e19040c880e311260bac3d68b3d00a21334007800100622f440c88b3d015e190444983d90f42225c1314031929a00c400088071012285453d88bb148100c64128067000200c43a888c30db606b44b582cb069e238c4a6806480632534031803080cb23dc4bb88210eee294c3b9856f0b262c1c58889bf12be215c0be8b7910b9018e03380e300c600044f18b8317a600fc4128a7b1586188c1fb8c0d0cde02e461387790fa60b2c4578488806300045e98067035a02bc4a684cd00622534557849f007e2094460865d01860b8c16581630b2617841da89710ec206dc344806480cf0004057867717a61e0427585ab104e0d6433b86ba807b2a2c3a284cf1066230c5e8837917321cac47082d9101a00f44fe8ab51246252c1398a2104821a3a029c24909ba2e32027c4db0faa224435540498e4e0e5c11b403d8dc21e9c153400f97a2094403a81248003000426b800e80570234088400f801e0124000800f0562021c015400f809e25fc00784a70002) (ReplayFast.packedGroup 6 0x3c6c25488d10e621dcc11c86891285006e00d8bd280073dfc2248002803713247b5802d0b32409c8058959000a2f545e8882b00020b2c0d68e91007e04bc24f85b5063e00dc18f85b50086127c01f84c9005a16648058959000a2f545e8882b0596006c23e802c80373ea40148039156a2adc0188f7f006a241c4828b2304ce16fc1b783cf169e1b8c35c82f3103a206400d86ad0122016a01cc00517aa2f444158959005a16640148e4f1ff23ea40978f6b204e402c00081ad045a3a4400b8a9d1efe385444984490692106443a80bd0a0a1cbc52a873f016a0ab4059858d203e2e045338855013e125472c856d0a4215246bd8d8f11a21d1c17185df14720f3c00d40379c0206d43f58c1b12da393c11580c7083221d405e8505006e127c3398475127e02340a98a64806f3ea40158ff900623dfc224872f14aa1cfc05a82ad0166163480f8b8114ce215404f849501c23962003ce0112da031c20c88751ed6409c5e880171efe0384224872f1cb2295400340358892393c7fc8005025e3dac813822d00023a446c78549018e106443a80bd0a0a1cbc52a873f016a0ab4059858d203e2e045338855013e125472c8e150ad900c61a18a1b173227e406f898902121f14374402980522f5200dc49f0042006a016c001123100665ea843f13da0062015c5b5059606b40028bd516e62a8428c802f020500a6550801c8043023c223840a803f2dd44158b970ff9007643c880517aa2dcc43c87ff0475004e1fe85990025005616e800517aa2f4c24f831f002a0274047800b116500560c8864b15b2005454e80350e29002e005882d1056116200dc85f1631006655a8ab71645005e5ea8b99001d005644988f2800f125439f809f000d003e0078bd48027092415c400f93f214ea006cbd513f22aac46a4009920e1d32001c72f0005001e05a8855055a299c05c4005800210b2001ca550175000600480070ae60024000800717a6010401f85b50006124c39389e301a20b2c12c8043089e0afc11b828709c611f45eb4003801200040038bd3092629fc3ae89e317a2209402e88e10e5606b402482cb0b6a00fc5d880d102ae1f8c4358a6908fa11dc49f800506360164370868700060794420861105dd001e00780010012001c06f8ac2800f003444a84c1000d003e0068007018a12ec44a4007801a000400489e314f62534499866f00262534000800913c629ec3378933001a0514007809905d6144c52e805108de1174044895b0322192c56688ff000d003e4a680010012278c53d866f001a051400e8bd1104a23fc00783bb05be016408c801517a60ba423f85d8801f003c004800117a223fc159894d13c629ec3378933001a05140f28bd30082124c2da815706e202244ad82d104c601bc0bc818d02e6297425584bd0c662d5c2f7880e802730345e98a5b007e0b2c4c4400d800200244f1801317aa23fc3bd8769089e2ad45e8801700e6003461340178012000400989e30ef62f5455a844f13b629ec4a689330cde29345e98a5b002e0b2c4f8401780120004009877b17aa2ad44f1844f13b623fc4a68a7b158613d43a0864d0ed22f440c8857d0aba151c4498337135e01641ed401597a600fc020837109261f4423e86ba80272f4c0078001001229ec4f1894d0cde079417181ed0c4e16d43d840118b6a078419c8534801b03140264009801a000400888330b3a0022008cbd50013004416581ad00122f4a006c00100261d7400684d917aa20cc4a6834317a61f3418f835d002900361118001002625fc4fc8979001a00f45e987cd00820d7423e8bd6801b004400680170032006c050400d8002004c3ae897f13f20034010819112f2253453f89731066003c06181ad05960b74029801f0afa00a43f4864b0aba151c4498337135e02b402c84ad05fa14d4048864303ba07a424b402982ce16d45e9401f811e007c06683ee804320cc5e88b9911c21cac49e87530d9a2ad455b884f109200c440484ac801b0044014897f002600044fc89790042004c00089f9001a25e2014c2cb035a1c2a010c3d3001e189c4bf88330002004c5e88b9911c21cac3668065111a06a433e401f811e14344ad40138002004c27a84d917aa27e449e8bd114e2000400984d917aa27e427a893d17a206444a680290056004c27a894d000229ec26c8bd513f224f45e8819105d620cc008801f005a224c2e98bc71222165c4038577110609bc01b831d09b22f544fc8467002a01443dc822108fa11dc2518020806f26ec4918037137100b600984d917aa00044fc84f512e624f45e8819105d614ec3268c610aae1eb402887d5011a1aac0368417099500a6175822900961b2c2cb82208043114c4ec4013800229ec4bf89f912e620cc008800f129a19bc009801b0072051c463802d0ea2139c0d68a4d17a61f343b9831f0b6a1e1c03f84770a2207e2009c00112fe27e453d894d0cde00a44b98833001e00ac00f80210afa30940098bd2805b051c4fc8a7b129a19bc1658af6805725340008a7b106627e400787511186139c5268bd30f9a1dcc237847700fe019c2be40138026028c56a804e804327e453d894d003e008453d89f9005a06ac0d780470afa00ac023857d0ce2293c0ea81d9091900b656a804f0f862b1c33840218afa00ac010401f803a007c023899a804319f401089dc8057))) (q (ReplayFast.packedGroup 4 0x2e7c7278001000e014c0438027204e010c0028bd5025e1f3478d864b1ed613240c8900b003625347978fa905ba0b2c0d68e910e0216c438e8505000625341658bd513f20a3c53d800f01862cc450e826f019626e2001ce15069200543ea8025004624c43d68893153a00ac0708ff91136000a00acbd30086001c325894d035a0054346401d84c602c45d54009800e192c0c884f5101e2b640028bd5156e2ad4550801b129a0b7423d89f9051e00243bc80c301aa029437a81a911ce04f4019401b800e000416e82cb035a0b045e988eb0f99000e3868002800f001c1114017912a051444080fb021229ba003c7cd000a2f545e8882b059606b40038aab172e007c3588ac10c5a20d400b800517aa2aac59e895900022a742cc8918802f040c5e9400797a600145e8800717aa2dd44ac882b059600fc021801708fa00b200bc019087e27b427a80c3113a0b8c2a781ed04de225444080fb1311001e5e984c9003613d47b5802d0b32402c4ac800517aa2f444158001059606b41168e91025e010c003831f0b6a137423a893f011a2b141c385010f49001e7d48e151c9e0d2420c8875017a141400b802b1ff2001a00bcbd5025e393c5e880171c2a0d2420c8875017a14147d490271e5e20ac00e8ff90006027c24a8e590ada14842a48d7b1b1e) (q (ReplayFast.packedGroup 3 0x24c2000c0c3000a2f545e9800100860c7c0018835007e127c35c85b1001a1f340038087167a2aac4a682cb035a24c40098a13107e00ac0358adf08ae1b6426283348007006c4a682cb035a00145ea800313da030c4988019002e001c0028bd5059606b4498843f09ea2b6416e81ed04de010c5e94003800e014c00d82dd000a2f54325808717a61f3418f849f00062ad455b8009001602740478447175a00740618b2300460502005c007000613d456c800517aa2a845e9849f007e0c7c5cf80430c960b740d6868d04de0114008400397a6127c18f800705ba00145ea8003013a023c005802080072f4c24f803f063e) (ReplayFast.packedGroup 1 0x2f3c5e68223059606b40028bd500062aac0008007087d0006002800317aa2aac16581ad0002023c5e9849f0a4a22cc01780078186))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080090000000400000000000000000a000a0000008102000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080090000000400000000000000000a000a0000008102000a0000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080090000000400000000000000000a000a0000008102000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 52, 59, 85, 87, 101, 103, 174, 204, 207, 219, 235, 250] 0x4000800080090000000400000000000000000a000a0000008102000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j11.mp hpred)
