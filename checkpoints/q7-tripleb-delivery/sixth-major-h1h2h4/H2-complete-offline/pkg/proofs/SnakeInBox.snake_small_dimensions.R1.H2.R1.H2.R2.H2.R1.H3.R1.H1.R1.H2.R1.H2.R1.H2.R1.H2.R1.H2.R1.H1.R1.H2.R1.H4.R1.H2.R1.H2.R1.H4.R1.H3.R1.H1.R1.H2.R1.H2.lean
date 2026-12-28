import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d21a432849) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xba56d236)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf3de0258)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd9dac248)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x720dc1a833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10d613266)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d2394628a5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xca58d240)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44e88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x101dfc260)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe5dc4250)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17e2ec578ab)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x117e2826c)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc357f23c)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023f470881)) (.fork (leaf 0x19224444809) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xfb5ef3dc)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ea1d439835) (leaf 0x144858))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe05b924c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x111e1c436)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c638a7)) (.fork (leaf 0xea1cc31853) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd259d338)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16625c49883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10760740c)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12a824)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb255d2b8)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11fe38270)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846f8d9)) (.fork (leaf 0xda1ac3182b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbf57723a)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x12622c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf7de825a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf21d439855) (leaf 0x144e82286))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdcdb2362)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xde19c27847)) (.fork (leaf 0x1b22644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021c436851) (leaf 0x140850))) (.fork (.fork (leaf 0x104147) (leaf 0xce595242)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x14620c11803)) (.fork (leaf 0x12223c46889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x131832)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e43b859) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe7dc838e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11be3026e)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da39471865)) (.fork (leaf 0xfa1b43584d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x4f01e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xfedf63ea)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe2dbe37a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ba3544e895)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x114e22442)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61cc31853) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd5da4346)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10a60d418)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x104a07) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12b8a6)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xb6565234)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13a844)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(filled h 14 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6b85f)) (.fork (leaf 0xde1b435863) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbd5732e4)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2022043c861) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde14427847) (leaf 0xdbdb035e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x20230440841)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10e615266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea394628a5)) (.fork (leaf 0xde19c2782f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x121812)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4888f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x102dfe3fa)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e634c59873)) (.fork (leaf 0x2ec1f83c0770e41982b036) (leaf 0x14685c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe6dc638a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1378be)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d2394718c5)) (.fork (leaf 0xe21b43584d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc4d82302)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x5)) (.fork (leaf 0x11e23445883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xfcdf225c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12781e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x17a2b44e88d)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x113e2043e)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee39c71867)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd45a1246)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x13a2540e815)) (.fork (leaf 0x1aa2644a893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10960b414)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xeddd4254)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb4561234)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x121e3c272)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc157b2f4)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x18624c41803) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12e82c)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23a472869)) (.fork (leaf 0xea1cc32855) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdf5b724c)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xda1ac32863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2b3))) (.fork (.fork (leaf 0xd219431845) (leaf 0x110e1a432)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3a4738e3)) (.fork (leaf 0xee1d439853) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x122894)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x15222414809)) (.fork (leaf 0x16228448889) (leaf 0x151872))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x105e04406)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021e42c839) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x103153) (leaf 0xe9dcc252)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc738e3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11de34270)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 4 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1da3a4728c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x103145) (leaf 0xc8589310)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x72064)) (.fork (leaf 0x19a2744688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xffdf83ee)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf21dc33837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe45c124e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da394568a5)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1368bc)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e61ec39833) (leaf 0x1428d4))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd7da8248)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae2644b893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1338b6)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1021f42e83d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf1ddc256)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb8569236)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x125643484)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x128649276))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbc5712e0)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x2022043e879) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239c728a9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdb5af24a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10de14266)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xcb58f240)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2444788b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1025fd3f8)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe65c5388)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17e2ec5b8b3)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x118e2a26c)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc3d802fe)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023c470881)) (.fork (leaf 0x19226444809) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xfbdf03de)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21d42a835) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023f44087d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x11361f26a)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61d439853) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x123816)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x152874))) (.fork (.fork (leaf 0x10aa13) (leaf 0x108e0a264)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xecdd2254)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb355f2bc)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1398c2)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61bc35863) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc05792f0)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x18622c41803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf8dea25a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1d439865) (leaf 0x145683286))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12681c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b22644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110619430)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x10c147) (leaf 0xcf597242)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12222408809)) (.fork (leaf 0x14224446889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x105603262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e43a859) (leaf 0x14785e))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1298a2)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c728e3)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x138840)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340880d) (leaf 0x1ca38c628a5)) (.fork (leaf 0xe21bc35867) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x5b036)) (.fork (leaf 0x19a2444688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xff5f73ec)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x2023c4768b1)) (.fork (leaf 0xf21dc39867) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe35bf37c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1be35c4f897)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x115623444)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf61cc29833) (leaf 0x13f677282))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x124818)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x154878))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10ae0e41a)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021f43a86d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf0dda256)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x10a13d) (leaf 0x11b806)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x124e42274)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 38, 70] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1b43582b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x11d80a)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x20220438841) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12d8aa)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23a473869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x143856))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdc5b1360)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xda19426845)) (.fork (leaf 0x1422644b889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x134838)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021c437869) (leaf 0x13866927e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xcd593242)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x11620c05803)) (.fork (leaf 0x13e23c4580f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1035ff3fc)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e43b875) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe75c738c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ba36c668cb)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xda1ac3284d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11f88e)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x7)) (.fork (leaf 0x19623c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfe5f525e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe25bd24e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3345688d)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x114621440)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e61dc39863) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd55a3246)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa2744a893) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x109e0c416)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x102a03) (leaf 0x149862))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xeedd63aa)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb5563234)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x122e3e272)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce39471863)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x11e88c)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x13224444809) (leaf 0x14c868))) (.fork (.fork (leaf 0x109159) (leaf 0xfadee25c)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d239464869)) (.fork (leaf 0x1ea1d439865) (leaf 0x146685286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdfdb824c)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xee1cc33863)) (.fork (leaf 0x1ba2844e81d) (leaf 0x2b7))) (.fork (.fork (leaf 0xea19431845) (leaf 0x11161b434)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61d439853) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xba1340e80d)) (.fork (leaf 0x12e25449883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x106e06262)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xeadce252)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb155b2b4)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11ee36270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xde1ac3384f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x109145) (leaf 0x120890)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7506a)) (.fork (leaf 0x15a2744888d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x130830)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xfe1dc39837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x128820)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1622bc568ab)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x11762726c)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61cc31833) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd8daa248)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15587a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10ce12266)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021fc3d877) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12c828)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb956b236)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x126645274)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 7 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d21a432829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbbd702de)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2022043f861) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf45e1258)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12589a)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10d613424)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcad8e240)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2744680d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1025fd260)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xfe1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17a2ec5a8b3)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x11862926c)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639471863)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc357f2fc)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e470881)) (.fork (leaf 0x15226444809) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xfbdf025c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21d432855) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe05b9370)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e440879)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219422825) (leaf 0x13583a)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de39c718c7)) (.fork (leaf 0x1e61d439863) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd2d9e33a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xde13c1780f)) (.fork (leaf 0x1a625c49883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1328b4)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12a8a4)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb2d5e2ba)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x139842)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023846c8a1)) (.fork (leaf 0xf61b43582b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbfd782ee)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x14622c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf85e925a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a473869)) (.fork (leaf 0xf21d439835) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdd5b324a)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1cc2a853)) (.fork (leaf 0x1422644a889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110619268)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021c434851) (leaf 0x1408d0))) (.fork (.fork (leaf 0x107147) (leaf 0xced96242)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x18620c21803)) (.fork (leaf 0x14224447889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x10815d) (leaf 0x1318b2)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021e43a869) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x129822)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be36c6b8d3)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11c63126e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1da1b43584d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc758723e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x5602c)) (.fork (leaf 0x15a2444688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xff5f725e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de39c5786f)) (.fork (leaf 0x108175) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe35bf24e)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3545a895)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11562326a)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61ec39863) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd65a5348)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10ae0e264)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1021f43d83d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf05d9256)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0xb6d66234)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13a8c4)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xbdd742e6)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x20220438861) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12d82a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdc5b124a)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xba15426845)) (.fork (leaf 0x13225c4a889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10e615428)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea39452865)) (.fork (leaf 0x108a0f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x121892)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e27c4788b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x108177) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe75c7250)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c6b8c7)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11a62d26e)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d2394718a5)) (.fork (leaf 0xfa1b435865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11f80e)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x85)) (.fork (leaf 0x19623445883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x12f82e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3945686d)) (.fork (leaf 0xea1942a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12789e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ba3344e88d)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11462126a)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce38c638a7)) (.fork (leaf 0xee1cc31853) (leaf 0x13d673282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd4da2246)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0xea1541a815)) (.fork (leaf 0x16a2744a893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x109e0c264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb4d62234)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12263d272)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x11e80c)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023fc778bf)) (.fork (leaf 0x18628c41803) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x12e8ac)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23a472869)) (.fork (leaf 0xea1cc32835) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdf5b736c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xea1cc32863)) (.fork (leaf 0x1ba2844e88d) (leaf 0x2b5))) (.fork (.fork (leaf 0xd219431825) (leaf 0x11161b268)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x19222424809)) (.fork (leaf 0x340580a012223846010) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x106605262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xea5cd252)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb0d5a2b2)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11e635270)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1bc35867) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x107145) (leaf 0x120810)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x73066)) (.fork (leaf 0x19a2b44688b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1005f93f0)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xfe1dc39867) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe45c1380)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de39c578a7)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x116e2626c)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61cc31853) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd85a9248)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10c611266)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf25dd256)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb8d6a236)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x125e44274)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be36c6b89f)) (.fork (leaf 0x102169) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xbcd722e2)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x2022043e861) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf55e3258)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d239c72869)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdbdb024a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da39462865)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcbd9031e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2444788b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x102dfe260)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e638c59873)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe6dc6250)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba354668c5)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x13783e)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21b435865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc4581300)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x20238460881)) (.fork (leaf 0x1922a444809) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xfc5f13e0)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1d432835) (leaf 0x148689288))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe0dba372)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc4087f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x113e2026a)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ee39c718a7)) (.fork (leaf 0xf61dc39853) (leaf 0x141852))) (.fork (.fork (leaf 0xd214424809) (leaf 0x123896)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xba1540e815)) (.fork (leaf 0x16a2644a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10960b264)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3585b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xed5d3254)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11a804)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12163b272)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0xde1ac3182b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc0d7a2f2)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14624c41803) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf95eb25a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1d439835) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdedb624c)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x20238440861)) (.fork (leaf 0x1b22844c889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x110e1a268)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xee1d439863) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x122814)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1322240c809)) (.fork (leaf 0x16224446889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x105e04262)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021e434859) (leaf 0x1478de))) (.fork (.fork (leaf 0x101153) (leaf 0xe95cb252)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc728e3)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1388c0)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca38c52865)) (.fork (leaf 0xe21bc3584f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x102145) (leaf 0xc7d8830e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x6a054)) (.fork (leaf 0x15a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xffdf825e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x2023c4748b1)) (.fork (leaf 0xf21dc39837) (leaf 0x14585a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe3dc037e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee35c5b897)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13683c)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61ec39853) (leaf 0x142854))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x124898)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2744a815) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x133836)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021f43683d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf15db256)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb7d68236)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x125643274)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 22 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf61b435863) (leaf 0x13c848))) (.fork (.fork (leaf 0x10210418821) (leaf 0x11d88a)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023e47b8d9)) (.fork (leaf 0x20220430841) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf75e725a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21d439865) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xdcdb224a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xea1942a845)) (.fork (leaf 0x1722644b889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1348b8)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021c437851) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x101147) (leaf 0xcdd94242)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12620c09803)) (.fork (leaf 0x15e27c4780f) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x103e003fe)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021e43b869) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe7dc8250)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1b235c6a8d3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11b62f26e)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da394718c5)) (.fork (leaf 0x1da1b435865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc658523e)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x87)) (.fork (leaf 0x1962ac45883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xfedf625e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ea1d432835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe2dbe24e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x17e2bc4f88f)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x114e2226a)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e61dc39853) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd5da4246)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2744c895) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10a60d264)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x10317b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12b826)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb5d64234)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12363f272)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc2d7e23c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15224444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfb5ef25c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239454869)) (.fork (leaf 0xea1cc2a835) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdfdb836e)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf61cc35863)) (.fork (leaf 0x1ba2744681d) (leaf 0x2b9))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd1d9c244)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x13a2340e80d)) (.fork (leaf 0x16625449883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x107607262)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xeb5cf252)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb1d5c2b6)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11f637270)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3a472865)) (.fork (leaf 0xde1ac3382f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x10c145) (leaf 0xc9d8c240)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x79072)) (.fork (leaf 0x19a2b44888d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1308b0)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0xee1cc33837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x17a2ec568ab)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11762744c)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61cc29833) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd95ab248)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ce12422)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c8a8)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb9d6c236)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x126e46274)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a44347823e8903101c465447b8c021a8a23ac76d08e9118630d846088eb1dac11f424d849a11c6391893a88d710f4125829a88cf0ed44c783b688c7086412a44578d9a115a10ac215126d118634486be88bb1ba435d445b8ee208fa22cc29d13220a62048c0910b1224d222bc7ef0b45114e1d883b9013a0f8c12744518f3a083c3d1444f828a0f42226c9350272072221cc6730cee0b3a208c71f0f39103e3d289cb0f45102647f87530f39101e4128827047d10163ff880512950ffe260890d12690b3e3d683fe859b0b34167823c842b08543c683ff8f6209521f9c5fd104e178a1f8c663137619721f7c0f501ee093a1f6c935039225ec0e24215926e1e2410a878c87d70b1c161823c85970b2c164823c87d30d741b183d38e9e1f621e5c2a30552093a1d5cd971b4d0b7616e8bee87530b745f6439385ba2faa1c7c2dd17d10e1e16e8be684ef09dc584438584ee2c1a1bcc27716090dce13b8b0286e309dc580428b85162bea1b7c28b15f10db61458af686d70a2c57a436985162bca14ac29515bd0d9e14a8adc86770a5456d432b852a2b62194c29515ad0c860058ace85b70b6c53f42f985b629f217ac2db14f50bce16d8a78835306a452f42d585aa293a176c2d514990b5e16b8a40851f0b5c51f4279946209e41478a2285cf09e450f424d925a09320a4c92d029100e6494803885cb17dc33042e381d624c2170cc010e46300a16ecbe300022f9202bc27b00ae0a0a16cc9330c7226a431b42d394ae2964168c577010e24da14acad304b62b52145caef15e2051e3018605126a051c49d427795fa097c57f4269957e2af44b98a9480172a0c00582b505b62ae41348a6f14fe2a3c00582db03522ae41348abb15422a8c54a8a8b14fa0b74536426995562aa4532896f14cd002e17082e305b62a0415a8a7305b2298c16a8a5505a609dc145829505a209a40058da51b462792005c00b13e509a61348a0085a30b445054295852a2862145c28b145109de13b8a3885a70b4c52342e395062a4a170c2db056a06a45528aa7152a2a0c5478a7f14e20b7652f8a5712d2296213cc279141a095c507427984f2284216dca7504ba29da15ac1a905b229820d4c2db05ba0ad41478279146628d45168a211446287450881a9141d0b7616b8a4285b70b5452842d985b20b5c1698a4485b30b5452942d79476000c51e42d59492096452542d384ee0ad451b4277851609dc513428b852a0a2c50b429585a20a5450442d185a20b4c6d18da113c50b4e00589f085a309a44ff42b584ee0a3c5124277851609dc50a428b852a0a2c5034295852a0ad46d08d9f13c10ad600589ee852b09a44fe428f84ee09e45094277851609dc502428b85160a3c6cf8d9d13bd0a3e00589ec851709a44fd427984ee280c13c828b1b3636644ed428b801627a213cc26913ed09de13b82791b3a366c4ee4279801627aa13bc9f904d324b44fa400b9252279a004c009134e002a133c009134a002a132c0091346002a131c0091342002a130c009132e002a003c0091312002a002c00512b6001a12fc00512b2001a12ec00512ae001a001c00512aa001a000c00112a6000a12dc00112a2000a12cc001129e000a12bc001129a000a12ac92f1256251a127c92d1252251211fc92b125e250a11ec929125a250211dc00b124e002211cc00b124a002211bc00b1246002211ac00b12420022118c91d0015087648d800a843722dc00542198e6a001a10bc731000d0856397800684271cac003420f8e52001a106c725000d082e380800284131bfc00142078dfa000a102c611000d080e307800683bb181c00341db8b2e001a0ecc595000d075e2c9800683ab164400341bd8b1a001a0ddc58b000d06e62af8002836f156400341b58aae001a0d9c555000d06c62968002835f14ac00141a98a52000a0cdc0070a4a00120ccc0070a4600120cac0070a4200120c9c0070a3a00120c0c0030a3600020bbc0030a3200020bac0030a2e00020b9c0030a2a00020b8c0030a2600020b4c0030a2200020aec0090a16002a0adc0090a0a002a0acc4fd0011055e27c800882ab1364004415389a600220a8c4cf0011053e26680088267114c0044131889a0022097c373001104b61b78008824b0db4004411f86d2002208ec3670011046e13480048233099c002411784ca001208ac2630009044e13080048223097c002410f84ba0012082c25b0009040612c800481fb095c00240df843a000206ec21b0001036e10c800081b3085c00040c3842a0002060c213000102e61078008816f082c00440b584120022051c207001102860ae8004813f056c002409d82b2001204dc157000902660a98004812f05440024095829e0012049c11d000101fe08c800080f3045c000407381460012037c0a1000901b604f800480d7026c002406981320012033c0970009019604a800480c3024c002405f80d6000202ec0670001016e02f800480b30174002405780b6001202ac0590009014e02b800480a30154002404f80a60012015c04f000900a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x23c0384139926a04e4291451b90fe220428e851a89af0004112837b043d002600484d6889f23fc49d8903120a113c49a43f384b60fca280c44100120d6c273850081df16944d885aa81d703ac07740a584ba02921e8c3d1127519ce31d893285ff0bfc49b467180021c0a337c8731275198e43d893a8cc321d449d426584ca245232ec0050e6d196e438893a89f721e449d426784ce13ea32ac78f126d192e3c589368293051c0a446498002087a320c78d126d18e612d812085fb0bf449b4301860224da181c303126d0c1e183893686eb09841ba4305860a24da30cc25f0c31115612c80708843095c016426b800a09aa1edc3db12750f661ec893a87af0f5c49d415f84be057a131c26308a9018e0018062883b107449e4211884224f20e1c1c3126907160e289348383070449a4007800e08420e3c1c71269108e211893c8c6f18dc49946318c6224ca31ac639126518ce31989328c5f099c48b462d8012247a074c0e91261039e07389308c5709642b2433b8012140217ac9330cd6228c31b42d786760bd45638269157a2afc56485c915562abc54c8a8305ad0bd617a862b05ea2a0c16b8a9b150a0bcc2c982d305da0a3c2d682e71436257c50e462b952a2a6454182d68c2f328427f8ca28c2b1ae44e086bc8c271b34287461192021a242b9460f8492091c204893a8c1b02cc058823c8c171b2c2ba85a68c131f4c4e687d88c0f2cf43368b3e8c0b10b449e4603870208f2076c0ed12610b9633282e483bb0fc40ee866904a917fe210893c8b5b16b45174487890e35aa2fdc4871ad10bd617a8ab485a70b4c52d45938b2629a22a8c1cf039a093c1158551050517e60d18977034d17d662882ab18a517ce5c686ad171d17be65087b3194517ae37688090b6a03a22f4c08f0bcb201c49845e38fde141c3ea873b047d178613d811104f9177e5e486ed178d17765cd8b9d171a2e3c5c0898716f1173e37486b68b9b1b2435c45cb8506257413f45c7845e0bfa2e2c2cd0919106e49e838d087e106a2e1c1430dc624d22dfc35d0acd16f611784ab076116ee3d787ab129516e611583e3076916de1178499076116be46785318ea624da1eac9350396071a190c12b0a290ae618987b3126d0ad61be842d07610a561ea893a8517095c29842778eba1d6411f41a998a20ae4629400b8b5e16dc13b828b05aa2bb414a800b150606a4545832104d22a72005c32104d20ad45508ab700162b422dbc599162d16be58c8b2886cf166458a42d586ce16bc17a8ab705aa0ad455145af959a0bd45598aa915562b2c55f897515790bd616a8a9f15060b5e13c8a8685ab09e40d48a8c84f30bd42d785b705aa0b5c2d682788b6f0b4c52e45af8b2629aa2d6c5ad126228b42a78a2a8b5b28ac0268a2c8b432f540038bd68b3f303c0028c108b3b335c4048cd48b3734ec2178d3c85f3361c1338d8885b7363c0048d90856b06a454882db0b260ad453741a985f2166c16981a88b37164c536459992662c2c3118b0c85c3300c60082e1049624ea2cbc1cf034602043f48936837f06fc49a459586ee114a2c9ca650122299a2c8cabd157e176c2ea82548b1f14dc2d1458d84ba093a2c5c75b0ab9162629e863a8b0f17dc32f45818002089410f457f828e024435081be83bb19640ee865c8afb24d409e85228aef24d40e281bf012e05222b9c8cb13a223420e4c1c9126915be039806d034115ae49e843d0845159e1e5824f008211622b1c6351265158602382968aa3072c0e681d1049e0aec2a889488abf061c0c4823c8ab70a0c02b83b9076204642ad455d91be205c469455b813a093a2acc6d11265155e080824e8aab10a4218894881af0fbc127803301ad154e25281d10345154621482bd050515360c480708a8b02ac498453387c60f94127452f85360a7c4b0880f126114b649b87150fca1d6c46f85248a5724dc3c689c90f1d14a649885b9037a16da293c3cb04f914963c4893688c71e9c231879c8a4707340e34521837e071404b851f839e093a28ec5d70bb2252a28dc885110221fc44182550ba2174c4a545199a3a221c68f45178f8a1f0c3e482550cde252a28ac1a112ca0692217c42f1279144e1c1841c8a2315b42d1445b8ee6116a287c61f0d1e1ae2259c6cd09651436366861b0dda1aea285c6870d0a142639c823e8a0f1dc439c87d489fb1b3427e44879aca359c24388e7126d118636684608a0b1b9434486bc8a071b3435c44ff8f821eec12a44fd8c361ba435d44f989560bfa27bc4751195135e40584d689eb2d0c5ab44f3971a074c5c744ed8e3e13963d389b50f4103be077893089bf1e4449b44db9166107a26cc61f0bce178a26bc6f3123d107e20f893c892706ec249441f8836266420f44d5883624f2269cd4f04c63542231c1d508c5134668e8d1f112a225c12a40f1926207f407844cf81e224c2266c807081d03ae498896d01d5024604885871261130663a8c88897733841308ce2896335c4258444b859e1e82129c44b04a512d622182988967186c22e4485890a35ea258c4851af112b6440887f1295128e43b893a894324ec43989d910ed127621e829a892b110c14d447b921211ea0a6c44b0299124e47f840f08a2076412a44918cce19ac4a5448b9a3a0f9c68f44899266190c3258634890f35942568d66890b35d41328d768907)) (q (ReplayFast.packedGroup 6 0x86c28b400b8b122c64428800a90ab24f4676838319dd1626570812b15c50be62c4893c851f24cc147854305f1214e6c282da90a30b5c16a484f8a961e3a426c6071635211e21e83d0807f00fc01784209083227c44e82548427084c27d483d9362137a113c227106b091c32447fb869a1fec49b42138426196a247c48f091920b647f882c85630ac41274427884e2522169c66504a909e66928d270916342c688426984f209a4169483398b620be6188c44905b0b3c272840f0e3a15ec12a429592760a544c883d890571ec42bd87a2904733fc68848218e3a095240ec09100e1206e1b38384902b2d8c5b5481389361232408c08d0149203e47f84c512751f1e1f087c683ab1e9c0ea879c9013060c1314801993232ba3f6cbf104662fca3f5c43d084509261248648826304c44a441b58c6606d431a47df9a2a349215cc2b9049d1f6e392859d090a1a8c1b384b107091f1e1ef89488f8b2dac5c047578eae24f229ac53505151f0e2ba86d70b451ede36687b68f7f051c32d40ad815a02bc11e47bd8fc61fc425647bb838625e40e247b9847e1e9414547b78c361b0a3dac6910c3e1e3c24146bd8d6e26fc35e45398a720a2a3d2c6270c4a08fa3cdc62908391e6628d87730f2314f4077461f8c42187c11f478f8a760a2a0a0c1410c711e3613e898d05011e2e02b8789915624ca3c3c819103608fa3c0c70b0ce11dee21687568ee7220c44282548ebb24cc31185028eb302bc39e4757883a25f4211460386fe180a3a6c1f703fe25223a5c2230c9104fe09f86388e8b020c17f45138a2610b239ec03102c6108239bc083126d1cd640f8821047d1cce3f5834d126d1cc6104820b0cb51cbe30d86c90d7d1cb631386b68e5710b449e83770ad51ca621682108e4f33f468946a999fa343a1c7ccf1199a0e3a34fcca719711a761b58c968d3731f464b469998fa324234bcc5718d90b861708c408d2b30b462045a1985a311a2cfc5a10b3d1a4e5c98ba68d072e4c5d6467996ce2df233bcb671705134e2698b568ceb2c7c59a432986522cba2efcb1f165d16be2cd869f1975166e1c3869d19510e1e1b5869b19250dae1b5869918fd0dae176869718dd0bb6176869518b10bb617085df18850b8617082ed06d60e1c5fc42e185c230ba176c59b05da1a4c5df459b8b321a0c5d4459989e219e45ca44f189b219dc5bf44d989b219d45b444d989a616bc5ac44d386e216645a2437186520dc4598432986d20ca4590416582ca1734499402d84ae011c01643ab8c4e1ba435b436584b6208434784d8863b0d9418e403b86ca00ea128c4f104a1052e278814a84f309e435442d384f22abc169859b15890da613c836907562ac2243c4d3090d1a8635084868d4b134c35247258d421a9238bcd1b1a551c4668c8d2a8e0b346c69447039a3234a2380ccf71a111bfe67b8d068dfb33141d446fb993e32d237ccc9d19691bde64f8cb28deb327465946f198ea322a377cc4d18c51b9e6278c648dc30de461c42dd97660b7236ccbb505b91b065c58b9e8d632e245cf46ad97162e82355cb5f16e5002e0058b4e8d532abc1b442798d5209e454446a9950a2a6a16dcd7f05b50e166be82da86df35fc6c143679afa360a16ac2d516710b9e16a8b3680170b540058b3a85af0b9c59142d58d520d9c1c2836f05ae0b5457546a985ce2c9a353c2e716490b6e6c082da890b35cc24244879ac6121a352cd61090d17ee6af85fa8d4735742fd44d39a72134a350cd3709a516b669a85ac8b3b34cc2d645939a62164a1d4ccd307510e4e66883928977333c25d859d19b512ee25d8ce68d3f329434ecc8f0d3731ec34ccc6b0d2f315434acc3f0bbf0b84615437997fe0de21b9cbfd06e50db65fd836c8b3f2fdc1b542e1870e177c2cf8bf505c230122cfc59f1825177e60e8c1e85bb2f1416e432b97860caa179cbc105e516865de82ec870f1a4c1c385a11776177c5e545a18b422f62349cba50d072e4433ccb7b0cef2d9433acb550b5f2d042cccb2d06e30ca458e436995860b4a194c59b0b320dc41b48ae515820ca22ccc599161d166e55683ab950a2a5a147ca1d051d0be650d828e85b70eac16d82f91b190b6e16d8d9487570eac2cd82f91b15166e16d8d9289a7134c6a6859b1a85134e2698d568b5b16b46a5859b1a8116b62698d548b27164c6a4859b1a7d164e2698d5287530ea42ce8cde875312ec67543938726167466e4393897633a21c7c38f0b3a33621c7c4bb19c90de61bc838f05c230321c7c59f18350de660e8c2686e70dcc1bc82e118150de62cf8c1886e73074612436d86da0dcc1708c0886e7167c60b436d983a308a1b5c36b06da0b84603436d8b3e30521b5cc1d18410b7616e836b0bbe2f4a1b5c5a117c10cae1d4832b0bbe2f42195c5a117bd0bce1c982f30bbe2f3a179c5a117b90bb61c782ed0bbe2f32176c5a117b50b9e173837905ae2ba41b642e78b322c4a169c2d306e60dac1958ae685a71664588428f85e6164c16982ed051e0b9c2d645899a8a11146a34557999633242ab8cc9069a332a2abc7eb126d0d8e40783631261087e000828300ae155c10f45178f8e145a2b4c49b095e12ac2d745218a4224d22a6c259011e1532090c25b02c204fc090456584b215a42b245878cca161a038c25900ee01c2291c9330cd2162228ec259014e) (q (ReplayFast.packedGroup 6 0x16de02080ea8aa30ef449a42e9879609fa0aac09708be11cc23c8155117e231c09389370eb624cc17484130c461ae448c86d1033e0b443d986410c96227439988290466156a174c933126e1d6c31c85c312762754216893707620edc08982330132225c44a824f000609543e486fc82ab24cc04b89370fd211e423984e902aa01e404985c31276051c2db8097126e1d6c22f87d906c615443488689118a187c49a81350796098417486cd0d751546366861487f71e34019855085d3230435986e90dbe24c4020824f02260ad443f88810bd620e4317840484c324ec14c829d088a1c8c32d421b91fa0a620aac097126e1d6c26e84e308be11cc234847905d2049c31c841311fe055404b87e9126d05560aa84e9012e24dc3ad87d906c61f5423984790c7205843118419082616dc34488c1090623c443381b10796179414c8105049e00ac020827f126208cc374890f1016137c1f886cf0cca086a0aac8d50d7a237c46e86ed0dc61f6c1db890907aa05541fd82611291242646a86bd11be236437586df076e22344a547818d92187c35c45e58a5e1f621fbc68111ca2352174c45f08e611a423c893b05d224ec04b89370eb611cc23484790f0208cc38a85e50c72104c20c83d107b204141fb824f0006015c42087330f9215c42954781926e237c3ad87810fd224da174c3e707b21064205812705d1179649d84e9012e24dc3ad847308d2048c21e83d1020a1fa43ec83630ace17923c0c9370f66137a2dbc0970f0216da478c93508d211e40e6850d038d1e0649b870d0bd724dc46f875b126e1ecc37e45c38c7222e42e189108b6f117c2f581270b6d17ae04b89370eb624cc36686150fd223043d984de8b6f08cc15a43bd8246073428a42eb824e067a174c639077a0eda0d5c00304a9047e08981170b95025e08f841905d61374271845f08e611a423c8097023e1064222842d05d613a422f847308f21d941748053005624cc3668781118e1a0434488c5126a10f430d84fd0d7624c437586df024e24ec31c85b70342051c0d584fb0bd61ef43ec47818d9a1852174c25b0f020ba4348861485d31d942f182a905d1025e04b87810c290c46117855a81471c7c33840978d021a2404b8935049e0c4418584371292028c0e5807903411e063668932823f10b417584e909ba138c22f847308d211e408f41f5903e07d20aec71f02b91c863ed86bf0d12070e49a81c712da070a2e6c25304990c760258930812f048c31c80970341047e08f893286371fbc3ea4313824e0ec20fac7390f01057639083d0825b0d2c474411f9236047c34085cc823f047c368819f00fe084208fc2110c2a1a2449a861b0d761bb44628765012601fc05187db037e067c0aa81cd01220c4c08f801b0006186c0ae812d056e23c2096c915025a16dc0f8854303ea226c18e866509fe0c6a096c2c105d1047e4848949025a047408f827d00560a62189c24f020a045c189852f0f45246e311821085d309f4174827e92331a043648614922f07bc0cf491585820d2c019827c81471a04344893507aa072c05181a292271bb40fe891190fa1af2487c61b08b923c63b2860906c6201c14c88f1126223f602088fc92132524096811d06161d941278609100e0a640208930920b00cc1274901847e101c38f87390ce10bae175842c91fb041412748f98a6e120a479c7bd0b4e18bc28d48f18a5e1822175c2d105d624cc04184578a82115a396c6e30e5923be40b88ff11a91cbe371872e85d7117c239846908f20bac177828300ae045c12788eb91de1a0434489350246073409a81a50c7218a43ed88ea91df24cc366861491d7156435d406585c6019407348e9845e10b413d48e7833e026c0d148e384520a0a42ac0f901f6252209bc123026e18e241ec42d0b79120648084808fb71bb437181c68e6b1cd43c046fd926e20f432542f985f21f6a350c2f90d41155e2ab86fc871f21542ab838e8b270be42c944bb8aae12ea353c5890d4d167e3f6859e86db1fb41b645998b120a3c2cc8bac86e71fb41b946e18fda1b82173c58905cd0b5e2c482d685ab162416a436b851e1fb42c4836b19210b8614785890fda0b82278c589051e13c21c3c28f0fda16241c342ed851e16243f682ed18d90ca614785890651134e2c4828f09a50dc62c4828f06e10da62c4828f06d109a62c4828f04d113662c4828f09b22e0a355c00b0d551a762c487ed051e1a72392c2f90e49121e17c84868d4b0be435245ad85f216b22cec2f90b391c0642a87008dff215437f43938aae0e4a1d4c557198e0ea2470c85519e5234642a8cf48ffb1ff431748bb898610ec1af820109ce0cea45cc1430c7122de49d88b5828a071a455c4f31735226649985230a7a19a444c48a190e20dd44a4489f8ff218ba44ec64b138e190244dc9330ce622664dc8562911f092c3d3488b855200cc1404889926e020c25582fc91071a2448188ca90fb1a2449a46e5957e172455e45058d12141437289bf0d6d21ee3d88879837a1e8a43bc28f0b120dc430384f490eb1fa43ea487384fa21c615282a7129121b60e781cd0ace21a61e58243053d0bee11982fb05a21492042c083010a1492433c73b10bf1f943ea44c7901e131a42ec5f518bd215e2fa8c5a90a70be468b82790e2e1a942ce8851890a1a8c25888528a2f221c1fb893a8437) (ReplayFast.packedGroup 6 0xe4e66183928c77150c31d471b888a24f2262c90d098a24d236ec6dd1265098622c826085970b3416547078e361c1a264c1770e69131e26384c8844f0b0c11343f78eb60fda368c6d112791d1649b84ab0e89213e481893511fe203c45b461d8c3a213a3bdc729127917763bd893c87230e442ee41f58ee207d206ac40301a905061c681408e571cac49e46758d4e19d249fc7e90fb124e6498808d01d924be47f88d2925b2394467492b9206233a494c38b124f0e3411e49258d022332491c6e30d121eda490c93d123f10b420e491d871620d248accc10725244626288d2921315042a1827a920b21c414148fd86ba0cda1e9c7e907a523ce2ab86fe91e3146449d4319863217bc49b48ed900e1f62165c769059624dc40388eb8fd21f62033c93101da2584267406180c2019c0d148c9995622fe4708cbd097522ce00f80170d761ae437689c50a42023449a489f8d9a2042034c06d00d115662ac86b68f77007c00b89350a3e02343dd48878206172449846858f7624d2320c06d00e6068a035c06b00de068a2d4c5a7135216a2169c66905a515663438685047d01a60398069034615643e44639803e007400b851f0c81161604885850c710c666508319194521b655f8abd02061b94498485f804a08f241cc8ed0c5d20a62ac88118d76271435c47878916134449d47078f0e1c1c338469f8d3e0e3a35fc61b0dc61afa3e4c6bb0d721bb44e281c486370c6c284c73b0a111efe67d8cfe8f27045c2b7824e8f1324ec1f2813d05291e0649a8b770be61d9e5c08b968e6f34942ce464187de204228fc1cd0a3d18e605281cf12690f46162849f0919043e1e8810f07b111ee23d89348bcb1d8c3b3823e8bbb0b2411188348b8f00c413d44278856109a2aecb9d0bba2ddc5c045078fca1d6c4338507047d11ce49d88170ee613ea238c765100e1822235c8ff0ab9118e1b187650c110f9e3ad885e86931874145c53705150a4e3f785410b4909ae3ad825b8fd21f520f7c1ef08b9092e1258470848b09fc4c5827c83b30b4422b87e50e6d06f6216852683571ccc3f485c7126d029e05380a9047903561f384011276093c44a81aa81a31ccc3ec409791a2340a043c5070faa1cec241403581aa049c2748035012e096c26e84e308be11cc23c8691118e1a0434488c51182232412285e30a2a24d40e881cb079603440de8087126624c4366890e837b0f2c14185270f7e241206ac6150d9a24ca068c0d501a2067a043c4290aaa21541a4835906e900d6093847308be13a4043847708f211a404b864111822324340825b0d22178c3c08689126a23142f288eb04d611dc23c846908e613a404b845f010e179432088c5118223243df8689126a1e0412780031052066401a82d1046607642b8880b0df900d601a88b90286106449986cd121e143449881c70c96118c1e5804108d500d634489350f7e093c0018829127621fc4408839006a18a449986cd0d761bac36f87bd11e61f644538404806b096c34885e30c7208440a383cb03321efc12780030466102c01a87e9059e1e4a01ac937131600d43668932806b149c01a802b0b5609840de81db06c61e8a135c3cb10da0f2c1688301033e1fa42b885590fb21f241b18003049e0fd4135824312762014149862911310a4e31c814704c20a4c1088789113e1e64499486d910e104c499828304fe1b34436488784b61a442f183cb0d1224d431c88b9028e24ec4438839050609fc39987d906c60984015824f04d60a4c108489d8a6e18ca436c5430e66168a41cc78912661b3430d86bb0dd61b7c47947bf846603f41148111126e1bf43f487d90a5e111420c843d0f2a1efc31c482990821dcc49d88b9028610641ec480b93160c0a3e4c8410ee624ec0a182948f03049c21682b5107a0edc119822b126e1bf41f38403049e1fa410c893b0006149444b87238ae20952320c6410c291b4622187288c831b3449945eb927610fc1ec43f587ea221c49d4087810e179646385e48b87039c4b880e88b6302443ce414182c205022a8c7330fca0c0a281c0910f410fee1f4829c82bb111421e893b11fe198a043c25b010e116c239846908f2049c49986cd121e24c428180930832188c2f287210d122314241850d126a06fc048815d07f61e72281c6cd0b86140c49d8639028e198438f84830c29140e462861487f705743258154861324dc18389670601091634086890aa1086e30f8502810f021c34086d11265021e0b981690e46025c27484dd09c6117c239847908ee1a2446288c9126a021c10d80830611086e3448935077a24dc43383cb024e14542f588b9087a104c32587d90e660fea043c93302e605a430f86cd0a6e1aec04387e901de1f642d185b105a224c41b186cd002a049c0cf81a1016a07c40e8864110e207cc20c821b04a621b4126824502a9021e49b8087060e08ba391c9330c3e1b3435c46d182e605a43c0434d809612d2043c937069a262c2d1808706010c261a58309045d192e1b1880710da24c22f5c93b02aa1c8c10d87e90fb1086e32084190a5d055649d86631376198204bc12709d2025c49b875b0fd21f641b185eb0d1224d446288c702aa11cc23c86410126106449984fd11e224c41e5821b0a5d190631c88b9028e04d449d84fb0cc20f2c45987230a5d17ae49986cd0c29179649986cd0c29)))) (q (q (ReplayFast.packedGroup 6 0x17e24cec059049d266e21b8978932f1ba435d42138c7e19141094995812e34524c9c98904f5171e1a585c693230d2c4be498f845e0ad2106c20d085a24f24c3c6930b3d083649d820d0e3a05520dec24f006606f2106c76511a624ec0cd81950ee62254106898706fa24f2106c765041e083437e498b805e09124c3c22f130d26262a18932930f12641dc498590e2252421b829e92ff08bc141497d80660a1210ccb6309e62dac3b3420f841e08640aa479f8f42274c3cf496b927a0df427485dc8ce308fc2f2867092cf110c14b49598f4202440734921824e048223fc51f03910da65418368842f2db45c0847e841b083410b8154921b1cd462448ef8dd622c4316467f8cfa19fc11f41e18796078443846e5825206821b4c36904d21b945554875926e1f9426f48158d9a1aea30ec73b0c39128e25189cb09f51fae0b0816305991e6e029805b04fd16e611585b912ee0ee21a0c33906811d0e3408614860f0bcc5cb8baa80db0bfc03683068977234425d85890fda0a3c2cd8cbe85e72344179437991a20de22cfc8d10b3d0cae468832a8db3234436c42dd91a20b72170c8d105c10bb646882ec8e7f1fbc3ee472f8c0610b4212472381660114210450b8e76142a38dc7f70a82168a20fc443083d199e625885c8acb1d94465451782520f941db4151973615742f98814829f05440a783b6892f12ac0cf43f587ea145c1274383870624f223fc4f3172d11ce30d893287e7125c13343e79276196c4ea866e877f19ec39742d99a160efc68641bb8f6206ec3d142cb9a42348c28c8cfb0d510b2669082b19a3a347c44b896a8353314462981a9056105b646f88ee81bf19cc061c9ad0c6900ee36286cf129500e649980390c46243201cc2c90ed224dc3f4803911be198c0b6893d08ee0b6401c82cb127a11dc06f803b088a108c216403b85921da449b88df0cc61fa4026897d0b0e030c1648937002a004416687690002237c39186cd007621d216cc93b0fd610cc16c85ed042a1b3444c4215842a24da0b6c665018724dc334896705a500ee0d7889a80730f9c165804d12fa24f42328477002a00441668769059224dc06180df00020ad4216872b025624cc211879b12761c6c2c3803911b22374460897f07e600ec23b879b12661b34291403b8a5a0fc432f86ed0c0224d416788ff0fd211bc23f87690afe1e8438e82550d9a1c042b284728073037c23b897d127a10b43cd80c312660b2c026872b1276108c38d85870522119415a812b002a2484164893700220b341f387e90ed200040b384fd0d9a05b4498826b0c2a00ec020873f090609fc0d780388a5b199c335840488e714dc11f43e787ce11dc49d872a87cf0b2c026897d127a11dc06f83e7085a108c3cd871b0b0e24ca1f3c2cb127a119423b801500220b343b482c9126e030c06f89330c3611cc46f88d911ba0ad4216812b08460a442e58609100a1ffc1f387410e8618dc17a8667129511ce164801500220b343b489330c36030c23982cb08ee037c21182910b9624dc3f2893d08ca11fc3f5871b0a5a0ad409583e70e7f24cc49b87410e7e1d0c26f86370cd20b3a239c93d08590b2e165893d08ca11fc3b482c90186036c06f898506c60a5c38d843d12b21ffc40289370fd224f4239893d085911ce23986d5056926161648937002a004416687e90ed21f624c1c0c9019609ea36bc2b5085a1b5604e83b888e724cc49d88ff04be24dc46f881708e624ec36e86d70db61b5447384ad05a2260c0aa44739132259c23949838f2a14aa4acc61b12650b2e06d82cb0796256414e497f8fd21f624acc363002a00441668769059224dc3f487d88a5b24cc49b87e5127623fc46f8817115214b438a82d109be1ec4167897f0a7e18dc2b185f10256245a486c47701be2482391c48311dd08563918214859711dc06f893d085a1e6c165893290431a244ac406980d218e603e86388cc724dc3d6890c88e711cc3b985f71042198a4bfc66905a61dcc38e8662908f211c49d42cb88de11fc16586cd116624c24bec0df08ee1d5c49e842c892b0f2c24a497983a2072c4a4497584be0f2a4b9c08d00cd0b2e00a8011059515e62bc856492e324d40e6813d0385258614f89610535175e224804b052d17462e885d709a125be498835d008e108406482e291a32ee436e8bb685ab234416a896d16650b5616a8b4a92db2cf459f897f165525ae68e80d51a3d25a62ba86cb0b45259e2b8821492c706dc12a495f8e36135205ac19f016a068245cc187071a22e24aec9810339256e222843d09f5256637186290d6d15463f287330aa2044c17f4957885a089413d49558e7614d23f5c3890fd5254e025835d052d25462b6862a929f1e744e7879e929b093c28f808100c301ac32080610149251e19e822f00ad096e13b825a928b1dac2084943917e25062f78caa8a9f24cc33285ed0c6901362a7804d1261243638986fc8d830b3c12a871d0f4d0d061a08948860b24dc182896b060d1ab636086ad171a2e3c5c28b79130e2dda439c7e50eb61f72380c5a503ae168a37fc55510e5155e2ab870087530ea4380436d87521bfa179c2f306d90b9e1738b4a91a30b545a6470191a21c02470c8d11a0916be25d8ca7197d0de61c787ed051e16242d7437386e61fb41bc8c3a916f0dcc61b473586e630d225dc4bb11c1) (q (ReplayFast.packedGroup 6 0x1f641b183cb069922364468d1c944325ac2ae454d9262058c0b0823d0c1a1532397c2250e5e287e0b0823c943b04a428a475983d6069a024c0490eb1286e1be842282ff05ec0bf824e94331a0436486b893b3233c4ec88cc942f24c407a8938942b2e5c19549c18e6a2702509c107049d1c3e1b4870e942319041274445888a24f2507c9150aad27a662f86868e1f19d44f0436f86de085237ecc3d0bea27a21b7c70f0df9099e253826685b70dbc16d4a0d83160f422f9c5f3157d282e6558392941302ac47e46598dd21962503c8b71891281630688fc938f15c44e343858e1a028a1b3c3670709280e34086cb0c291e063c0845494030d1416749e784d2177a4e0cc491367317c2c149b1991a1a624d6c49f0106068a2b6c56d0635250e34d894280c70104031467796c62dac33b89e692df326c65742bf811a170a0f0c979057e0aea0efc1e103be21c243ac01f0e7b0234290473b8332064c10a470787961162378c8e11a2a122c6928717138102be057896e8db305cc0bb870686e71b641b942dd85ba0dca370c6d90dc1121616e86e086df12141b74367890a0d9a343c9ad0de118ee4d68c868b0726b464242e785ce26ca16ac2d513650cae5d8832a8a732d244d844c98e7a24ca18ec363100e0c7414c446386ba118a16cc173099107c636e81f081530b64685402d815200b21bdc73b0a71089e095863a842f0dec11340a1842e21d2039c073014107ee498885503f6252223dc9350d0e160c371847a8b6f24c407b85b68a6b151c29a451d80ee14723f6c7ed1a3d27fe020810705c527f66578c8d193127ee120864893f30fbc171454d811e039a044c07b0a9901d604480748ff31fe441c49db910e0f2a4e1c1b1047d269e4ed8d1c911b223468f490791e632bc4e148879262221c4d3462d920e18b22cfcb970d050ed61da8930842f167c10b42bb8576147a4fbcc8d1929197616787730cba09522ccc48302d90bce2cc82f293eb01941e5480d8796093c120829c85f31c0c17c46f38de620324e3c7b10ca926e627a86768e2706644dc46598a9619622cdc59d0b26166a258c59d0961197638e87130cb926d662e89b4937b07e43e3459f8b3e2e5a419c833138d17ee55f8107157912c62438593090a17ec1b784b105b51a4e25784990a4917ce55e81091379167e2f98b788b1b1a4c2cf44019a3a347c2688403080216324f9c1fd01cd0ee620083b893e3245404b876893df238468a49ed9312168a349c9d10d2527ae6148c3d0bea1a5a49fc93f0b45035644b80d493d331144ee49e790ea13cc5cb49e588f2117c0cf49e384be093a1eac93503ee0f521facbaf06550f2668e83f51a3d0b6668682d90792268a4f0cb471361277e15188e293bb316c4da42bb857625e20c8c5df09e9063e0c78191047926064c081c093b7255468f49d589ea2db24e8c4f50cf1273e2fd84b0939b30cc62249cb8cf2261a4e4cc5b138f26d4640485790ae26d243acb6d16ee1e045c08874938b3254464445597560bca03ac07508a9270e48a8703012e345469289c18b3a1a924dec10b12911f7e41989b485f31f7c17c49558802100c12748419a3a210468f473d8cca17b431b4045808a02a439e41fb83f60b8a1f9c6e3126900b6018802c869f07b41a783f2868b151c4aa431389360c4a133c34504cd1a5e34a869693771c2405149b983260b3c2bd84cc8b87170c498492591ca2492316c6eb0c591afe34486be91eb0234127434191ea234a08cc1d103960d0408c49b7825618d24d5c2e504aa15240ee49518e3a1392455c6871155128e49d85f7112e128a49fc1b30b4d20ce61e8c290bea20ca468c7e90b4522ae2c189508a570b3c2b8852a8b5b16b4352459b890e17ec2cd416d8ea605b242bcc3d1866311442b480d901a18b2429c1cb0391214640784bf11a507965c681e5171d206e40387dc827b04f40af41e981de26240f488510b4d123e25b848e805f00bc4d542e185c21a5a3f6c88d1126252a3cdc5db04a91a8e55e886d0f36093a2cdc4850962206a165c93b1a16344416545898d4612c22aec74f100e24fa25dc4af11be0ec21c7c55d11562a0c25d43798aba2a0c4558378851f157454188ab11a20e3c3f6828f0b12166c65c47698ed2214a43bc8ab150621da17cc76905f11a5e2ae86968b332a0c45585988de3157437844c18aba13021b5c55d150622ac468836a85c32a0c45582e089e32a0c45584f0870f15744558a8311a20e1a194ca830651134e54188ab09a50dc6541837084d32a0c13444f5915613d226cc8ab15061362355c8ab0d55002e455800b16be2dd234ec55d11562a0c468869c890b1da424244b18ed212c24dac55d18e126ce4558b5c936322ac5ad49ad8aba31ca08cc28300ae046428f49ab807a10824d4c93b0bee22142514905868224124d3c08d01d121463fd827a876b07e407f893882630ed409881538762054c1da42ed915615745418c3d05d91a963b486a510a126962798b7690830fd412e884090eb2e645b186788d071a0c17940a18236028412747158e2a21d23b4c769127635b44858d6e8ed335b42628d6e8abb319c3b48c6886bf2e1c2ae4357926214cc032835706be1f1a0f4c5a7135616aa0f2c1e903ca093a455cb51031a2d4a345c93516f22e14455418d8d16063449a49a3877225dc1da49a18a3e) (ReplayFast.packedGroup 6 0xa5a02fc0e7052e017c06d82be827f287421685cb05520a8c030410f91be11ac09d893b126a0514123851f01e2207c30a818d0906072412b808f011a08f415f838304dd03c646688d3031a213a03bc93106ba012c46f844308d61d4c09d893b126a05140fe807707060e341c588cd10a206343dd813901e20f2c12182a080ef237c3a9846b0d9a0124087861b0c2a230c03b410f926204ec49a81fd127607fc0a2804b0d9a110c46688d310a20634427844f021e1eec1ea81bf02720744123808f01e20f2c14082bf027e05e4095861b0cda19ca140c5430a8209fc14083390aa9086e0c6821a898f130437a448f914e1fe207fc935126207f40c587bb011a12dc07480ff1291109e49a818b0a3e22d449d82cf0cba09741278139089a0ffc28143a388520a9c2e5434f89ba0d3a0bdc93503fa062c0bd41c5926a062c25b81c482f70a9c15482a30796147c09c84b7097a21c442a817a838b07440e243a1915e00ea0efc2a30552077a0fbc24305460a820b7c51f056625e2086c74f0c11022e367862e800f24d40c5808b0d0a12f425b89490e9a07ac0fb810d02de001a0f1c4af0a29077e0f181de873f092c297438590320e121cec6dd122d0e6601d867286b7092c4a943558efa1e8214ac48f084d09c6167895104a909be09b8243049d094e438855505050946345821907ea115439a8666849b1a0447289d880c3147c030824e82fb24c44438a1282b723fc2b94159830e24820a7c6cd0d71012630d804882771a2449540d98a2a0684168871a80930a543a98233088628cc02486cd045608bc06c838306ee0e741cf8925127623fc2b9818d09fa24c402581fd02761fa41e989f9063a0aa428f81a105a2168c32a85a70a7a25d4167413b926207f40258381044a0d74306854d01ce023c301842104e20d3206cc22f18ee08944c6822b00922a541b48a33052a1d4c22180d909fa24c402581fd02760634340868f0d221a240a78159126207f4025822506ba153436841598fd20f4c4fc831d0ef6108c4b382a9057e147c04781c5079a0564126825104a613bc26584eb02b6131a0a7c92116f224c40fe8cfb029e0734226808f057e1b420a7c93b028a17bc6468d5901e232dc2838c291746241a09dc75d0da103c649881fd0096110c1ae860d0a9a0b8c032899d02f103663668753074a237c235893b028a17ac2628851119e207c4188837113a120a03bc8df0d9a234c467881f09061aec29b8647113501c63768a30809328cc14a87530886036447f817d04562634112804907060e041ce8399073e234c2b9818d143a14540e7851f0796010c40483551262011405383ef06b608f2024c29501b228cc112898d04561d4c47f817d08860e8449080f108860a543a98a3301b223fc0be898d044a0e8411583a3052a0364519846b044a2634115875311fe05f422183430092157c49080ad047a096403b88070a0a04ec347892d04e617e436e81eb03da1aec37685dd09ce0cc41968071012209bc20481290272092c14f814f10e10e8e23888070fb21ccc1398211057e01dc0f785f881e324c402581fd008a029c11e808f01e203dc1f7851f143a1134344856886b7023c07843558886063428a851f008628740e783cb0f6623fc3a984e50eea0e8c03b819f03da23b40c68a1d039e0f2c0e8829906aa0d6c28043a3847a012447643a183122572139c1cd0fe909be048808b08120f2c12780430f6504ee36686b8822b010c14c40d992760ddc08a8931146607f4025844301b20d8c18e85c3052e09bc2f480c112b9036606c83d2822b157406cca3301b224ec08a837681b324ec024893103fa012c1ae85c3011e0364221813b0e5d036606c8926822b2864112898d088628cc08a8049068609cc49d81450abe248411e80ad074228d42f5824b098a108c4038331103a253a1d0c3a307ca0e8428a87f5839e06f20fbc1f710a509ce517893108c609ca317c7f50c5d28be517868f0d2224b2517c6cd0d7124b6403892c93f30d8c1ae87d8925b1424439417d8d0224b209dc93b028a24c40fe804b0886138427380ab06ba03ac4fc8a2f01f605f409d495d857e0842483c4f316c61a9c16a8b6f170a2e6c1fa87351276122c68686ab0d6212146978b191446086422a86679862199c62585830dce326434386fb120d245e4ae891682fb12e42a681fb02fa05e2235c75308d5045608a80fd146918be46e862e8a0325244bc81eb034507fe26181ff0a0128d649d814507ad28ce14a8443126a1a24481856507061d743bd4a318d9a1aea517c0c1052d28b62458d20943f093c1e58043054125d644389748c13201c30447998aea115a15fc163143d078e0f381e3049d09ce139834c850f24c414382bf0795146e697859c836f14f407781b7113501f63cc851b0ae216a2030c07d00c105ee0f5817a8f67092c14d45858f3a13943d98584945724d425f8a29828a06fa45ac935097e22d2513c129049d1d9e5b5876708a90d3e218834e944719d430389e082f705ec0034295852a0df2510c407014527e64988a2113f10a5630d8294944303f408882a092e724c407a8972852b288c510893112d61d6c22187e90fb20d8c1a6826f084504ee49d813b07ca0a5250ec1cd1439289607e811112c1288e5108a230d121b3435c4a2392d624c4489875b08f211a43dd81390fd2))) (q (ReplayFast.packedGroup 6 0x5863f68d1c82af24c404789f282a71c8c11e40c39266124430d81530076030a0a9c9330c3612441cc4133856e098a08cc6071265039e04885b301cd043e19e88e882171a2446540ff91fe1592078cb63126a2de4279836a815f2d8c49a8b7909e6272a04fcd0d0de224ea03bc7e7107101ae1b486a7166627842ef84f50cee2d8c27882f3134a1a0a024c0170032006c2df4007800e012403583830ea62492035c0490d02110c0b2877a8093001c024844300ee1d6c05789310096244c07f838306fe0ddc1c08999127618440358611126a24c43ad80a7023225cc47f85cb079615cc4698129039a06340f1406b8d9a1fa44fc81ad052e0d3449a82a90a3e0a9449d89311226012c3ad844308d623fc0788573095e063403589350252113404f83ae80d70f2c03585cd06a501ae25787e91262221c04680ef03d203a4484878500d6055c1a840ff8886001c03b810f02661b34057893100961d6c3f489f9021610b448d881116f20d3415485f5052e2a5407f8aab1ab201242f7846b19f6268c1e38d0b191a054a04fc08f057e027a0a9cc3d18522d8c35582690d4e0b545b786ad09e62e145cd86e10dde32dc5d183f50e6a34bc58c8c491446317c10c868708aa1bd461888f30dfa18ec64c8caf122a025c3b48d1519fe1c5c45f872519560b6c64a8589190616744f58d25130e269c33c886d10ed04ce221800700ee02bc498804b1226043c07f8119009210b42e582a908d6268c6148cfb0bde32345b186ab155609a435382d516de1ab465b8d59026601dc1b183d282670a5c2e18287078e02340948d0b134e06cc2de8b1916f231dc5d18a231a5e1214128411991fe24c43ad88670fca118c04382970b86276406d824b01220d54315410f81fe24ec0a28007015e24c4489804b00ee1d6c02484430d9a1fa43ec89f9063a06b414b842d0c960aa448d810f13460f04299808d10220702085c6cd0eb6143c1ea40ff926a1a2437186bc818b04a41f283b2815f157403bc61b09fa24c40038913009202bc3668077015e1b3400384fd12620d74489804b0092110c38d854101de031447f835b085a204449a80ff126206b41a6846b1226268c099842309c2139c08c89310212042c0be83fd1291046619a82e280ef01dc08c80070d9a24ec4088935088624c41ad88ff00ee10b43a9835d1226012c024834d035a0aa40b0838306fe0e0407f85730c1a07a40a982e301ce093c2ed809104be112a0b0c6cd1262244c4d181590d721aec0a989550cae194425041538d9a24c403288870c1a03bc00088f8823310b41ae844306ee268c40886b907be0f8c1f28935031a07fc0a2811902c20fb40468a1e81ff1d4c498838306fe0e04469860d0efa2562062c6cd12620d7449d8377102224d407f81590c1a091c2eb40af89fa001c498891306ba012c2e1818f11fe1d4c221846b01560b8c07d8049018a10b409481b3126a023c0e6815307060dfc301857311a61534057818d095e06920a9c129126202ac09f89a302a6108c1fc84e703f506ce3a9861102760e0c25d418f9262012c003891306ba02ac17180f701f204fc3a98049088624ec1bb835701fe24d4344813b120615a446f83b3025203120bdca1d00c105861ef81190782071a0adc6e90f6d04fe21584e103da099a086c129013e0eba07fc93106ba012c0fe806501d6110c49d80ff048e153421685fe81ff24ec51a82a100b614ca06dc40702b5001e024844306fa13ac0c6800701b624c402580ff0cf619f42ba893503fa043406d893109d603fc33d893503fa012c003837d088613a41ae842d084a1534000867f0a6e1fa44b4410d8fd21e643e1860b0a8606cc29b842d04fe19fc13b825b055600043ec8729040e0afc1b18693011e221c51580e9079624ec2ea825f0cba1b5a07fc44306fa10b448d800712d61fa424d80db1262012c36684eb031a012440886bb126a1bb43a787d906c60d340d6829705520a9415582a7049603fc12f86d7036e109a07fc24f011a1eec44380e9097a169403580ff02ae242206dc55d12d5001e1be8443000e1dea062c93105c606b41f7405f824e1452003c007088610b41be84770845001e02f8049085a172c311816102c613ac1be80c500be01242758623000e2862062c0c50cf624c449a81fd00960d3c0bd801d01b50316498804b085a172c0b08163031a0df4062849b069e1b74408893502f607f450e80db80ea0a1c3244007885a172c15182a9054a0e8c0c6837d09360d3c06286dd12ca20a44c186bb126a1bb428f8a1d0796001c3a78807057e09240c7858501220ffc29040c58936063409f89350d11017e02f80c50fd60584086893100961d7c3f284eb031a110c36e86c907d21f5424d81ad052e142c06d8935014e140202fc0c50fd6058408689310096188c22184ef052e036c053805f0dda1aea277c10d12621f941f440c589d61a0427584ef0fca0df424d874f010e24c41ae80c48a071d3c40d4501943a16dc03040c59262012c0b0816309d22824062887c89df1a3c348892c89d70df43ae86d0889f1b541d8407580ea08f20d6c44f0699027e04f809902f1063e324860e80eb063c0538074818b24c405581fd01d6062c2e180c5019606b42e244cb8532113e080829687bb090c1ee41ad835a068a1eac56d08ad0ce6442866085031b3435c426f8496) (q (ReplayFast.packedGroup 6 0x117c499803f0256263c36685ed0eca11a426e84e3133e077c07182d10106020403d8457006a185446088c50d1224d40e881cd039603a43448935039607444fc83590e6625e42aa82530dfe10dc108822310bd03a60b58055081610dc12289790c3622641068989068e09542d582830baa059a071c9330d9a18540998931007e117c095898f0eca11a423c88c50d1224d40e781cd01c61fa40a589f902d624ea071c689126a1374499803f08be04ac4c785f113ca11e405a80e308be00fc0958933131e17c423c80b513ca138c26e81df026624c436685e70eca11dc274899f0696034c35f89350a3a07440e781cd006a1854462869101d20c6c0f486ff04fa0474205805481c707c40f9814d09c6077c099893108ee31e40f481ab126600fc22f812b131e1a2449a81cf006a073446284e309ba077c2748133126211e436685ed0bce1d9423b84691746267c001804101c6186c28686bb027206fc0a4843d0c96127427f888e8357147c082830b133625820cbc1a1010201ec01a86151266065c4fc87e918f2186c0e24197918a1a240e181470356111421e83e7032e24ea0d5c9330356092c30d88990f9207140488c79059e1e820e2cba30d7604e43e441ab852e011c3a5823c82cf0bbc45040e3839a125425a824b020a0d8c3d380e30a3d00fe01f8931026712cc499411f926a07f442740e991be0fdc46a8515039a0784074834b0832102c016823d0446000410f8867090503a64b0805504960d8c0fd405592c20a640208047049e090411e403f807e1d94499845f08d211e436680e9118a1a244c780550fd227e430d88b3029624ec4b8816a80ab24cc366816708be00fc3b284e9126603a44c786cd08ee11a423c84dd09c6267c35a88b3006a2e8c499861318f21b3435a88b302721f2434885e30d121bb463c8139037e051c340893503c207340e581c50d6a2314646811f0e6606ac21e89610556090c1e2856706b225e437f855500aa04ca0d5c7f10fc6231449d821d032e01ec0d5421d927619841f3888110fe087436f894a82cf186c35d414b89d21d943f487d908f211a449986cd13f2186c3ff86bb0dbe08c4459807702ce11e4274846912661b3430d88b304d61d943f489f9000208240a58155008e25c438341678b3214dc44d863f0c8a256c27d897102cd04e635a86910d1224d434088c50122023c646811f044e0e444b8843d047a0f2c4b08047049604e414c42279276065c3ce82310dbe1ef40aa41978e3e120c12b823d0446092209cc3630f39047e2f185f5185224d42798b1905ae0b545b18b6f16f22e145cd83f50e6a30f46248c5f0b06002c35884850dde130464c86fb0dda24cc3668cb70fb227e42da8aab1a5e09a4511821908aa30c437e8c81192a32c448a83a9023e2cac30388990bbe13d405789eb0d3232b445f88e1032e097c00c857d0c2e0f24685869f0271065e0b5893b1a1614643818d1503fe1a7c65186170f2a17dc19c416b887a059e2b3801b055504e63828d1503fd047e09c83cb069903a649986cd0c29026e11786d6807f24cc2348479059600fc04a809b03861b3435f40e3800613fa01fc03f12661b34165816b057a03a407188c50c2903a601f84e902d61d9423b87d90e660c1411740e392661b3423b845f08d211e41b1861b116600d40f4819700f61c8411e804702cd00fe49986cd05960af407484e912661b343b2846908f2047c00b803509d224cc366876508d211e430d850d0c2a248c18088c50796010411384e912661d941808017006a11dc22f846908f227e41a8808f01c608f41848413007d0d4636687c9032e06aa113c167053206fc205808f0611047e30d83011166093c0028117020a2584205811f11c60914399898900a6089a074c6bf1269014e38082d28057014c01580e88613262c11e43018c260a0434885e2859724cc2598930842713a43b2860882d7084c49982bd0596001c30d8689126a23143b2846908f213a426e84e30d9a1fa4286826b09fa148c35d87d9041224c41b188b30296011c0b381c3037e0784048826108b21e84327864d1276161c1674167828e02541e58260829724cc30d847908d213f449886cd116600d411e84e90eb61fa43ec846908f2267c00386cd0d7e185430d850d126a231c2f487c9029610f4325414b837e051c2bb865b029611140b581670ef5084e49982bd0596186c34488c50eca11a423c84e90906095c36687e909fa14dc35d87d9126219cc1b1807911661c04169800504260bce4b8856680f31a2449a847708d211e428e823d006a01e40e781c2859724cc36686148583040c14942bd9266088c0008477133e186c15e86150d76231424185370ce60e4412486450c7e196a15ec6cd12650ab628f89350d1218520f0c1cd039e078415e82c1049d0aae4b882a1849e0f2c1218960850f28941848117020a258213bc2ad12f1099e1e781c284c71d94480425b8c520842128c2ff04f60b444f6420780da156a03bc4ad114e01da0ffcd0b1a0234441658d27096107ee3ec87770f4d07a649b880b060105465b5868b170e05420f1c1470c0206fa0e3c6dd031a1ae20e0c931047a18340238064827b14cc050c24f0a3e04f2035c3690d4e2ccc4f08b6d09b2028403541b79a4a167435241b38eb623320d6c541115218f20c7c33f141105963ee84111385) (ReplayFast.packedGroup 6 0x1b3422e40dd8d9a168c484842c815f186c3668810812724dc1208081045e10b40a68213128e09441e5851f0dba04a40d2407784be185a01dc61b072e0e5430689310d9a1172015c1b100ee00ec06e891904921a2449e818d0c362e8c1998335065e0c9c0558a950d9a13f435d8aab0dda06cc015809302ca06e434785090bea30f46148689126a13cc595860705ce2d8c5b78b79170a2e6c1fa87351892317c1b486a71666278410c845518621bf431d800b0d5a121437786871a5e24f416887cf0fa2323464c86fb085a108c22280af0b160902057ccfb048215c42f78caf06da059c36081950b220ca427a80af13d6320c64a8cab072604cc2d78b1901e106c627e893082cf186c2fb85870e6206c42414165927a24d42b5843d009222ec1e6842908620a5c14f80e105760fb2049c93b0e5500ae193832f01ba186c124818d0d1206e43478509127a1b340d986bb0dda02c403b89350f9e1f343e88335116603a449d802b003200840e685210386024407081470f3a11440b28167088a06ea015c61b0d9a22cc074893b0d761bb427e8935079600ac1e580050392013407081bf03c606ec222895f012601520e4c29d01fa0a0c216402b849e010414e824b0f3a02442bf802a8377197c2c3866909260b4a015c3cb008200ac14c82610a4e103428941b3926a203c45980e911fe24ea03bc93d00ee02c4059860280ef13f4498403b927a00ec1cb83950c1a13f4498403b866a1cac06e8249118a231c46081b90d1e142449e8689126a24640c6861b05a21f3c19987d1066a0c9c49d820d00ee1f3c12488c5127623bc46088c7041a186c16883330f9a1f441938241007606ec0aa82d3041206cc24186b3035e226a03bc24109361814211841d0376111416981b30dda1acc374893104fa01dc1048861090606c432f40778cb610243d381470bee024416781c90006073c03b851e84fb126c49d815512b6092c2fb85810d821834001807f0626068411582ac80ef08ac2ad403b8492220401d823504fa06ca01dc87f0c3600ec35d86df00ed09f635986e9126202ac03e41b38c361b3435d40dd927a0cd406e8757085903761c18335065e186c124818d127a1b3422e86bb102224c437686570ca224d405880b303e60d34025824b01ba0404154854d0a3e06cc427865a8493186c1404241926e08bc27c41c186ba0702118cd211ab216b2114c93b07b625ec1eb422792f212941904221806212fc506421f99460c6415c421d92661b344848632842724dc11488e3022e0c120fdc937045e1d120f9c44312a507c61bb87c708cd07a604081a083c324cc366861b1131077e499861b0a9d076623f893483a31d940e2c13b13ae220a0d9c93d08360e2c11e41ab91be06ca0cbc93d085a0df43ab419191521e2a0b3c24b052d0536216897e8267356404f88e108d61efc3b440c1848e135a051c9f71961025607785ab0b4a0b443fd82fe80f30d8c1ae87650fa501a659589331632181c0c8403f8f460e7c3d040358e16028a018c933006213f4498403188be11e40b386810d1224d40998031001e005401a807902d500c60b3868f0d221d94274831b08f211a422f81670d021a24499861b126a00c4034899f08ee029c28e814d012a010400c88c7007e0aa401989370182102c2e581d104f9030602a896107d20304399888a82672e8c0b3868916f21a0449981330c0e2c6416b8b2b1666278449a821908aa30f416a8b710d160fd445b8c4910ba002c35683730dce1a1c3478691118e186c3b2846908f213a465b8a950d9a178c1b488b31852177c01f8c3109ea24dc63b86fd015e1fa42c18c8113d627e46978c9b0d36323437d8cb1128217bc34c8915117e1a7c1d488e11a02345c38b80e903fd05ae2b7863881d325c40b5403188f2059c34084770d1224d428e88c71266186c22f8469133e00c420c840b00d203a423c846908be24cc30d81670d021a2449a80690eca11dc2748463010e07642a882130b6e0252074c03f005a24dc11e814d012a010415480330b96074413e403188f2059c34084770d1224d428e868f0d2224cc30d845f08d213a44cf8069038a059c3448935008200c423182130b6d00c649984fd1746059c3448b790d0224cc099860716320b5c5958b3313c224d410c8455187a0b545b8868b07ea22dc624885d118e00fc63b858300161ab41b986e70d0e30a461886fd1902326c37d893708f2231430d876508d213a465b8aab04d2177c27a80af13d61a6c6588941122a22fc1d488e100621b7445986bb0dda32342f786990d3e340468b8717032e03dc2db82a906c61ecc0744197855634bc0ff403182ce231c01f893708f21a0423b8689126a14743b2845f08d213a44cf81df126a00b40188413032e06ac00b80190b6e149c1b180d083bf08f40a681ab0b6e0d8c1e941c5812a0a1c28381c483a3030439983fa838b28940cb89fb082600b411e41ab926a025400e8060832f289415185ca82cf24cc30d8280829b08844fd414b86d61a7c14781498bde31e204ac9350a3e093c28a8095038501ae0358454826724cc0998007126d04e64e781ff0e4e28b42c94133926600fc46386cd0c290476168808308ad03a62d884ce81c732b445f403f807e04ac3b2893308ee117c234847909d2267c4c785e70be217b436681331262065c099893108f2))))) (q (q (q (ReplayFast.packedGroup 6 0xadc28f416f84ee05ba27cc5610479116e25f818b08b513de1fd89d089eb112c30c44f196ee27421d9c3b7131a0eca277c6890d6d13b649a8b7909e62e0450a426984d2278429c896d13cd13ae2528b330a72109c58d89e689c724cc58c86070e1d1096355842485bb12cc26286ad0d160b72174c37d05d11376630858289b3318431d44d798c21a1a26acc5f0c750ff645b83fc89a722dc62544cf8e6a0ff2195cb99065511565cc845484c309845b744cd84c22dc2005c26100150b5616a8b6e898b0b545b844b385aa002a143c2870cf112c61438b6c86d30da433a441f86d21a9a134c2690ce909d613682748817186c36f86c50d850ce619c893c87730074205436f86de24d2156c3430771088620f893c82e705c415640b18eaa15e2044c0b1011102ce0b98220805f02cc01742bb87060aea1c2c751070912b63a487470c651096356842485bb0fd416e4425884a0b72252c2690d4d07ee49b83eb03f5125e5d18485094a002c24b86ad16de2d8c1df8932894b0b5416b86a7163609a427e8aaa879324d45bc84f30791127e11585ca892f2de449a800b09e61ac2199c3331265090e49d83770485124e257849b11a5123e028824e889f18942e743958fde0e52044c2c70111037e06f893282af24c41ae815684eb0f2c13a844e85d310b436b82e8891b186c49943658bfa0d92243c25d134d11fe0c58a1c82af24c40258156827333ec67f82790b3a121c09c82da88fb1a6c4a0403d9262093c1f7803d01d511e60c5881288ef001c49b446d889e093a234c75109d908860c084750441119e2b1812b08660ec215ecc790d360af222fc5410e010ce621f833880b7020c24b405180a2016c075445b893e00c41c4848c88a726d461e8694888f0d0c504433b86c2111c19d41fb926e0d2c0fd407b926e01ec27c4333866618da228c0830aa50a3e499817302d222a429d828e889b08bc2168377089e114c1e5899088971abc0e98934887730f42fa86ee886f08ac12741b79a2a06da157c2af04ed07ce22d8480820307cc1ae804b020212d2215c6cd1265109e595860707ed10960a883f480a7014c2b143d1897e0f4220ec0db0442120a20dc43508762522205c017003e25320adc48302b501a6034867881df1fa40774409870609bc23688d287ff1b1c369894a80ef01dc0dc43e3926614dc44d42439276090c1f1822887fb1b9c61e8c4887f70da42ef43f990da17ec4f1859087ef2ccc4f043e7902e03fa1f2c4ab14390bd609582f487b7186c49943d78b72147a1eac9370e9e137a1e4cb8517350f1603489ca87730d2c49b87330eb61f621d7c6d30ff90e8e3ad88ea873f09bc3ce4391987a22dc62486e710ba13042c18c990df623cc3818caf122a025c68a8d250b3a121c1b389cf0b2634846888cff117e32ac1c88c948733091c2eb435586aa24ca182c93d087a1352173c23f0a120c120d6c5ed035904561e58449022a0b9a1cbc68f01fd0e466188390872b1f5c4e987d487231bf4640436f839a11321b5c4af093627621adc12907750d5e14187fb04fe26242e585a486ab15043194353923e24f21a8cc8d0bde32546578cab013f245445f83a9013d0d3611683b8868f03fc49d433986ee17fa199c9bf0c610cbe3718558864f007c01083cb048610f44b042158336064c0cc84af095608542984321927a10b450d40e9916603a2189c4af0956126c49b875b13b10ab60b4850905590c2e33485470cbd0c262a4866907e1000e30b800303710c162f2803485df101c07f417d957e05f455e42e790d2093a068c33d01a106fe4c081be8577063415d42cb917e0af64d88cac857711f446542b989d2063a156c6210f1d0aae30f8932852b20dc40f8831051d0a462e88160851f24cc30f863281df03bc3808962831f0b140c7406986d201a20f4c4ab03d10a1e43b893284fb145c4c680c484df1314485893a84c30b5458c82d68493266414a417d8b9205f2120c9370fee0dba0e0c1c11261054e15f815280d7134c035422182ee288201ac8190069087e4e38936843322c4316421383361cea105c7511375078e38a893681cf1bb4073408b915a022a0acc38102b1076e1b1826e83931b6c2474189831214720ddc755115506e610f8ca0836705cc0c088ff09ed06c649a855f03b1059e3b9825502cb1c740aa40dd92e2012449a873d0b7d02be216805681270e4c6558cad0bde31e434c402b8056092201dc817125d00ae0b2803b0d1e1a442848681031a186c0578935127a00ac3e687d1066a0cbc19386cd0d761bb427e893101ba02ac2d485a30a8606bc24180010412082c30688d3095e024c46f842d0e561e34093842302aa0aa41db829102cd024e49a893d095e02ac19983270125059e443895482cb24f41c0837f0c1a13f449840dd836624c201dc61b0d9a00ec01587cd127e02ac22e8930807702bc49a893d00561f3c3e687d10076059419983350316204c1ff80dd105615142d4828110f623120b2c395072e183405689310b8216a206ec937066a283411083ff1276059449b849f06660c9c055808312620c0c2bd80dc82cb16a40ed887881bb1f04266403b927a0df401d83350bb900ee06e80af126a24f401587cd0fa20cd4124803b118a231c4608525044224ec106825502ce1114211842c81bb24f401587cd064e08cc06e80ab1262) (q (ReplayFast.packedGroup 6 0x279c04f84c501d2002c3568ba307ea0dcc61484cf1862134c2ac8025006a1e3413d85e111d231dc26e89310c520a0405985ef191a1bd464c8caf06da13a40c5849b003200740e68129134e0edc04c81c30fbe23f46408561192a32ac1c9809705f105761ae806580ca123a059c7e90dd21bb43a7818b093623ac1b182a900ca093c50188c105f6152201acd2f0e6624cc0b18b1905ae109c59581250dd22aac4f3809f0dda00341be809b0e9e126c008842d185200d467d84c501d2002c3568ba307ea0dcc0148027004a095c314828102ba24c4376849b063e2314073806509060ba420882330f9e02ca0aeccb711d605741b184190ad601946468d0b05d217bc119822f043e31dc158839082bb23ac1b1829900ca09d2092c9330c522052084c9330c521b8c40a409b92661b34314845d001a24dc008802506fa126c04d842d048a24cc01480270c5220543768031051a0c8201ec93516f213cc2c64011926600443648742802318a4006815d006a00a40138933023a12643668281102a227c008818d03160fcc35b4011921e1bb449a85491262004404689730582019a008c931126606d449886cd09320df4008800f04ae06dc27482c5031e28341e8835d11fe120c4638a05052612f401e871f024a0424124834d02a906de1ca8739090506d6075846282bb24dc499862904ae00d436686150c261494241870904c504f62e887870bb20582097c9e70dd22aaa074c68b02a20efc5b140cb8bea26ca05cc4f30ecd027e30389d50c0e2e8c04f83bf0f022de45c080a389e60c1a04fcb630a1d01e606588be806b0034018872b127500364998629050218a44998815001e00340b186290aee1174498801100f224ec0138029031a095c2418681014600d4193843d12661afc49a8ba316562c6455589e70c0e0b5c21389d516c6143c2798b7913a2261c42b84c50d160fd461984d30172136416e83fd0ab227ac6418c9b0df6207c3b8868f0d223564074812f0c5215dc12b84830146009401a870d126e043c31481630aee117449986bf126a095c2418ba30d022cac58c8aab13ce181c16b842713aa2d8c28784f316f227444c380a310ae00d44f58c830e1a0af46ac84c50d160fd461984d30172136464d82dd07fa156437d8079191a32546588cb71a5e027a097c6710496076c27c835d0fa503a66468c95196224ec1048d2f01d21bb41ae87cf01ba039c1cf40e9996e027c1a882bc80f318a42bb893304ae120c0518027031a207c3b88011001e003403c8209027a1afc49a845d126210f419388ff02ba0d8c09780e882bb2514048815d0d7e24d41e683cf037e1bb440a415d893a0aa428f83ed0dda205209ec03b11fe055441f40798146095c24187710c5215dc49986d901661c7c01d88ff11ae236c42188490a9e18d40da807904a904be1e684f880f314b40ea40358ee21174008800f001a1ce40fa8035049624c421e807909f100d601a893a817330f462240a3974624cc0b18b1905ae109c26285770d7e1a2c1fa82dd0d022cac314845d1556279c30389d516c6143c1fe893509e62de44e889871866134c2ac82570052009c0128011001e00340ae8c290b42114c26c84830d7e24d434084f317462de422e8aab13ce181c5b189d1130e028c3b88931036e09fc24186bf126a1a042798ba316f2117455589e70c0e2d8c4e88987014610b4347818d126203ac05c845d102a209467d8771126235640738c8d11fe11d438f85ef193227ac3cf84110dea32bc64187790efe0db40598c770f9e34bc65b8572817324ec1bb843d102a1bb4074845909f2019425c83c10986014409783cb0a3a04a428b826d027a129c05c86fe836f1fa44fc40a399f6356449b8c79021e320465b8c9b01461bec1b689eb0ae905762bb86290d761bb45d1893302c62c6416b8427098a1afc34583f505ba1a04595845d1556279c30389d516c6143c1fe893509e62de44e889871866134c2ac825709061a440c689310052009c2318c8d01d601940db811d0956152401e8243104a1c7c2658417081a0d340ae41b78e7233ec61987711ab224dc63b87090bde107461e88570a7e24ec6868c45190213642458c9b192a1c0c6578cab072634bc04b81b6848724ec21e8242807b24c401e824f020e0a4a2bbc6cd126515d6697857399f6032c34d88bf196233fc4f842f99a5e1cac17c434787060ddc1a3453f986630f442b8c451902136464d86fb06da17bc6574271861209c2297c4ab01060f9409481cd0a5d0cce49982d304aa14fc199456d9866168223ec6e309dd032e23e82bc8193032c064828483ef1124025835d03ed15a649a88f503b115862378d588ab3151c26b455386d2109c58d45138686144a2a8c60713ce27422a4c1cd0dc913ae59584ea89bb13742a3cc3d18891516498835d0b6d150e216814d048a1ccc4f6427f885a09fa24fc2a3093d14e6068814c84ff0a8c115827e8a631ba430d89aa85f3342c17c452f838e0672258c9d5109a12c2146c28d13e9149e49988a906a91496348814e87af073c29983d68a431bb435d451d86ee268a1b4c36913c214e44b683fa896f12dc25e88708a2700cc3c6450f93720c1c22a850d89e613c223ac475125d142e58c82688a0b1f843ee450196320a1a27fc38b048e211a27dc50907290ade313865884ef1b342c7416f82de) (ReplayFast.packedGroup 6 0x1b341028301130e24c45558c29186627ac2d08857187a17d44c7842d09a6156464184d9025632541a6852306a223cc48a89950e2234bc1908139088a03540784205918e053a0ebc1d709fa24ca0ebcd0b12762a5420f8b6305aa12640a88ba307ea109449e816119f62dac499861b0d9a1aec371893516f213cc5c0830707fa081465b86150a4a184c0c684fb1852083c2fa822f085a30c42698559098a261c2d089dd04f627ac6418d2f07a20ac40eb8164841f2a5420f8b6305aa12640a88ba307ea10945b5893d02c224cc30d86cd0d761b8c5bc8b81126a13cc18383fd1276081426289871866134c2ac8cb71a1633ec61485f5045e10b441e85a102562774291827b1a5e27ac64183d109a210040ebc2a90a86075c1ab4205927a0584499861b0d9a1aec37189350dda24c449d835d0112084c1c1837f0702180c3068257008e0b8c073800d0a1e136c21088ff0e3e25144c482050f3e1f2c10785a50e021e6a109c93d02c224cc0ffc61b0d9a1aec371893512620224376893b095608bc216833d107a268c21189090256049c22286730c7e07fc256845f05a6225438e84a083ff0cf4117828306220a2417481c082cb121c15841618e5624cc27e8160820724c4081893881ab2afc55e886d0bf6175406a89a3076608ac51340d590da24ec25180d502ca16420b0c16112661b340ff88c70c2907fe49986cd0c3624ec0b086bb127a0df424d88ff126e1d4c3f486150a4a184c460820d04260b4c0ff85410a12082c28787b501be158c1a28653025610cc1cd84a3076d07fe6978cfb18ee2a5420f8b6305aa12640a88ba307ea10945b589330d9a186c49d81610d761b8c5bc8b81126a13cc18383fd098224dc2f78753187a032c37b87df190225bc1b685f518521fa430a88c104262aac68586071656323464a8a0b132a1c4458c84c5130e27ac34c83bf19fe07fc688827906f2166c43682c885c317d434b426d9862124209ec13d0f2210020b0cc77152a107c5b182d509322e8c212815107ea24dc49987530876130461e8923126a13cc5b58b7917020c1c50380cb0d9a18543f4893d085a17d4555893b0bde342c67d8161070622f42118d2f0426111458c84c5130e215c29f8c8112de0d9c63b8a95083e0b5424c815107ea2dac5c08307019625bc6978607126e2cac136851105c2216c34d8d1f094d0d9e3c383671416323464a416198ee2a5420f8b6305aa12645d1842502a20fd449b89330c3614943a986130876130461e8923126a13cc5b58b7917020c1c50380cb0d9a1aec36f86eb0fd217d4555893b11fe17bc685860719f62cac469834111ba34bc58c84c5130e215c29f8c8112de058467d8a9504da14f417085a50d3604f425341618a8a05844f584b08a8b150428488730ffe06da288c6cd0c3614f41858511080d143638f8482892330f4622850c836f12440db894a87ff1ffc402840507fe1b7c35d434191b20d02295c57104ed144e1e289ea898b2cac262450f89060a0221bc6f7119223cc21b450d8bea2772282c97b0ad113fe295825486572854286832a89ef17bc464813289bb186c40a44c592662c6430384f682c3134409e81610ae21fcc2d343d7885a24d41bb83d707d912ce1f1823e886f33fc2594029885a21b42fd843700510e6e167824085633474158839b03d3073c0f444bd8c36227a118cd250461106e680839286b717ec1368076862f14cc1ad430f9942328c187831708350646499861700ee06442a744b387260f561ca83d489631a6c253ca0b06cd12762c882868653122c478407b926e0b1c03d4205927624cc2fb86650cde0814339414b8a1e0c1c19485fb03c904e667d80e319fe0e4c09c869f0c2e01dc10485fb02950f46646834d192a0d441e84499883e154a118c0970461123e154899087830bec1e044758d3a2322225cca3100110be1a6836c884f1a641df441d926202ac2a24419991a0d1a1f9c6f712de0db41f943d585f60f521e0c3c105b5105e1588736881b1c4404b848b1a150e4667f8390868f0d3464a88f3068e0fce381891505f626541eac2db1a4a0f021e8c8f3122a0d9e381899505f634941b383c18b3a0be21c7c387195a0e3a1dfccab0b5d0e7e3548d22872b2384382439391c2345a04bc0970e090e4604b8d1686a3326c658434d99321be21a3cc9919610ce625986ac8017002c356431f8d561ab217dcd590e490be66ac858884ff09fc49e41d583aa24da157c37d068d05be157816e85d30b0c3a542dd89fe24ea160c7ff0a090af626086f6852332340a54211885e084209ec2910ba604f2146c22f0b8d0a2e310828a84ff10b419c427b8a8e1362136cabf0bb62af2124c5f50d2d08265c7844b171907d6646814a83ab1f941ea41bf88a632020dbc8a30ac506d61548512831f27542764157926218340ab823c82bb31e44d9412593ba1362065ca070195033e61880ce821327544dc40cf89a61372059c4070c21027e2fa89c08137273c697859280b324d400b8874809f013c02c80ea813324d40fe8a28806b033c06985f8805314cc28e4027965613ac19484b0804b1d4c46a40119266004409286e912621bb40848935013600342168029004e009431480350f1a09ec2f082810166057467d809b021224d400680270052058c1be8011085a04944998b1905ae109c59586e91556))) (q (ReplayFast.packedGroup 6 0xa944de81c080d700a4216802306ee10f412d89310fd20fa4035809516f231dc5b18a9509322dac5c0893301b217d454a841f16c60b5424c815117460fd46148029187a24344d983390dc2133c4f480d5004624c41938cb70bde122c0188aab19f62dac595860702961f7c6978c8112de095a04ac935064e0ddc21684ab0a2e24cc2b386cd0502005c0468521031a0f5a035c8210ef500a606c842d00460ddc21e825b152a107c5b182d50932054419c8c290dc22e8c1fa84cf01aa00c45558931165624dc63c84ab045e040c41e84c10a2e14744998b19126a2de4093802907be0f8430384f300d60bb461880cf0dfa320c34d8351012a139c2708217128e0224482859503f2070204ac4f312661b34498842d06ee12ac28b8029163208bc28e843d09162e8c55585f5185233ec54a8cb7050224540c68c3d070e038c67f8393012a12ac1e183c71166258413a8310812b34346888c8d085e08c2028c42d04560a8c1414023804603543a9893b0062041c1c1892f11ba0dfc05989310702183420a8d2f152a107c5b182d50932054419c80d918521b845d183f5099e090449a84f316d62de45c083071862134c2ac85ef0bea025463b89b30dee0d7467d87df00a232044b7836d12662e8c54a849916d62e0418387df1902342c49d861b0d9a2054375813d0e060bec16d82f90b3a34944ca8a0b191a3252083c93301b210b40118753012a02cc06a83250fd2041c6978c771276090449a84f316f22e8c0188aab0bea33ec5b18a950c0e107c16a849902a20ce461486e107ea133c5b58b81060e30c426985590bde26cc37b87df190225bc1b68c3d1a1624ec5958b19098a261c4f5869b141626540998711077e0bec1c382db10da075a083c25d042a087c119855a812b035401180b31276090449a84ab01b208bc0878989085a0cf44ef89330c361b3430a818d12620d7419a833111a2025429082d103fd02ce01185ef1a1624ec54a841f16c60b5424c81510672036461486e117460fd426780d5006217d467d8b6b196e34bc61e890d13d202cc06c8ba300460354018893b1a5e32dc3a988ff1262040c49a8b7909e6041c1c182bb055e0d0449783970d2223743c28933126a08bc25583a304d61fa449d88ff085a186c366827707fe14842d18543047e22bc4c982a905461cc417b8147022502ce63b89b30dee23cc05984f3023a1a240dd872d05dd04765bc8b81060e1f7c6408513040502ce49a847b0d121cb405941138a9215a2083ccfb01b217d454a841f16c60b5424c8151067230a437083f5099e30f448689e90bde2dac5c0830718621f7c13d86f711e6342c49d8aab12622cac41e89331632131409586070c361b344c3852313d6320c4b783f3122a100409985fb08e9008e06c8107126224dc06a8103126a022449986cd0c360cf41ae810f045e12ac49d88ff085a0cd41988765102a081c128841506fe0e0430187cb09f2008c12580e70f39041e06c8ba301aa040c49a84f316c62a545bc8031196e34bc20f82d5093205441fa8c7918522dac5c08307019e0ce437084cf0982342c49d8cfb0fbe320420c8d1d045a0f144f54103924624ca06cc0d902720ddc49e40d9927a0474102893301aa083c30d811301b2090c27e86cd0a821fdc38d86150b4a1484168818d020e12bc49986cd0c361aec36f86eb09fa24c4290861306ba149404587530fee0cd4284854502061ebc12f84df07361c2429a850e820f24c41ae8549066a040a06cc20512660354107861b0426044c08e824309fa04e410b84ab12620d7427084e70d9a186c2a087f70e3618542d2852105a206342a481030646183409388b90286036405a84130ad205bc0f883b1020e0bc41ba411d8226082c08980d51266081408e820e841724cc366861b0a4a18540c688ff0ea604e4102871b05a2082c12f8549095e124c1cd886f10ca0c2c203420b8fee24cc2a086cd0b4a081406a820f0c3613f42928615027210f436689310c361484347835d066a1424081820b009a132a089c0d5040a24cc089820e84af24546468c95086d082e34883490f6a101c10541dd809a0772120c0310d12084c0dd862701b5044e27e861b022508b663c8cfb0832347c44b840300061bdc479820284271a2437186b6840733ec4b7869b122a23244ca8cff0e2209e41e041399266095c04586cd0c36149449d854111fe1d4c09c821302e21aec37586df0a8a0dec1a288d90f5e190c12086731122080c13242139266035412b861b0a4a24ec49e8031080e036c2418739041504e612b820501aa24ec109811d89561d4c49984fd12620d7430d85250d9a150449e8031066a115c40a82810526047430985210f0a1e0c0c685490a12040c4978263051608b41c186430271095e06a89330c36081410984fd022724dc255893106ba1b34192833506620a04149811d06060bfc290818d022607fa109c933041f186c309852509f5081649a86e308c224ca0ffc54902050146498804100a20a620ebc41705f105d60ba868d090105864918b788273119c06f4103820627fc12740d58e56342c49d8a95083e2d8c16a849902a22e8c1fa8425127a05842558cfb16d62cac0eb837d091a035409c84fd126504e60b081d7127a0df40ff893281ab32dc23e893516f213cc5c08c8d060e23fc3b283fd12662c64262860709fa) (q (ReplayFast.packedGroup 6 0x43669782fa820f34bc350410393d20d3207fc4d7069903c6260834c81df27a437a40dd89ae1bda06dc9d506bd03662298c8281a3277464140b38dba1ae203bc1b712650146028827280e301440de406f887a0342013c02712761caa013c027006224f2021c4ff126d00be49b893303c21b3430d80d90735009e013893109fa24ca014c8d711ee234a013c9330d9a18540138c7902ca2a5420f8b6305aa008c01781d1079200a42718b6b09da0dcc21d84c116f22e042fa8c3d1a5e1d9465b868f0d22178c614890d136601bc2fa8c3d02ca008c01781d1152a107c5b182d50792138c5b584ed185224344d9802906e610ec2608b1912662de465b8d0d174613f40368aab0fbe0a1c1ad804280df036c63c8d2f126a13cc686859f0fbe3204071810d01fe27ac5d18986804f00bc49e8d2f02ca008c0e8893512760f4c193843d0c96009c49986cd0c2a00bc0b28023126609ac366881f0d22120c0d78294804f1d942fa855d155630f41e987e90bde008c46f81d1126a13cc54a841f16c60b541e48b79196e00a446688d310a204f40c680b31852047c646886d0dc2009c0348ba30dde2e04276859f04da261c48684d513d627a437b81491906040a017c02f126213f4499402f805e0594011893711be1d4c09d89330c36198c366893d12760c9c1ae806f0d72207c499861b0d9a120c1f185370cca03ba037c9330c361b3449a893711be2334428818d11660bca017c02f1279010e06d8c8101c604344648c8d192900fe646838e805f059401181e100e2210403b816f152a107c5b182d5079200bc24c8b6b09da2de45c0893509e613142cf8b2b16320fec4998607008624c45d1803d1866134c014837307fa156430d8525127622ec55586cd087a17d468687650c2a2054309818d0dda34bc08e84e1066a01bc64686f5187a0c9c06e88570b7e147c13784b904f6097c1f688010122014c61489eb1906325450583a9020e0efc34c80f118f217cc16782a7007d047649d872a80a71d94499861b0d9a22a42a087ef0a12014c24481330f7101c60218931009224ea021c4fd126500be0b2802302de24cc49a893b028a10f408986cd0c3601c401784fd12620d7402581f7011215340bc866d1136262439181530abe24a408e402f926a186c03886cd028a10f4089804309fa24c41ae80890a9a00bc0bc855f02ae24a43368141042226da0b7c16500461d940e241658d021b2c30a406f926224d4046806700de0fb20b1c4050fc61f720a5c76b103e234a0a4c797191a112a089c2230225045608a88ca821b0434194413d8eb6021c0d5413991b622941d7413791fe205c46f875311a504ce38c82d8823b04dc2b4411593ae233a089c2c31239043648a83a9020f27bc1ea4103922a32541d484f6820323240a480fe81db1bb407640ff8d360b2a071c9f706a1036e646834c81b319940d640d1888a26a2062c4390b7502961bb883c80f71a443b688ca80cb120c06d40239266008c03280071279019603280230892031402182a901aa24dc11780d1067a01ec05240d180ca24dc4998023018a034431182a90032005c49e875d0a4a045434783630eca13ec29c40d18046034403240d5848e0a6a068c93d06ee1b42062c0c509fa24ca052c93d057e09fa040c08103ce0c5405240c5926e01940118933045e24c425589130d9a112449e8377085a0c9c06286d10b2a246c3ae8811031a24d428287ba815f14cc1ee824e80cb24cc27e806480db2d8c555826916d62e044988a9500da0c1c22a800503ca17ec143406d84d22dac54a8b81060e1154104849c80cb019449e406b8f661e72032c02301aa24d40ac842d126207f40258933000e24dc11784ab00ca058c035835d067a153408083eb096a0dfc03682a908d901ae61e8023152a107c5b1802901aa24d45bc82d5079224cc0038c7915562c641348b6b09da2e04279806517460c1c065862306e610ec260806b1a5e342c49d8cfb196e02bc0718932815f1f7c64084191a3a347c44a8897023216441b8803d13d608b2035c031032d019601180d5126a24cc0038937095608bc0ac8443085a24c40fe804b0da20dfc086806b06ba04043068065096901ae01189310096035449a81fd085a110c54a841f16c600a45bc82d5079224cc0038937045e12ac086822100621b4463c8aab163209a45b584ed06e610ec2608b810d9a34bc2fa84f31a1624ec61e8cfb196e01ac49881fd0096118c14989db096901ae614890d136603641b18c8d11fe1d9415d80d100a202bc35181650a0201ac1a340d998522aac1348b6b1702110c49881fd009630f454a84b509960f2c0be83190a022e8c2cf89870fbe320406c40e38a4a184c27d40d999f61bdc4798d0b0492080a06ac68901aa24ec01180ff07061d7436840d581aa00c449e40d5832e008a059c3e905e502563a9892e80d7167c4194023804613f44994023804624f2014c2d50671008e06c842d00460ddc21e825b01aa01ac27384e1042624d404a8c7701b210b4011837701aa10f412d8213126a33ec54a841f16c60b5424c8151067230a43708ba307ea133c2798b6b16f22e041838c3109a6156401485ef0bea26cc37b8069130e16844ee8c8112de0db40188d2f191a32545058133077e27ac34c409586ee10b449884ab045e20f410b833d01120534188851d024e) (ReplayFast.packedGroup 6 0x24ec008804311be05b4499861b0d1e00fc3b2808d015e013c366890e809f00e449980250c361d9402740af92660b9c0f18345115214ec26482ce811b016449d8011102e23fc02188df007224cc003820d0c361d94501818b004a020c15c8931100e243c37481ef073a0c244d6812b1056047a021c039004a24dc15c893109fa24ca01fc039126600940088059127605a40bb86910b321af449b82b90dd224c201ccba314062d8c01c8a95083e0b5402c893b002201d424c815107ea1094595876511fe17d42798cb7102e342c4998b1903c2186c3038365097a13f4140852501260fec01f8301007a2de455588c1041a0ff40b38199185227ac2b68c3d0b22185c068812501fe038c34e891511920ea44f781f5008501d649d88ff102e24cc30d86cd09ba0a0432b86470ca2196c1f1850c80d7012c048808d07960c7403540399406126c23f848d03161d9401c804f060224ca027c9311406126c23f818b002210b41a7849f009e005c31c817b0ade24cc0f583ad015e12dc2e5404f885a127c49880710796093c399834b055a172c031893706c608cc1d6804f11be021405f819e80731d94238880703de1f64156859700e1004601c801112621ba435d86cd126500e60188629036d0046246810b00221d9418089328023126c0118a0308fe062c216849f08e60fbc01c8363100e004407683cb049e172c2db8225017602fc17580a6802311cc0118011085a0d3c24d8a0308fe062c03880510c72190402f893303d602bc23784b702c201d201cc37d006211cc01180110936280c23f818b055a01c4028805f126602bc2378321007201d2076c08d0c72190436e80bf01da1aea0b0c2250b95042e011849b03160df40188a0308fe24cc085846f0c360824057841d049e00441a9822b059a01fc15a410b83ca008a049cba301262aac3748a3082132c641348b631656279c08489330b3e05840ca405980b224cc23986cd08b9016602c8930815f1b344594059815e064449b845b03160164499861b041e042c3b784bf0d9a0c0445983cb0696053202cc20f071200c40c5843d097e009c4998473102a1bb42be84fd1262064c193805907960bcc0e0856b12c20d6421883cf040d083e4998473113d064625f80af0316064449941cf8d121b8c35b41918c3613f43668923074624c44598363064e0bca057c025087a12fc1c48031041e02ac1ae83db1266280c0c5849b08f22874104841d015e0b3402380ea815f050c02f81cf015d03ae0c880ea840f25e4103420f9266186c104893083931eb43d781c8841723fc45886f284131b3422e42078fb613bc0e142058f521c7c2cc420392661b341aa4201880e24ba02fc18700bd010e388804283ff24dc63b85ef084d07e6347844e83ef06343448970836b107449681b483930e8429841ab8ec6104200ec017003a007c030402589d200920cdc5f9033a12bc0c688ce801322c400441978eca00ea0c8c4cb07dd059e61e8a0682931eac401840e827717d44e4411f8ee60b4c12a85f709e901be12a806f0641042e49a84bf12e1028e481810a81371a24481875b0229024e1348b2b0c0e028a03ecb63094a0b542758151165624cc58c860713ce0522029c61b1265008e50180228087047c09d81ab013500ae04181ed0952068a012c72b004a280c0f08022804b009416284731406008c013893306ca1b3440b88ff008614940fb40259406008c015893711be009c40b88ff008600943478691007f009c50180230ee6055438f87a512661b340b3402b8056248c499402b940624d42798b79004e065c0b7833d0046205c47f8d0b17462d8c54a8933098a1b3427e861b0a4a184c40a8281130e24c45558053118223f4106802b191a30f44f5803f0fd207241c2807d090614ac0b3403f940617d449a84f316c62a5424c8b790f8a0c1c20f82d502a20fd42628987023a30a42b6812502a610941fe80ff1266181c58c8b2b004e008c28c893d18f2059464a80930d320ea4381803f13de04cc04d8d21023e10b411789df03220fe41bc403f940624d42798b790bea2cac5b18a95077e0d6c01f402f909600ba021c9370e9e1fa450180230332066c02141f78ee6059e499802702ce0554332871f0965059e0b3802682c704cc0b1813a83e31b8c24684ee83cf27340df40f58b6e347c20089a710b203d20eecc3d019506fe2fa8124835f17d40774195965606fa0c9c201067503d60ca8193126203d44b980eb0dda0772083c10d035d026e083809b05b506be0d782da8023004401641e589d2111a0ebc9cd0bea27220e2c61b0dd209c20dbc1b71279070649e8429086a108a01cc42d044a00e414485ca807300e41128648837f24cc58c855081ef1d3c389406381ee00cc1548062837b0c9c2b340a393ce028a0ddc5ef12dd06de1be8352835b27bc388810d035a0b6a0d7c13305f1002647d8008835b0be40bcc133027605e441141ab9a4205e41cf417d932a04ca0bcc32919f5002e130800a82eb133400541718a161332051c109014613c422a4093991a024a0a9c80101c617bc0a9409381a2038c64a809282df201410c41658ada06fa06ec5ef01b9058e2458d0b1045055e2c389af05c9054e63c89c881ff323407f414982120caa0a0c2350476058a09ec17102e904ee693851a8267349428d411f9a02344208ecc3309a5)))) (q (q (ReplayFast.packedGroup 6 0x46467d80af007a075c071836d005a003c49b875b036e157c50e836b0d1212bc06881cd04be07bc0138135038609bc2498407191a17bc64a8a0b02c607fc4f58a0103a900b60d387e90109009e007823d014e023c00786dd0d761bb40668066804706cc49b822e8043003c006802c803f007c49e8046803f24f400780230ede012c02284431266001c49b8889085a056447f801f07d600840c682bb1236053a010c00f085a123c28f844303fa012c501817d07ca00ac0f5802107de093c040830d004e182401f4027801e04b412980bd004d011e1178477126500fe23185c2804f0d84079402191fe01aa00fc021003e041424a4023927a008c003893280471d14007c023038200fc49b893d00f201a408980ef12620d7421e83270092009c011881711fe24d4044851f00fe03bc498893d00f20c9c0348049140624d428f88bb007e24dc19e804706ba044c21e8023004e003c0a181871266070c04c86cd0c360f0c25c8297053e01ec152833709c214840cb89850ad212bc048407f89f206640c68098808f00fc49b8079127a01a407789311406009c011881711fe1dbc16382c3037612bc0248327087a0d7408a80a3031a24d445d851f01320a5c14f84f9008e0a941c68143038601ec19883c309720c142b5807f0aaa06941da80b7014102660778931004e0f3413340918246057c05b81a480f703bc49880e501c206c203cc0270046065c03c869100d200fc49b822f127a10b419e80270046205c47f883f109621140aa871f0f4a087203cc027038a008a03ac6cd0c361aea036c52d0c6901a6011806d00ea00fc61e85f514062d8c085831f00f630a401181c107921b843778c7902f224d42798a15013e02e45bc806d1a1632dc54a8ba3060e20bc4e480e3122a0ea40d680790d2e01a44c3406d80da30a403dc765004e008c40b88ff00f60664347831a80db2e8c5018b63021602640a88cb7063e12140f8806d187a20bc2fa86ef07ea24340f28091141d02660778aab163209a2048c12501b901b661e809114062d8c013802302162a5458c836902a20fd40d98c7900da20bc06781528123024401f8c788123008c04884f3038224d2048c023012207045bc4091820e2cac077893100961d940138023102e23fc0ca818d126624f421f81c10d9a186c489809912e20dbc1e68091052e0d8c35d81ab0c8e0f8c2414107996e245458c810683e32c6403641e58bea04940a9406d81de05e418389a500d9026649a814501de24c4025893d064e10fc3b2802711fe15a4035801701320f3424a41078eca32dc0778931004e008c40b88ff020e24f40f2839501fe04cc20d85f50366065403d868f0636124c49b8327045e07c449e8377085a03bc498886d0bf60c5c35141f1823203bc5558a0316c62a5414841e5996e046454a83fb02f20c1c5018b6313a2261c0eb82e100f1078e1988cb681df13f4499404f823a03bc479870301fe04cc4ca8915100230f40f340118022013a068c01101a1059e0088166807f004401f408d802202320cbc011032d026e008809a83c30044100419b8022066a0d6c011035900a60088028829700440a54115802204520edc01103e501ee008807a812b004404a413d802204f2032c01100c907460088340801b0044006403b802200ea0e2c01107cd04de0088136838300440e840a38022028a097c011025d06ee00888d2836f004412641b3802211aa0cfc01113b106660088564832b004446541798022008c5018b63152a138c3e281d116f1036634b80d880e701cc17e40ed81da24da0a9cc8d0201037606e80b880e701cc1dd409f987a027a017c9331152186c0178202820317d40a940d981b204020b4c9ef0e2205e407f4111987a032a04fcc29013d03f60b48177065d0106159804106b21162062c6ed12e6093a02cc0fd02220a72027c0650dd2186c35d86c50d9e082c3a988ff0756152c02783f1115e199406281c509ca016443183411295050604b814082c733ec1c8840d02c603fa0c9c40f03b61e7a0c8c5ef13f9062e06782bc82073234081417d810608bc24789a082db17bc15e40ed98ee03b20aec9150aae0582080cc950201040e07781030bde05720b0ccfb127634342458160817331e464680f0815f24cc58c861b015d014649a8b79017100962318024806b008c096834b00a200d20b3c8d911ee233a0a0cd0b02810586381814182fa03fa086c2370472050207fc0ff00220432075c0eb1261055e22680228037006400d4149897e2442036ca0300d904de4138396825f20940d941219406048c09083bd095e102208fc425087500fe01f802681ff03fc16d410b94062d8c54a841f05a9041e0138519004503fe17c801081db272401c40d18d221d844ec40bf89d62aac215845c817707bc02140af825e28c2046c69b128606ec50581ad0722342c206848b020d01be0fc892d13d501662bd8148809f1d4c30d86e90906152c1f8866b132e1b1436782b702ae0c24008882d11fe1bcc167880309ca252c43583408087285c3668520807f04dc0114011802224f201ccc8d0bde2712018c8e714210096150801b802e006c2b34011802207c449a4011807200941a180390eca016449d88ff1266009400888170062010c46f80070c36083401f8465141224c440386e9061201bc294857b0f62152c102403f80b2) (q (ReplayFast.packedGroup 6 0x6a45d18987023a0774081801712760ddc001830f0bda077c33283d91076051c30c40179002034c03a801700461b7c3758c95106e282c01483a902d2232465b810f0a12150409c810d00ed008e007893d01a6149c096401f9266186c1404019801e24cc3b28015123224dc2558083127a15240c682af038a04541378788802b003c3b289330c3624dc2558083002a04a40e6801911fe24642a481c70335006649b84ab002a24f449d837704f9005600a89231265005627980051656004c55581711266181c2858b1913ce036c0ba8931126e31e40c78373140604241fe80190172005400ec00f0696000200ccc3d0195005600289330c0e2de4595801315562c644f38a0316c627442798109126e12ac00a8ba3130d0056007893b19f6323463c893d002a0db40ae8161196e005c64a8a0b083a06e200bcc3d03ad005649b88010632055a009c933001e186c0f7891900261ba449b84ab010624f42388807055a10b41178057029a222408b8031031a1af2009c00f126e0cfc4998013045e24da009c889002a003c49e89330c3607bc48c833f0956020c4738641002601c200ac6e9031a1af2009c8070eca187439f873902b5001e00780830a2a067415581c6800b001449a8689127a0abc3ae86d0800b001449889330d9a243a002c00f000a0634501893d000e24dc00a893b087e1d941938013002e006401989330036010436680630552009430d836102fe06140c18245086610c42aa82270c69004e007804b12760c9c0a2843f1406020c02281fd0d12063400985690a3e0e2c1cc824705ba03540158361045212e404e875910e100560078007126e0d2c00f4007927a001c4994013801e05140fe8689031a15a40ec81f7011e048411e400592661b3430a4001804624f4216803b06fe00140078047007e25dc095893d00760004011893312321d9421684830026003c499861b003a1b340f786bb0dda25cc05580bd12ae12b40434013879625f4007807108c605cc026880c800b07144d1800f008e00fc4bb812b003e24f401d8001002a004c0118933123205bc3b2842d0c36067c20580b3003a01c41e58463050a015401b8033088a0bd4030880d000a046c026888902e6161c0b388dd00ca252c05882c10e820cca023c9330c360634140403f927a00ec1bf842d004600fc0c681c506260ec201fc00f003e24f409b803b00020dfc00a802316320b5c59589330c0e0fdc266891916c605443b28c8d085a186c61e8051036617bc25d8ba3015e00b40498cfb107a034404a811f07ea00f450381af18ee004406581d700a6064464a80ab06ba01241b68a0b01ea20d40a0403b801e007c0118b1905ae2cac499860707ee133448c8b6302a224f409b8765191a10b430d8021187a157c01d8127070201440d985ef09762e8c057802d012633ec41e80d1012a078408f83f5007a281c0d78c77104a27340eb8011192a014c0658153141602ac1ae836d02c603d40ff809713d603fc0b98133009a265405480ea8077003c00f893d0042157c0118933123210b430d80a7047a09640c4805d011e019c007801f16320b5c59589330c0e0fdc266891916c6054449e816f026e1d94646861b004230f4095803b03f60fac19881b30bde31dc3958ba3015e00b40498cfb1a16047c1fa803d140e06bc06581d7032232541b68a0b02c626540ff871113d603fc284808b02660b0468e8d1f111a224c061403b801e25dc00f802316320b5c59589330c0e0fdc266891916c6054449e8c8d085a05d430d85f509e630f465b803f0d122de43e28a1506e610ec01d81b30bde2e8c057809319f600f450381af11e6079c4e68191122a058c076848f05be18e40ab89a71a16013a01dc93d004624cc30d897702561d9421680470076211410e40678092019c0078cb7003e008c58c82d7165624cc30383f7099a24645b181510eca323449e842d0c3617d461e81b30bde2e8c057802d012633ec08f83f5007a281c0d788f303ce27340c8891502c603b424781e9014a269c685804e80cf24dc44484ab091e016c3c981ef00ce186c376881480cf03240334053987a075c2f78cb711e60444046850713d501460078937010612ac24780730a2901260078b1905ae2cac499860707ee133448c8b6302a224f409b876511fe323430d8021187a0d740fd83eb036a0cc40d985ef18ee1cac5d180af005a024c67d8d0b023e0fd401e8a07035e032c0eb8191192a0db45058163132a07fc388806f01fe04cc07a89a7092605aa023c0231266246449e861b007e1a2465b800f18f2007c595802316320b5c499860707ee05d4266891916c605442798b790f8a28541b9843b191a24f42168937091e06e42638cfb11e6186c61e8ba3015e024c01e80cb03ae200464a89151192058a01fc00f026e10b40e282af134602cc00e807101ae141c08d8888805b1a2409e80fd0e5a076a013c00f087a06f4150835906c2155424740239266003c011822f126e007c595893d0eb606dc5b182611746014c05f811f18ee30f407483f51632024c065816d015e181c11585f5004208cc112802719f632340c885ef06da073c01e81d7139a3254505816301da32dc05586cd08ba1aec20e80c4804f003c49b8b2b0eb606dc5b18261174602fc08f8c77187a157c50e836b0d120f241fa8051019605b42578129039a) (ReplayFast.packedGroup 5 0x134321848900ee0b8c07380df086607443d780f901f60334063812b0706064c4d0844100b204c2000c00f104a05dc0c080091262280c5b180051656098458c82d71266181c1fb815100062e8c1fa861b01261d6c016801f023a10941fe8c3d139a079c06e8935001a33ec47f812f0926063450e801d000231dc1a180528013001449980030c36243c2e780090d2203dc00888ff08d21eac0e4400d800606cc0078015127a24ec1bb8a030006026c49a84f316c60014595826116320b5c499860707ee05445bc87c5142a186c2168243087a1cac3bd8c8d0126007c00685ef023a30f44e681e7032224545058cb703c6325419680c1027631dc255822f091e009a00ac00f002a34340028b2b14062d8c005826116320b5c499860707ee0544001809b126a13cc5bc87c5142a0dcc30d893d0126007c1fe811d191a006400780031406026c49a89330c360054255893b0eb624f412180231262118c00d80210a3e017c0128300803330a4216822f069615b41468057037e037408083a902d212ac49d8003013624d449e82430bea1cac0148217066a0cb42af8018805300145958a030006026c00f8b631266186c58c80930ada32dc61e80d8804f003c501851f00be157c0568018804b085c044823c804724cc30d86e91461005668680051656280c5b1800b04c22c6416b89330c0e0fdc0a88003013624d42798b790f8a28541b9861b18ee00540b4809307fa07740b681910751007e499860716c62e8c057803c8033003c499861b140628740bd80bb049d005663b800301360014499861b0c0e2c645018b63165632345d180af012600f40098c9503fe27ac001875b005d004e61e81d6800724cc00189231269000e0098931126e006400e893d003224cc30d8013002e003c49d8003098612e400f868f0d22063400a8933123224dc49e8023048624f2011c6cd00461424216822f02fa172c0f581ed10e1008e007826f0d221d9449e80230eca186c40f814b0052236c422884b0c6a14b43e9402389061f4c0118837052a0a3c01b812c80471d9430d80290292236c422884b00d9005e00789310156090c20e835d0086093a001c00f003e063449e893b003224cc00a8919002624c449b84ab0106000c1d283a707c202d40f480268007003c49b80830956004c49984f30eca001400a891916c62aac03e8607021207045bc80191a1a007c366868f0d22063449e8b2b1632279c4e8850b02ea05c406d837307fa323430d8c79000624dc0098933002a24644988019003e1b3449e861b0256008c00783ad031a24ec49b84ab0106068c1dc84510396009a001c05b034202d40f481ed03a6))) (q (ReplayFast.packedGroup 3 0xdb40b08a0b192a004c004c1cf003d001e50189330c360024003800f001a000c3ad893d060200d2007c9330c36063414040098a5e003a003c933000e000430d80171279001e499861b0dd228c2000c9330c36000c3ad802d126a00244988001002231dc2928a03003a12ac09481cd000d00460078a0316c60014595826116320b5c499860707ee05440018ba307ea186c049875b005a007c08e842507fa30f44e681e701ba003467d819106da05bc09b88ff0bde32340008009126224f449a81d7192a282c0b18039077e32dc34c813f083a0d7405589eb01161b34140852500ea086c2a084830a121bb436f81730582) (q (ReplayFast.packedGroup 2 0x125c2f78ba3012600241fa83fd019e05940c580e306da05845058c8d19290026499861b0011002e00187e51266186c00586e90c3a140c39c84830d6d002e0028b2b14062d8c005826116320b5c499860707ee0544555807d06e613cc08483fd000e31dc000800d19f6186c0018c3d0196323407881910bde) (ReplayFast.packedGroup 1 0x9330c3600040e78934800300040068cfb14062d8c0028b2b04c22c6416b89330c0e0fdc0a8861b0006001c63b800b1852))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080400088040000800800024000000000000200040a4000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080400088040000800800024000000000000200040a4000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080400088040000800800024000000000000200040a4000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 74, 77, 79, 86, 101, 154, 157, 175, 187, 206, 215, 219, 234, 243, 250] 0x4080400088040000800800024000000000000200040a4000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j8.mp hpred)
