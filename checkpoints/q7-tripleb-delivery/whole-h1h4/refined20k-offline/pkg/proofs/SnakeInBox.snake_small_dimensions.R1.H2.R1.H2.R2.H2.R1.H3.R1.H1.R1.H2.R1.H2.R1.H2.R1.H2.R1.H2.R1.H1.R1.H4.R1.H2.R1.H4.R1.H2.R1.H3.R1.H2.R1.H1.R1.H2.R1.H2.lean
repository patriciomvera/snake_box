import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1b435863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844e899) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c456831) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e639471863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c436831) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc70881)) (.fork (leaf 0x1722d44a835) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ce38c53867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb4d62234)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be344678c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c62ac51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c6985b)) (.fork (leaf 0x16625449883) (leaf 0x1308b0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x110a1f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622b45582d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c6785f)) (.fork (leaf 0x1422644a889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2444688b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5d03a)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbdd742e6)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x120810))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14e29451883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1541a815)) (.fork (leaf 0x1722d44c839) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e635c698c3)) (.fork (leaf 0x102a03) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d2394628a5)) (.fork (leaf 0x17627c4d81b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1da394668c5)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722c454889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xba16c2a853)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235c69897)) (.fork (leaf 0x15623c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x5)) (.fork (leaf 0x17e2dc53897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14227c4781f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb8d6a236)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b235462895)) (.fork (leaf 0x12622c41803) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17a2d459835) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb0d5a2b2)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d439835) (leaf 0x12681c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x202384688a1)) (.fork (leaf 0x13e2744d88b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744680d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc5a899) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4e891) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x11e80c)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3346284d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844e891) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b23544c859)) (.fork (leaf 0x14224447889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822e45a899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635c698c3)) (.fork (leaf 0x10a177) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x17e2ec5b8b3)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61d439853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda1ac2684b)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x11e23445883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb6d66234)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be3446788f)) (.fork (leaf 0xe21bc3582f) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2ec5589b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x2022043f861) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e62dc59833) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1f63cc6d8d3)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c234467891)) (.fork (leaf 0xf21d439835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2b45282d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22844c889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822f45689d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15a2744888d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x610a212422843084)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbfd782ee)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b43584d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023c4748b1)) (.fork (leaf 0x15629c51883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e636c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1422744d895) (leaf 0x115623444))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee39c6b8c7)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13225c4a889) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xee1cc33863)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0x1962ac45883) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x4f01e)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xbbd702de)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 3 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f63cc59873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762cc5583b) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b23544a855)) (.fork (leaf 0x18624c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de39c71867)) (.fork (leaf 0x17a2744681d) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb2d5e2ba)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822c4568a9) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2444788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45b899) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f899) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xc357f2fc)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3446684d)) (.fork (leaf 0xde1ac3184b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744c821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c4c859)) (.fork (leaf 0x11518f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1f22e45b839) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e6354698c3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12781e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622b448831) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62744d81b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1722dc5a8b3)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1cc31853) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae2644b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xba15426845)) (.fork (leaf 0x1f62ec5583b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19226444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023f470881)) (.fork (leaf 0x16a2944a835) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c53867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb5d64234)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21bc35867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f636c6585b)) (.fork (leaf 0x13625c49883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1422741081d)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043f87d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2844e895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1be36c6b8d3)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22644a889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2744688b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x79072)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11d88a)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b43584d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023c4778d1)) (.fork (leaf 0x16629451883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e635c69853)) (.fork (leaf 0x1021f43a86d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1be35c678c7)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22e454889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb215422815) (leaf 0x20238440861)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be3646b897)) (.fork (leaf 0x15626c45883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10613f) (leaf 0x7)) (.fork (leaf 0x17e2dc53837) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e2844f81f) (leaf 0x13a844))) (.fork (.fork (leaf 0x10615f) (leaf 0xb9d6c236)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x131832))) (.fork (.fork (leaf 0xe214426849) (leaf 0x720dc1a833)) (.fork (leaf 0x1762cc5589b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3646a895)) (.fork (leaf 0x18622c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16a2cc4a835) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13a2544681d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb1d5c2b6)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822fc5b89f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44680d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc5a839) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23a472869)) (.fork (leaf 0x1c22844f89d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xc2d7e23c)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3746688d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da3345686d)) (.fork (leaf 0x1822844e821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a224447889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722d454839) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b859) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2d459893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1f63cc5d8b3)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31853) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xde1ac2784b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15623445883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c470881)) (.fork (leaf 0x1722dc53837) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4b88f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb7d68236)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de3446788f)) (.fork (leaf 0xde1ac3384f) (leaf 0x122814))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2ec5583b) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3646a855)) (.fork (leaf 0x2022043c861) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1e62ec59893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a473867)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1378be))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3cc728e3)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d439835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023846e8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x103145) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45b8b5) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc0d7a2f2)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de344678cb)) (.fork (leaf 0xda1ac2682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c629c51883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1762dc598a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2744d895) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1be36c678cb)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12589a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x13a2444688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x9611421803) (leaf 0x5702e)) (.fork (leaf 0x16e29c4b837) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xbcd722e2)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3544a855)) (.fork (leaf 0x13224444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7e881)) (.fork (leaf 0x1722d452895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee39c71867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11a804)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc39837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622b454831) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x104159) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1822844f891) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xc4581300)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 5 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3446688d)) (.fork (leaf 0xde1b43584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844e899) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f23646b859)) (.fork (leaf 0x11018f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc4c839) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635469893)) (.fork (leaf 0xfe1dc33837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1e22c456891) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1762744d81b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x17a2ec568ab)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15229c52889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e2644b893) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x20230440841)) (.fork (leaf 0x1762ac4d83b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2e45a835) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb5563234)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c6388f)) (.fork (leaf 0x10216d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63d4798d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1aa34c62855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762dc59833) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17a2844e895) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644a889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15a2744688b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6a054)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11d80a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de39c6786f)) (.fork (leaf 0x15629451883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e635c69893)) (.fork (leaf 0x104a07) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762d459893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3946a8c5)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe618c29833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22c454889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x85)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb956b236)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235462855)) (.fork (leaf 0x14622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x16a2cc52835) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c63867)) (.fork (leaf 0x17a2744a88d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb155b2b4)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234466891)) (.fork (leaf 0xf21d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4e89b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744680d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1822844f89d) (leaf 0x13c848))) (.fork (.fork (leaf 0x10a163) (leaf 0x11e88c)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a3144684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc758730c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227448821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x16224447889) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde13c1780f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x10c177) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee3cc5b8b3)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622a452889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbe16c2784b)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13623445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x2023e460881)) (.fork (leaf 0x17e2e45b897) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14227c4d897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11b806)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc35867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x15a29416825)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ba3646a895)) (.fork (leaf 0x2022043f841) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422744681d) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1d239c728e3)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d439855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x116a2b)) (.fork (leaf 0x1b22e44c889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2d45689d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744888d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc05792f0)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 4 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43582d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16629c51883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62d459893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17a2744d895) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1a233c668cb)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762b45588b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d89d) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be35c69897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5602c)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e25c4781f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xbc5712e0)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1de33c6588f)) (.fork (leaf 0xde19c2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa3144a855)) (.fork (leaf 0x18628c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2e45a835) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb355f2bc)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce39471863)) (.fork (leaf 0x1b62744d893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1c23646b859)) (.fork (leaf 0x19e27c4888f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12222408809)) (.fork (leaf 0x1822e45b839) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc3d802fe)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844e891) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635469893)) (.fork (leaf 0x104177) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e22c456831) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e639c71863)) (.fork (leaf 0x17627c4d893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3cc5a8b3)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61d439863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722a453889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e27c4c897) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023f460881)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee39c63867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x139842))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb6565234)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21bc3584f) (leaf 0xce595242))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a626c49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2022043f879) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62dc59893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17a2c45682d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722844c889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbf57723a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c629451883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be36c6985b)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021f43683d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762d459833) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de39c678c7)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61cc31833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xde1ac33863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x19626c45883) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10ca17) (leaf 0x87)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba56d236)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b452825) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f62ec598ab) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3646a855)) (.fork (leaf 0x14624c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ea2d459835) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb255d2b8)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e821) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xc357f23c)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 5 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc8589310))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844e821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13a2540e815)) (.fork (leaf 0x1f22e45a899) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b839) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba354668c5)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22a452889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1a233c2884f)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x13623c45883) (leaf 0x12b826))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238460881)) (.fork (leaf 0x17e2dc598a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb8569236)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1de3446784f)) (.fork (leaf 0xde1ac3382f) (leaf 0x122894))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde19c17827)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x20220430841) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1722d459835) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2844e81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc738e3)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc2a835) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846c8a1)) (.fork (leaf 0x13e2744d893) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2b44e83d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x109145) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4e899) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc157b2f4)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 4 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c6584f)) (.fork (leaf 0xfa1b42682d) (leaf 0x121812))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x1662ac51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b634c6585b)) (.fork (leaf 0x13625449883) (leaf 0x130830))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba35469855)) (.fork (leaf 0x1021fc3785f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x10f1fb)) (.fork (leaf 0x1762dc59893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1b235c6a8d3)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x10f1ab) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x5b036)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c72869)) (.fork (leaf 0x17e27c4781f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xbd5732e4)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e32c4784f)) (.fork (leaf 0x108a0f) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744a815) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722d41c835)) (.fork (leaf 0x1f62ec5983b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc78881)) (.fork (leaf 0x1722d452835) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce38c63867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb4561234)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c456891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d88b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15222414809)) (.fork (leaf 0x1722dc54839) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c22844f891) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xc4d82302)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2174578444b95c20a0408e876f089316fc5ba85bc888b252c49c8398850f2b843b78286829b05340fa44439286252c571833d072d11060c981f8838307040fc425d9ade09746b8443f909a2e6c425417595b619ac409817507a910e61408ae0884308dc01b8adb007200d401d8029004207ec13e876305fe10842df8579087207ec01a803715b61d8c01d85bf0af200e4502842488732df42114385870a2b8a211c62b0845109656d866d0cb2108e0fa87db0f42204213ec27d15c110864a1894b15c60f4c1cb441185fe04741cc8573129616fa201c7db0f3e204217fc9390b0216fa17cc2ff05f207721ffc1f907aa1ed442943fd95ba057c217827887f7055412843f38cf219fc1d3428783a20a1a1f8c8e7173223921edc3db0f1d0f9e50983dd835a2b721edc70907b31c1c1ea43d7909e2e5c42943d590be21640fc43d3867a2b921e5c17d077b25e40fa43bb89da217c40a43b787c211fc22d43a791de0e9a1dac3b1072e0ece1a3834903b90e161c288c5074f23cc0fc438d8142091a1c3c87710f607d21c2cae31182064c4624383867e0cec0ee437f860a0aba1a1c345068607721b8cf711f010db61548dd286d70aa46e8435d8552373a1abc2a91b9908fe11f8ce886ab08fc6734353847e33921a8c23f19c50cc611f8ce084cb099466d432f84ca3362193c26519ad0c0e1328cd485ef0994669426984d232f217ac26919750bce1348cb885df09a465b42eb84d232d2170c10919590b7614a8c5685af0a5462a42d5852a314a169c29518a10b2e1358c3484eb09d461242c584ea308a13bc277182d0a6613b8c1484cf301c14c826717f10b0e14c8bf485832b5c28042bd95a20baa157c3a9072d0ab63d489db0fb10aa66e382011b9109e60d48adc84e7022c040426f985a30bc04cc53f01322b8a134ccb103fe32ca132cccf19a2058656e8160848332fc5958cc0847f33741058cde81c7160c0718ae08473327464d8b2518e103fe07f8c868213042464b8c87047a042413d8295192e08e46238c5718d2042414a826b192e08e464c8c7d18fe31c46328c550552311211ecc5b1646317211ccc87187a2c5461f4109855a042414a8c5904f6312c13c8c3b04ea30ac120823f04ca09a4137823d04723dfc7be8bba847308e45e4423d847a2f5a137c26f17c109a61348bee84cb09945ff423f847e303a120c2731839042614a827b04d609d413b8c6d18de316c62e8c57188e312461e8c37184a305c084826704822fdc5fc8bf317ce02bc5f24109980e300408442ad852a09ec1358c81190631c41538c6918ae3124154cc35185a2c3c61742a798e2316c58e8c5c85330a645f181fb17c90a661208be6852b31341038c4e84f709ac13c8c3884d709ec14a826b04ce09046048c0b18062fdc5fc8bf317ce02b45f2429584ee306213dc275184d09e613c827704e6306a13cc275185109de6088205182509d660f81fd184109ce11f826b181908fe132823f17f90996134826517d909a6137826917bd09be13782731efa3dec5dc427384722f1a137c23d17a909ae11f826717f508fe132823f17d50996134826517b909a6134826b1ef63de45db426b84722f12134c23d17a5099e11f824117d108fe132823f17b5099613282671ef23ddc5da426784722f0a132c23d17a1090611f8bd9048209947ba8f731761099611c8bbe848308f45e6423f847e09047bb8f751765090611c8bc0847f2f3c11ecad5179508e65688bbc846700245b0800a846300245af800a845b00245ae800a845300245ad800a844f00245aa800a843300245a1800a842f001458080068417001457f8006840f001457e8006840b001457d80068403000457c800283ff000457b800283fb000457a800283f70004579800283f32b5c5698aec83ef2b545688aea83eb2b4c56b8ae883bb2b4456a8ae683b7002c56680088397002c5638008838f2acc00541c3942a002a0e0c7d7000d06ae3ea8006834f1f4c00341a38fa2001a0c9c7cf000d06463e38006831f1f14003417d8f2e000a0bdc795000505e632a800682ef194c00341758ca2001a0b9c64f000d05c6326800682db192c003416b8c8e001a0b3c645000d0596321800682c7188400141518c36000a0a7c6190005053630b8002827b184c001413b8c22000a089c569000d04462b38006820b159400341018ac2001a07ec55f000d03d62ae800681e7156c00340f18ab2001a076c523000503ae28e800281af146400340d18a2e001a066c515000d02fe2898006817b144400340bb8a1e001a05cc50d000d02de2858006816b142400340b38a0e001a058c4d1000502be2658002815b132400140ab800e131c00240a9800e131400240a7800e130c00240a5800e1304002409d800e12fc0024097800e12f40024091800612ec0004085800612dc0004083800612d4000407d800612cc000407b800612c400040778882002203ac3dd001101ce1ed800880df0f64004406d85e60012035c1710009019e0b5800480cb02fc0024063817a0012030c0bb0009017e05c8004808b02d4002403181660012016c06f000900ae0368004805300b400040218056000200ec0290001006e0028021000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3a240158e8a861b0c3418981dc8b23037c06d81dc8b1b1d7c29e85c28b132b740ac82788b072b740aa81b7036515de16380550231128e11984a28abb157460242d585aa323a2a1c5431e8915c62a18f428adb0b54648426f84de30c2297c52f1881146e0fe833f0a3515a66b786f51ae1159e74488f51d15159627988168ac7085c0fb45619b5a09a46d5455f9afa35fc6b78d711ac6136e5a08d5a895738dc4308e3886e70e5458d839e85c310bc16542d781c20a220d8c1b115b90b461cd8b4707290b2e2078b49080d0a9e47888ed15e10a561d183c3073d09ee21a841284d7139c408426985a22b72132c4ab15c909061b988f515c508fe0fd84da8297052c31b8ada8213220c43f81f481ff09042af823f04ca09d4666826905ae0b2c084826b04f60a546568c9b195e316c15380ff18ba32742cc8c2e81ff30d462480ff18b6326c61e80f881ff315c6228c5518d631f407f8c9285970b2c63282e1047231e216bc2e104720b5c63e8c95021232ba2afcceb19e909066848d070abe33dc1208cf88abf09d4664832f06aa0bd66758cf284eb0bd42af82d5192a09d416b8c7e8abf32ac16a8c8f190e32a464e8b2719350b5613a8c7b18f20a9c13bc26718c109d613382cb18cd099e16a855f0ac209d413b855d04cd15861378c328abf14bc621455d98020174601455b9b7208646dd45599be6085c6fa45579c021f8470145559d6e0f3c75c454d9e2e281c78a45439e8211c479f45419ec208c47b142dd9ed208cc7b542d7859631ac16e852f04f6311a165c2d70a8209bc16545418a5e311229fcde50f86379a297cc3d014630fa291cc9b193a182c30281f88a4338c47228e470a3b38dc71c8e2b169e388a28dc08d0101146627185be8a2f058405186dd048d14564cf8b931341144e287870908a5144645f8ae28a1f1c2c38783d488bf117c572450d95b610740cb450b8cde2b6a238c47115c914262f881f88a0f074c0ea81dc8a031f0447444ff883a102227bcb110445138612a81490449137e0ea808080bb017456e44dd87da0fac0ee44d5882e106c57744c595c623145c988c6895f2304571418f91d2063c46f444584aa093a21bc25703ed1096303860915e1098e4ee89d913ae276c0fc86010c062bc20a6cefb13be3bf2087cd6f04c635c2076c60d0c1e2bc201dc5330b7d00e6341867f15e100de340868715e100d63f181f4805b1d8c3a5402b920a23fc0fc402995ba0f9c21b8402804300a45728add09922b740108029006a00ec01c8037003a00ac087814d024200b410281fb01da284c1f38403835e2cb2076cadd15b62b94502847b084a12bc222849b0f4205b4053895f08062b8c19e83ef0cb207d407580ec895f111426284af096a14e457144d19a4a34ea12dcd6f04b635c2201c40315c20adc14044cd91d22dc447144cb91922b8a264c3e1098f10bc20344c58fba15d440985c10bde0f52261c8e916e6239a13fc27f15c113062f986790f1d12f656e81b3165e0f72259c9cd172e2742256c62b0c4508a679482291e55121659d827e83830ae4091418f81fa07020a6c10f006e00e401a802b005a00ec014801d004207ec2428add097e2b6c1028ae5140a110c0a6815f085e06ba0a6cae515b62b742608965029a2cb415b81af15c2284c1948403095a2b8c080833d031e03b20a6cae515b62b74260896503660f7424383e702c20ca420184ad15c6040419e818f029912160108035006e2b6c56e801d0056043c25f803b0052109457243ef95c20adc24340ed89362b6c0a68491088207e4076879b0909063e3e084bc829b2b943e0814d0966129c4e5848107dd053624d8adb088207e41f880ed031e1e6c0a681f50cb219b2260c76315c20adc14344bf858e048a25ec5cd087d11ee3b1847a8977255c1f844b587322d441ca44b19cb639c2210cec3044e3b12208cf4b0961043e00e8029084200dc01c8035005600b401d8021040a07ec20884b7096a111456d8a0508062b8c0878ae5036611bc19e8ae503ae090c22f44b5896a043a25bc11d162512be24d81f907aa1e9c4098ae30fba12ba25ac021050105d65a9846082e3204c42c817102e912be19e839488072b6c3b1849b08061e9c29c8533095d104656d8411162512ce2538491139d12be0fa81f90cb205b20c7c18f095e273a24ac4951ea912c624a8f5282fb27644eb8af0829b05f40a644af834606ac407428195c20a0459b827c895b1d8c2b985c0831f063c0c8880e87df2b941f784ab88b62ce4231416d95b619bc0b6866c894f129c56d4441820a11040fc44a98c7607d2248c49115b5129e0bb81730cd5129631881f88893252c49c8396884b110c247847b08911086210810d006e00e4016803b0052007401081b3048608dc5728adb03f628142218425090d1286237849f83ae117a220c441034e203a076c52b01da07e43da88e6884b2b6c3b18ae5084a14cc57183d387a6127a212cadb0847108c212449f88de117a210c10d005a00740d9842088830414220449d95ba10d41ee449b90222e6c407449792022bc224acf4f045a3d42248c16502ce19aa247c7630ae616fa245c57b0b7d12264a988e6890f2b840f5827c888724e4221448583ea1964225c13b0cd91046222844b0ec610420d9c1b315b911ee570876f08ef077c13f4171822205c40fc445390b6) (ReplayFast.packedGroup 6 0x2b8415f827c8efb1ed447481a710a9121e15c84868eeb0f540fc87b510a91db61d68396817b166c05e859c8eab3b8c3a8cef31e051cfe1e483728e7709040fb47378bfa155424a85fb0e630bd420882dc8e3b1bc40fc471987362d2c1cb47179a9a358a38ac6850b3d1c4e07e85d68e1f14ec465470b874e07e43da88e88e1313ac40986e901a22dac2e24707933605cc4d14705902202fc40c470189d617c42e246fd95ca077c37dc46f08b91be657187ad14d212ba37ac4ef140a2042376c435080d1ba606880bf0b811ad635486b48dcf033c06981dc8dcb284c20546e3942610d442546e184962cb412646df83de07b433346cf83d61ac224fcae508e2127a363c1e503c6199a362c2b705111b0e32d865903e91b06273823e8d7f051c35ec15b0b551aee0a385aa8b1f163c3af85ef0a6e24e42e146b994d21eb44ce44458cb2111235bc5390bde170a35ac9a313421ea431981f8877b25dc1de46b38f42173234bc9770d2d1ac606a866a8d5f077428381428d53276c4ee81f88d4f1e842ea440395ba100c1ee46a3860a034c01f46978f461752347c03d01a61692341cae508de079422f467f95c611bc046836089431284572467588b619be0f781ed03b919b60db81bb03ed19ae15b8669852e0a2201fc03f0b49161e2c382f28ccf0c5418b81dc8caf1eec2e6435d9da63abc1ae46559d1a3a7a329ce651cf1194671e8e528c9f384c71345f99c2638b22f5c5eb0bf119366ba8d8a8c9735d46c845e79a92357a2f2cd491ac90cc61988d3a85d70bac68b45e399fa345a2f0c2eb1a21153667e8d108a8314142f48d768a0b140c2f38d608a07140c2f28d4a8a070cc42f18d3c86630be42f08d2685f30bac1988d1284e707f4009834304e50bae17b82eb19fd00ce007800d03f6015c17c803289831da410c84c0892725ac282437d9542140a197c49306f9099e133832e8533099c64582990a9a328a17bc26705ee150464645438452150a2fec55d0bf9192677c8f088c8f3be478346459dee3c1a321ced91dd1190676c8ee68c733a9c1b646379d0a3a6a311ce871d3118867428e988c3f396c739461d9cba39c230dce331c91186671a8e488c2f38d4725461586ae387a181cd970605184e6cc83028c2335b46c046079ad63602301cd6d1b0518066a18d5481ff03fc699435581fe34c2197cc8b05ed099e197826718c50cbe62f8c7685bb3d5c16e42f59eae3d72065c0cb1a350b0e0658d1881ff032c07f8d1c84eb0b0c68040cb8c020bd41aa832f019609d46654601858634122ffc2c31a050b767ad82dc892b3d3424a45439e7a150a2fecf3b0a8515c679c85708bf73cdc2b842299e2608a22aecf1104511556787855c8a5f3c34297436d9d6a0db21b5ceb306d5108675884210aaa3af2210c4211d910d5e6f1835686a737841a943519bbe0d422fccddb064d0c0e6d4830285df369c17742d39b4a0b4a2f5cda1058917a66ae85e79a8e179669c85e39a461786687833185d633ea17bcca105310bae2a685e106620bdc6618c9f05d517866758cec8a9b32242a0cc5f18e509be5f9826e86e32fc413742dd86e20b742a08f6685bb0b747b7437186e215342a08f648a9b0b747b6422984523c9c2a68f1c845308a4798455d8aba3c942a68f1a8abb08a4797452f8a5e3c8c2a68f188a5f08a4796436d86da1554760436d88423b321b5c36b0aaa3afa1b5c4211d950d761ae85551d750d762108ec686af0d5c1ae853f1be10d762ac8dfe86af155c706435386a60d5c29f8dee86af15646fe43538aae382a1a8c35106a614fc6f643538ab237ea1a8c5571c110c9e19383510a7e37aa1a8c5591bf10c9e2ab8e0686070db418185611b6d0c0e2ad8dc485df0dac17785611b690bbe2ad8dc285a70d7416985611b650b4e2ad8dc0858b0d5c16285611b610b162ad8dbe85870b0c1a980cb198e0c9a161cceb19e10a6614c835106060bbc662429999d633ba137c2d30a5e09bc1628299058615722eccf1f14263c820b8c11102e10f6e10c83da8baf120428044df83fa028426f414383fe05640a145d584021f9c3de8798810307f40448080879f0f3c485839a89ef07f406180a10101138612a814909ee1382222c1ff095910960aa844484c7275c4ec842504c500ee2bc803a850f1d8c14344b784d21e0a156c21705590ede1db8ae4893317045b685c684630ebc11884190931066656d819716520662090c4b70241030610380c088c31184572445b88b62b92231c46315c9174e33a8ada86c30d8457145cd84021e62116c22d1519172e10b87d88b6f08c424c45b38e9e2b822d8c74b15c116be4638ae28b5b230c5714227844e25ca2d5c1ff02850d8e1b18ae286cb0d94571436986d22b8a1efc22707bd16a610586568b4f07f404045a583f600ca0cdc19b15b5168e0ff862285b7086416d45a18ce22b6a2cfc66b15b516763398ada8b3719b456d459984622aaa2b6c233157513d63a88ae088bb1174572428385062b82142c28515c10bce0fe852885ab1d4c57042778e9a2b82025c04b09ea2b6a065c2f30196329411c8c9b193a329c2fb8c87191631d413b823d98b6038c62e40cb8ada0b54643823d0ada032c13b8c7718be0b4c297826f058a0a642ae82c317e22c145f9423d98e231d411e82768197316c0658c5c8b27074415c82888627))) (q (q (ReplayFast.packedGroup 6 0x385c71885210c2e396430e8e6d0c423a0448e8e950c8a254412e87368f6b35f42af85690f69279e240847f1395279668f86851a41192612d8d788ae323cc07888e688db11b42db454393922eac4e5435d93823bac2f28d791b1e0b4c70b8e2b1c82395c7348e7d1d2210841ab8ef30c92179c32685eb0c9e1944329835d1dc23bbc78288a90a8612543e184110ae214bc0a68efe8ecb1d643b28af093bf0ae41268067048d271e111821f054602642df499395c60e1429c898683832b8c477899280c7027c15c81c100c609324e2c25904a62bba4e1c161049d25c64b88b630d6d27066ce82a31b35032e06589bf9a1a34524dec33d0ed926e631a87ad136f26645d5899a936b0a3c0708592936703340fc427383a60f9444b421b812a0a7c10e8b350435030e0618272935f26745c889a0837b06f40dc8aee890b14cc179406191be2e7c470405f92c2254c1cf403180be018401880c0887339b47818e811de63a544a888d881ab2b8406a829715c2121421c49a587920c2c25a4487890e2b82362c1d10d89125e47c8496932b18c42ce49938f561fba4c3c3a703f21ee44744981875e2bba4b9c7a10de925c629c85ef0b89228e57080e10fb1184623a85b68c072b8413f8b1f0509136e30886031ade35c46b384da8203170408085be8c870a44320c1df051118e631c864286db0db4321435186da1902169c2d306a10b0e1618d2c8197032c69746439146190a1abc8a31dc90d4e1a9879906ae38824b7c3531c3924ee1a98e1a86d73a941b5476f81ca24ea151c2a30ede2b6a499c09d1265259614880d50d891ec64a189648b0f1f6c3d845358d2614d42c346a792ee1a9a01fc309007d09ce006827286f301541bc487f8d2218a432c85a28d2f21fc34b496d88e2117a0f0c1e10e7209f22f1c5ff0bc5047e04f811e92d72b9426e845c92d30a3426a49658a7a25524acc4eb102d25563d68a6911952546751836a929b21ec2a783f0928f01642d2494185260a2c577493b81ce0772499c6a90c662672497c62d0b4524b64ed87b9139924a61e483a09247036406e81dc923f1eb437a491d8c7219021bcc0c50fe101161bc856715c500c6018804504410af63d782bc914f3a44210c8a71d421082032c76304ed018603080650441017e02f8063044124662e18b630b890de674483791d15245e64e8c9b026109de13b8b890b611e0e3c1836a8cab38dc5a78e3886bb19541ae40358fca00d248ac935125516162c28c5d0472321c43280c718e20bda47fc57b0a621a3447f48579ac635e23aacadb09de215a12ec8a30ea9043e087825d15dd243612a84369217222444681f491ff22342a882f28e07138c11f429985321c0c0fc48dd927213bc2e0470d9ade1c346b840c3818603140ee48db9d2a3c0c7518ef306d623664518ee28ec31d84500859891af2d141b248d58146237a468c95311bd00b657086c30059231e3af853d0b7d22ee45d8adc918726745be89a2917f1efc2e6424b849e2c4c12548bd8fc61aca280c9530a0122ee02888b5858e09e2458c36506d2023417381dc901712ac720450990321c140d381f8825b17bc284406b843a01ac110412b825604b4577468395ca202c1f6868309b9202e572846f08c2118c0f183428d070d0c34146c187061db22c5c58b0cb613f4360480988de0d823f7cae30fde16b213ac3711a1a2b7456d8cf90f8a09d468a8d288e6f176439b4639901218e21aec80b10120d72297c5d90a5d108640484208bff0dc42ff45eb8f3217aa1a8c79906a10d4e3cc83528c2b1e6430a42c386e20b0a457c37104e90bae137837105d5032e1b880ca8a0b0dc413785048bc309bc1b885e086630dc4137833085f30dc413782f885ef0dc413782f684730dc4137823891570dc413785031ac9180607f86008bfb17642fe45438bb2150a454c5d90aa9190e40586428c83202c320436b90120daa1b6c8091d520db2453c80b1da9228e4058ed6913f15e42be81f4912f05742d5471184b635f2386c7110e1a07e2439c1f90d521edc4e748719426101a3d8c7bd0f6121be064811e90db2b6c2e98b7d0a150c06180830703b9219e2a588e290cb32742fb8c9a90c32b8415b828490af1dac2cd484f95c20ae40638282908709bc1b88d0d066120fe3f4883392a624aa412c4b30f8205f450889c890471f6c3ef81f4904303543fdc29104fd0d564b08953096903fe1b883551042342c40687fb01fd208616180fe901b1f1467b480b9d9e25ec7684371997e052c660426f84de13cc1b848099d5a252c75547fb84ea032a3fcc191034e239a3f9c3ad07411fc601e85a48e0317c405f85c48beb17c4275870116d617022f9c5f30bea2bc23f7cb6d0995013e010804f0b491f6657082bf05011f5e02085a48fab034405f85bc8fa70f540fc87a910311e4e3c988188fa32b8415b827c8f9f237c3be88e901fa07e237fc55311bd073668f81cd1a410a666b786ff1ae1099e73e8e908473099c11c82988f9b385c71547cb9a3e19f469047c79df627e477e47c59a3e06fc69047c385ea0b723dacd451a991c0e6b787031ae104162658105095d1ec63cf85cc86170c4418581dc8f37213c5ca88508f3337543d78dd68f2f23a407e88de8f2b35bc3868d708f272d9c40b47918c6627744cc478d9d023a523c1ce951d451e060fe81dc8eff) (ReplayFast.packedGroup 6 0x2f1e4a184e5118d2d6655b8b5907a52f1617d8928978708e42a64bc19c5e2efe7228aaa977b0cf45ddc3a915412ee605085a6976f11bc04a82208e6f3cd45cc8623123a191439b8f03176b3bcc46c895117673a5473a8e8085ff026417f4bb194f61f042a146499a8a35342f2864897573a0c74a45f98bf2202a5d2cd451747141451c825a8d3f23cc47346138af21a7a061c013002a030a1a9c61306a527c64f883528c2b184c30a4aa793e2185217acaaf05e9187e553861e97332a9c7374aab954e39b2161c2c31555032e0658aaa93e736544f94aa99a562aa2551c0e315452b5e43b8ad695f72bec5724af381c62bca540c581150128ae0f58a2a9517281c5454b93883a281c5c5c7ad093524ce053893292cb07444b243d992f20f62236c41f08d91be637c8ae28b171f7c2c5469d8d3a25e431f84449713144c57e486f926220ca095c12b10dd2e1e237821a970b022427b4b559286231c2728864934b16445aa89a496fb16fc5bcc0a116eb02642d34b7393ba18ec4e84b7184c6089c0be4b6f84c61aa429c8a82951b0c1c5464b6d811a137a5b5c4f90f352d864e889d314fa145a5afc2fb076228925aec7670eb605f25adc9c516352cee6bc864a94332cec50c4b558142146a2e5c3a70d52172c0fc4b53842e2432157c33d055d2d4635489d286072b841478302969f02c40fa428595c20a3c0ef8284969705dc4e54b498c423a0448e8e9512a22d1e7758edb029a2c022d7c8f30b5d2d1626885e48977029c25d4b4395c207ac51845cb8f721eac2e5426784ce0daa13ac27515512cee59d8d7896830ccc0fb47d786021f5a09acc9d026a326a09ccc9b026f04dc09c4485890a07d259ec5f315052cee2b48d5a8d171a2c2f54b3993b61edc4e94873858e0462130c0ab014a02a4439425f9ade35c4386826104be158a593c3571de50b0602e82c0851b0a34144468b962619321ecc68b07b102ee05d85be955b33e456d8add1a1a1f14593480b90162ab259bce2b16512cbe2388460964713445914b2d9b2627ca236c3af08d92cae6948aa8965339045564b278a9a1342592c1e303ca0772591cd4f05dd0b4e6c7893b05a60972590c63d13ba18cc37785a8963b39143108aa7123a39b43228b0f9d022c3a58dc21f1652088258ac4d11a9d2c4e26885e68f0739045568e6886bb3a043c1835c85331aa44e7427184e2085c14c4b0f91b61cda582c2170a452c0e6c782d295ff026457f413982722bba236c2a108d92c0632288d90ea21cda57fc08d095d2b9e14781df15cd143e275881287b318fc497403f80aa031401f43c18a1e0f62152c2a5078211b257ec1f50a6b153c29a4afb88f211a423044bb812e0e9c2a484ba95f311c42314af789d217c424c46e989f61ba442644cd8f72133257acae101c21dfa574c12d0931219e47988668d3f1a7c5744af38b02121a569cb8115a502ee05d85c295db0f141d2839895d7252c49a839695d315442424ae7857e0b5a56fc3a70a721312551c58115452b664a5893507312b5e3d186568df314f437c41a5834a066256ac91d0c89258e57081d110c115b64b1856c95a702940548aca95a302740538aca947b1eac51e4273828e09ca566c161036509c66b782711ae12b2e35489d309661edc31e81f8959305840518250958f1aa42594ac58c7a12ca55bcae50df70cf437d404d8042013255ac0b50b7915fe2bf84e50b7d2ace1e283a095631f044af855314f601822fdc5fb0821097643e8a8704b90d76543887d06b90bbe43e8a8705dd210e536823d10851cde54387368c3f21f430f44b190fa12c2175c23d05d5141611e8a6d0a09178611e85e0866308f4536833085f308f417c4239847a08e2268ca6d09a122ae536823d11551806536860081ff29b407f8d431aad2abe543849488232a1c2084aad90fa395a555ca6d1a812aa65368d3e954f21f472c46f992861be23eac7d51099144e4af84fd10950f6628983d908a5013602685a488c72b942318b3d08b92a9653e806095470f241ca4aa1872e2a56590839e8e3b1bbc38e4a8f8082037c0194a8d808227b20bcc591072905ae0b58179139d192e32582d2951711c43d689a293f71eb44fd46558caa388a543cf4714fa3d2243ece4d150e393443e8e4e950f2b8c1a08e4e950b35a42af4a838b862d942e34a8181c629fe1e484b484e309c413681f694db34d40ec8d368e23356c6b3871094cf23647794a538fce1fa40fa4a3d93b6268a51cc64d0bd528ce4ed88c290af351412d8d4d10ad28c657082b901c209f2515c2b9052e031c1444a25879203241cc4a2391c62e944704a1f940e102a2e6c1f51216173250dc93912960e7a17bc2f7047928666a78d630c91285e04c85c2942b24ec7174a0d95c6250c29e851094170eb44ffc0c907352196348869303e90bde17b823910ca321a3f2c4e50fca24e440b49fb95c624c426549f9883a102a4fbc04115b613c443649d1939e2e644e849f58d5218c428a447795c20a3c5708476826704cc19b83de93030e944c0443985a635e46c7430383a20a12169c9c105a50bbe4e084db1ad20c0c6be86151b26186c17784b112761884717891d1c8a191472c84390e6d17ae4e085ea93e7270417746139382184a4f8c9c1060527be2ba8939125527b606f89eb80aa16924f4c28f0d8918762778ada84bb)) (q (ReplayFast.packedGroup 6 0x257c376897b07da28143218480980310d4071858115460f241a48399080e13740198bff8642102a40fc5331231120652f83a707e215240fc84810f56207c1d94bfd8c5625e44cd4bfb83ae11e412c824c97f30b3c2514bf794f215b2441cbe115e61bb41f583ed0dce0ecc4414bf58a9223825f9c3ed0dd92f8650287ad17c12fc63738396978f1f2c4f281f88ae315c447984c495d31b0c5e34a5f8c62277428a49f593ea172a084c1090a11253643a8a5f11e227ea48fc2c70b1122964bb8ad2914305842a1489d91e2253244dc943123d133653d886689031aa42528515093e18c424084cc8c87226c31587630ae62bdc3218515113a25c435444cd874e13340fc489b8ec615cc57b838709c612642f786a9114a230c450889b091d2296452889d091d26e653489b8894b1aa44d08a3d0949190e51e86430c6227744d046438ae62ba40fc84e312e20e1c44d864295d31d8c57449b9940a26e2018c90d006207da5f5c2db15dd2f864a184ef093507160e281f6871b0b1c1c649878f9627944c3494d91da0e9c276894c853b2bbc4e2829d04412f4e16383fc95fb0e1c57e4bd182c209e25e3c62b0b351afe0f186be97833c2c4544ba18d3a07d25c4c4e909320334436494d8072142a040c1e501011cfe187873e903f2e041d381fb07e225342a486a90b96145431581f5103e22fa5c0c63113ba267a018c08f0061220e1d88bc484d7153c46f41099742220c084803504d52dae35488c295ff29a458f427b883a09ea152c4190549190e315899a818f031c3214179879205e2579c0590d45190e15f864295a31d7c2c085b0952b35e44f9432393a62e044e7431995a20c641918a9495a30c641918396959324ec5e04a0d89d617c42e047918afa2f1a39bc4eb0b811c3e5cf8a0c8b0b391430f41e181c20afc0f044778f5a2042200c7ad10350d761d88aa085a7076422d40d58fc21022037ccf9115e032c07f8adb1426035474e8add086a10bc3e284290866388c77584ab029a3c2c568897b07d60fb42028edb08ee100463882f70bc62cac6a984db0b26361473a856700de29a479a8d451a9a35a42af8b2d06a6186c3c88d5b10ae2c0c4b78e2f1c8a187c39b8621165224747158b471c2e25447078e95177a1614740406f8ace39d456d83eb07da164c6c28cf9115e032c07f87c50bc62cac6a984db128611dc76d897b029a3bac74e87ad179e1c3c6ad8711165a0d4c037833d07663cd472f86f9151a215c169406f8956388c56d87c519f2178c59588af0196354c4bd84770f5a250c5e7870f0e2203fc26d83eb07da164c6c28b2d06a6186c6ad8591058e1f042b38e7504b63b6c74e8aa1072a2584037835d03ae2f6c1d5854300c22714564435d9cbe1be425784b11a8a215c04c86211a9a2c0c26f891d12de13745568e2f151a3914707835c95a32b7456d87ad03ae2fa44a18ad103ae0c5418b86670b220ecc26f82f515fd2b462048a07172613cc27584e513da0ecc17a8bcf0d52268c1de8ab717911e463e08a7b10ce1c3a169ce0f05a50d76555835c8e1f161c53d8bb10c262b44565863f07aa07d44118b6a8d4f075c18b8be10ccd16be1ea85ca8b0b397c555419f95b6067c35d447787da0fac23b41398272327223bcae10ede11da284c1050a12132a06acadd0b5e0354200c3eb07da1b9c2008405034a2f8a06ac5af15ba2b6c2c280d514d210d435387dd12621eb450989530f821c3c42a86e30f22217c1ea805d071e0e2c1c986df0d52116c4f384810c76237c5c480a310e5069656d803d034a1fc23c8c40917a2281c3c883d48b0b16bc56e8435085e2b6c3e28a130d9e2fb46c28e0f1c4612ac67c88af019603fc6a28d5109b62a9c30d8beb17ba356c72f84b11a1a34542c28b2b1276215c7178b031c8a385c5558bd284cf0d447348267168d231e748836a833f051c0cf819a8b5f2b7449887ad0b5e29a43d88af317e225ec1f583ed12662f6446384eb074d2fc637c8bdc97b32b843b783ee8b5f2b74217843515b6284c57981d706062f644bd83ed0b5d2f6656d8cf9115e032c3e28c7105ee178c5958d531a8a35346b4855f01fe136c21784350956388c5098beb1ab6215c4f98bd906a625bc30d8e2f1c8a187c5ee8e5f15562fb47078e1717a738ac5948e6917e116be3ee89310f5a254c3e0886f10aa2a64549885b10be2f4c4e789d309022f6c53785af08a60f543ad8b7302ca26bc28a896d10060ecc01d81fb0b992fc67418f0b0ace188c79a8edb1d2a0d445a3836b1d222fbe73a8e7c97db0c1427f430395c20adc1814beb97ba1f7449887ad12a61f042d78bb110aa18f41ea4be9828e050a5e8c40909fe2f425f3c0c912512f964b78e2e97c7075c1f684dd17c30ecc5c24bdf83de13da387c8f30e1d2f760eb8ab697b712041e94b5b8b2224a21adc3ab06b60e8c5ad4bd995b62c0c5ebcd8513692f56503841d1346266c0b985088b5f14e42d74bd396ba2dba076cc9d01da326a5e8ca0710312f3e29c88f311952d265cc861f16912f362588aab16912c7e0fa83bd0c5a266a142cae108ee2c7c1424ad38f4622fa38ec6890e3a1b2217ac47108b90b7617a82dc84c32b4c1304bcb8c7e294a2c9c76f13d1161612d8cf9115e032c6a28d511ab6359c6be8d1515b62cb44f98d8510ae0a3c554854d0b0a164a5e4c533095d) (ReplayFast.packedGroup 6 0x1d6c153817d141e274c28985c5861e31d22b2c9d7054d109e508877b15322fda08bc38f080e32ea083c5bb05461d9c3ad8ae503ae2adc1f6833d07d616445b6866709ba0f4c23c847d14fa2d644bd8427074218440838117078a2b7460d81bd138a2faa213ce9d12960ea41d583a30fba31ac2d28add09e6159416381bd10b606cc0b0882485670cf42c88b6d0cce11bc0eb8b5b00ae105c4a583ab0746169461489c515de13cc0bf8b1b05660b6c04c85f70b89105e213841699732b940eb8a2b85720b5a2ddcae505462b840f586028b7328ac570875f0b7216ec57282a3019232e45c98cbf95ba32f60eb8c5b17c610245f486a699772b8c0374a2b94562b9265ccae3075a0cf45718031196f0254021c129008603da410c82115c132d613a87631967228c56e4cb18f6a2cb261bc94b0e310cb602e832d087d122605184888d6f250c3d686b7141a1c1c0fc48d1986e1cea271cadb09c621b235fc7c111a119fe57183450cfd0fa61f486be8c330eb45f846178c2e186432a8e2e995f0bdc2a6450f87aa143c3e94b1d9276186c71784b1163932b63d489db16fd159663985649957256442f84eb18e5245613185c2903f21d448a457b9a2a2caa15dc9350af6207a0bbc16702ee12ca155c2ab05762bba3cec9530f76237a2e6c7b30f3a1732654cd671af9329e7118b3789562cda652c69d15b5328e707893b1799328629e85c894c72a4c5314c7f9a1a2b7456d8cf918fd327e0968c8c979b3b6c71184ab1c5e186c5e64c999002215264bc43505fa27e264ac97b14260fd44e94c9392f605841fc89cc99231aa41914c8f82b2050c0c081b0969338ac5a44c8d8ebe31f263ccc7915b5322e05c88548a2725e44a987c104d60ef4529851299132b6c277859e84d722341354c8595ca11fc0ba467d837e19f456d4c5d83ea00d462e4ba18c262e8221ec43d09450b9e571809508de0b9a641c05d1903284c13c4b7f93462dfc4cf4bd189ba2b92497cbd1125d2f367228bcc87f709541fd4c7f8f8a1342247c4ef091d31f629b8a8298f72b6c3618755940a18d43aa4b05922e1f2c58281c4985b2b6c32c8c2c98f313bc2cd4c7785fa31d656e86ec94f31f0453c8a1113a519d653e867515c931ce5c8881298df18d46254c6d9706167a0e1c84b0386214a604cadd00aa2f4a5a4cb29169110c615d8431181131ae02a8adc98d32b9453e846103d5319e2a588f311d50c36186840693971f044e5482183be2082632c3ed060a10224f7c313040a1cea4adc95b0fba27ba631ca0718c3284c2074c5f989e2b7262ec90b117d026e18b804c810f021c04d85a698b70c5c1bc4c5980aa0f7262bcb91102d3156214843315dd314e624840f14262722628c3ed0765313e14780e3057e0a240e84c4d926211da4d9c33d15f109ee240827b15b5206e56e8161056e09e2285cadb09de1f742c08adb0ec630443618943020205b428583d513661e9c40d4c4b95b61b0c2cd4641851e19024d9c499020226ca531c94314c628043b38598989310bc1f0840e988f27e4622c48115b530ae18289f8966730ac40c489d87aa0f5a194c961065210fa161c2c31a3e032c4578cf919ee2ccc690410982122b8a1adc89d15b50d661ac835a97132e2456d48ab879225843e0843e86630cc445548d78662235a22dcae5067a116a621c7dd0fc20e524ffc95313fd2f4e5e98adc839b07940e647bd92ee1ef245fc977117d21be43a886e95a32b44570427b85fa09ea1e9c3d315c92d665ac8ae493f727ec571417595ca05d422d408b868a022a4a6c94d15c531060ea8b848c2721ec309453590f614d261fc94b079d1cee39d8e88981f0c145de401b803600640e2452b8a56303a61ec1d905e908c6149823085cf0b9c5714c3b8ec602ea61cca7b0dfd30de1058312806300c45714c358fc2309a592ca13109901ae5728b25156d00c623781d715c602541b0836500d601b40184c338cce26f2308c41b0c212d3e0a78b4e98630eac1d181bc93ff25844ff4c2f8f5e0d8239dce8b008a1cea173c2e706c130b656d86290ea930ae5b28814832306440d188189853075c4e282228b871d7c2e085c309d614dc354408b81162f7a613ca07081122fe3d088be984b24e42fa48d791562c0a261c953098506ae56e843500b6247a0c8c191035627321b1cae311ae0d8a3dacd4d0e2235a43da4c238a7a24d42e14a1981c60e52455c2f70bfe34545958d4f115628642684c218b222db260fc4ef140a19da5a4cedb16912f9e1d68be6983b1a4c1794c1b8852105e20b840a983310a42054c1790462b5a4acc85f12b121ce0508872982b0f341e281bc9827077433389ec9823250c01d4c0f8a8a0bca3dec7bd0d65303657185a7013224d426241cd801a0d0c04685a6838b347c6908add039a0712552c7c115492a063e0895f1095213e1878a808c932b8414881d1109d134617b85ff1a2a2cac2a684d10c923514605c5050c97096c3254481861e1202437c7dd10dd30261e3847d0945301e1348bd0980b028c25f4c03876605e2240c48115c920ae3d58a32846311d411847f989621882240c8830ec62f8460084810243016c16386ed12f60fac1f68c030792164408c8ad90242281405180a114be137401984f10932040430581f90b9620ac3fc4c03869621d40bc448197c2220c600876315ee)))) (q (q (q (ReplayFast.packedGroup 6 0x2b463987e495ff1eb457f4c2f96fe11c46174d5d81c603842d84d2f905a21246974d5981462a92133cb291d2a099a17dc3a905f62d6a6a0ce171a81355e58a8b0519992bf627e8afc9aab051c68b4b0f9a1a335466b84db154e186c2588621123a24041fe8b2d1dd628540a68b0e9a972c546914d4988de118a6a3cb15168934960588d2515a1269e4d3818e8daf1f0453d86d70d7d2d463cb8b5099d735346754d29816a34a233ac7c10a8619d26a1c0b70166167a623c435188d177e64385de9a83336c6714ca19286328258fc0b1128634dc3d68a6905820df432f865d010a02440ff8b1f0cce309a69ccd3915b534fe36d86d50a851b5e36b86d10a8534f61f082e09a77242c4194d398c6a340a69bc0b501663282587c645177e2c3a69ac605191934ce31a8c1e9a633cd43888b2d194534be71c8e2315911cde05a87369a5b25ec27f4d2b8d52324a694c0b30b8d349e4bc84449a4b09a4070864093bf07ac4ef451980fa020c28c429987c20a62244c3a709111a2e6ad825b0d15348e6b18d1d84b610e2404c0951011346e48b81c49a330c3c5f94ca18ebe32823dfc1f512161efc45e4d17801e19bc0a14c3992be30e2419c9391065344e5c0802a9a230f54200435d860a0d721acc41d06b1343e2c2851d19bd342606786c09a0f2f0c5894ce3977e338c28e4d05851e0a22681cadb140a31e2665cccb155234066868cae99ff254c21e4cfd94fa11fc4e94cfb965620346634cf596262034667469f8a921a7a032c06515c131be56d8a0518dd146644f87630a3124066688710845b08b44808cf391fa07e22ddc47f03ae16ea678c2f513310196361806498df139c6374cef911a1afa676cd5b04b633ae6b18a94982f305c0fa4cc7998e2aa4674cd0d1785339e5e18b1499cb1be4571470f999a2c5438f8cf68df31eb4534870f0df132163008c849917210c66884db0e22322a497c979125d0bae63682ea99c7391c5554ce19c8e2e6266fce470c3d33767228b988c2f25bc30b4cdb92de38c266cc93b0c2d335e1618d5299ab0b0c07f4cd381963542668c0cb1aa5210e06580fe8bcb210c2f24ccf9086179a666c8431a9d332e17b85e299930bdc2ff4cc78472178a647cc8f15b917362e681f498170cc460542b385662b723cec8890f391d86532876097ef036c5fb4cc594260cb2661c1d317d109ae4ab826a8653284c1944cc18fb61ef265dc877114932e605186be996b222445f48338fba20ca637cadb0eba31ba642c4db1909322e59689f0990b32c44f84307860e27b2636c2390bfd30a66be8d5b1acd15b62b68ada980711f44e24bf7867e2db2581c3c916052fae503816c839b004c0e64bcd88a62bc45078854956b02cc55a47cf87620c141cc443d90ae1f3a1e8c2cf07a210f25a4c30507692c0e02d88728ac7245c09a85630a452b5e1ea8c570a1d2a3e02a8278951710cc2514a8181c227a21a1cae506861bf2083c10715c927ce27a8b7b05a9256e4bb8ad702f6161a42bcc8b10951d6e27781008e3f1f1456e46118e0e14222fbc0e30b0209f22ddc46f07c211922dcc01b13ca09c2010c02103b9168606d88d50b4d15b663685a08acb0c54610866689c311d415083ab0b6d0d6618284128567016c24e406595c21604032425d8c5a1ae2107c08b09b905d606c8b6c813729f40ba406f9cea01bc2dc8c7105ee17fc06580ff196a354c26d87111ab616ec3af885713e60d4c151820f0aca32e46c28b0312de026c3af8f0b1cea2b940eb8b7705660fb41f5859104ba397c19e83d316da11f4333835910ea256a1acc33d03ae2a841ac8c1b15b909760a68edb0ace3bac79a8ae504ba383c5e6886f060a2a3c60142b3829a3b6c2b38f0b1dd63cd455b8e5f04ba383c2fb409b95c639841518ae50ebe075c27089f319723614581896f1e1631c417b85ff019603fc65a8d5309b60d4c5bb8f35067a2adc1e983ed07d611f423c859116da0774159809b0e762f322b2cae503ae0edc2b2420f8b7231c417b85ff019603fc65a8d5309b61c446ad85bb0ebe215c4f983530e3e3614581896f0c2e39d4037856d196a16e463882f70bfe032c6a987111ab616ec3af885713e61c7c6c28b0312de39d403780ff09b60d4c57281d7041e2b8c2b38e5f060a10747858f3515ca10241f085f7979a177664b8adc8adb383c2558e170a423c2c572875f03ae2ddc79a82a30ada11bc27083d316b20cf455b847d08f20fb41f5859116da25ac04d82b30e76388c5a4456d8c3e3c2c79a8ae515c6397c2b38aab0c423a0474a895106da109c5a3856584e630241d944279e162b940eb8f35076e2d1a107c305083a2b941e9833d07522ef455b8a7d124224941f683eb0d7e2d6c2ed86e51501045e1f683eb0b21041e1f08c8480df3a740838ae310ea255c2dd87670eb61d8c572806f15ca075c3b183b707c2045a037c06f15ca3a741c783490722041c5718935041e3a740838ae310ea16ec57287631975083e203840b09ba2e4c2798c6b0b4901be2b6842700de283c15385d7093e27ea037cae512f61f04571887512ae01bc53e85d70aca274a037c7c115c621d424f85dd15ca075c22f83ed07d616444bd89d7139e0584125820f09be199c0378a8b0815177615389fa8adb21d44ab8ae504ca29f42eb8aa50bba17dc5088a990ad917de47687c10ece) (ReplayFast.packedGroup 6 0x32ac7078e231db6343466a87c509563c2c79a8e751cc2102c20186650376061467c827511a21b5c4578cd11b0a16cc26d8aa71242186c177825f09622cb43108a15177e3a0474a8351168e0dac7488e7d1cd22ca47158e1703ae19741e98bc314fa321c2ed86be82c71c9463d87dd067a24e402e884902c6346421a8d67192e1efc50f840b08060fac6558b7303121f4c2c88be71826163c581472591123302335c8af19a2136c160ce231c1e34343e2814d1db639d47758cf904ea22bc48084bd0c2a361465181eb01c219ac16080d48e472a4c54c89390b022452390c6c31a651c7602e81bf08051b5e0f5845a8ccb01740c584028cbf2a3426e465d9ab6352a2e7c3f10bae145a25ec90119162cb458e44939996022c638445b856e0b5a12fc2ef04be30a21ecc16107190df645081b285df1f0453d88df0f2e1b7456342c198e232ba133ca7d136225b44d040d5962a33b204dc05d04d20ff406a8ae50d221a4c39287230136208c437826715b61be465d833d10ca2d540fd83ad0192022c55084dd18660c546aa42679372026e134875f01aa1c843448ae515c634e402e85831e16398434986911046177c6868c6d1a2a33ec3938d85191624045968f350e46076466b8e750f82026c06a872515ca2b8c19e86910e46076469d81fb08de2fdc4b5409b9d3a026c572820f900a359a04dc4bd0396328c4f7873b13ba06ec0d981610a86273c4bd809a83971f0419e83050752017c64c8191841e2fb20b1c831192e1f9207ac5911606077206acae504d201741fe81cb01621ca4177875f0f8203d43bb8a7b032214f44a18d370c260b041be865f0ad203544bd8a6912b6305c5a7813d125a1c7206acbed128603540b181f50cba1e7c277845a832303d453d87790ee2072c39582ef04ce25ec0c8895312721f7424987610c7e20945d884b303b6216c50989dd16e230ac24b83d883232b8c13380f507da06422b4ca0712b62bfa22dc6651021099e07a8ae30f8234fc3e0887108b5058e0b1863f18a503d63e081cb01621ca43af82670a7a250c69b856912f61be43d68a69067a24cc1d388cb070e04f412e86c903ae1aa407a8bdb0222323436b80608ad31be45ee426783961cb46c285df18da343468a8cfb12022cb413482ef00ba160c6458d5b0f821f142558e7515c6398419e8f350ad219640a78cf917862c546b18d1d0c2e12c42e78edb1e160174509884907ce30ac71181bb1c1e1cec6978e170c42099a2e7c543139515a657184b712f63984785826905de072c02e85830e5a36142ef8d0d18da345467d8c8b0f8202c4394872b1cea335c69d8e9d100a12f42e781cb0e5202c439585688b9f34c47448e8b13de1cec482809d0376173a36bc3ad13fd099e7408e2b04cd173e5668298897b3c2c50983e7185606ec39d8d30896f2b8c5ee43d98d5213ac56b41cb99ca09a402e83fd15ca072c1ec84bd07da124c0c8c191096d12f60e584bd062a0c5c03544bd8f8221c469f44b7867a15920c8cc0f07d60fb42c88a7b0f82110c69f897b04d21d7c02e8a13105a20ec6418c07143e204c6498191166602cc3548991131a12f2249c97b05de1f7447f87bf0926284c4168c2b0fc9124e17786d71242349222dcae504d234fc36f8c83048a116a0e5c2ef15ca3cd43e28e751a1a33542ef8c6d1a2a33ec66b84db04d21d7c02e89010b0635ac4bd83ed1e161ff474e880503960c1420286671c1e0f7449781fd0c2a06ec0df873b1a6633e45e18b1519da328c7308c1701161e420e5c2ef15ca35ac3fe88051d3a01741f683eb12f60cf43e08f351cea1d7c30c8ad1096e1cbc2498ae507da0fac0e5859103f602b422184dd0cde2df225bc26915ca0cf43e0875f1aba35b41cb44938b9e359467e84a08397071c572859108861cdc160837d09262a7c3c28a9d039612da6b6cae5067a075c2508bdb08fa11e42a18c3115992b46785826900ba160c2ef8c6d1a1a345467d89010f8a335466b84db142620b441d83e70dca30ac50f81bb0316383c599873b19f218543d68bc31cc22c546768ca2900b0fb41f5833d061e05e23fecae51ad60fb44bd826900ba1ff4202838b0726199c49781fd10e613f43df47fd80ba0bbc57287c1067a35ac2c0895312721f744bd83eb07da35d410782690ffa1f7402e8a13105a0f9c372892f0fca35b23fec8570ffa24845a889ca8ffb2b9417782690ebe35743208ad0841f25ec3af8305083a1b9442b8855100a201c3fe8b7f0d520404347820e9aeb1f74177826900ba20c464b849d061e10d43f2840b125e35b63df818903fa304a6b5cae517b9359e18786ec9acb0cf41f583ed0c32170c4a58aa085df33941778ae498e72ca467042ef8ebe0bbc3948d3885df1d7c56d8a050c6a350c76d862f0e5602c432c8d3b1d3a1cb46c28f351e160cf46398e231a1a177c67b8bc3095639d466a8c6d1a2a33ec66b826900ba26e40a68e6105de2b6c50284ef094f129c4e5ca7d09410bbe18982ef0c5e1cac0588adb0cb215a669d8c0e85df383c587856917ba0f841f583ed1dd616441778d5717ee30cc638462f8ebe34e225ec5370e39129e56d862f0922129c2cf867d097a0f7450989ca9ac300ac5114c7395ca2b6c1878481086a2b8c19e8c7315b61204571884f0ebe34e439580b10cb234ea639cd19080e0fac0bc47e59272)) (q (ReplayFast.packedGroup 6 0x1ede572879f95c61e5619e85ba8f0b21c463086df191e199a39ec7e10fba2a8239cc9530fba227239bc85f1a86214a38acadb09da1c5239acc2f13411cb60f68be88e4f29bc116472581ae167a1e8c47d07a11c8e4268b9d10a11c0e32d8702855b1edc42c82ac8e3b0fb468b46d79c1e388c2558ac88d9f385c653452d952614b2348c94b07521f6c4b9466b83ea1b0c38141918ae6029c0c8460b993a182c64d45d19c4616365f285448aff386459b454589562efa29ac407143e25ec656452d926e1d8225fc5450a5a307225ec9511e6a2c02253c2fd188d124e53d855119dd11261878be685a712440fc426795b633dc3e58d06822300d404dc05d17a500d65728035013615cc2c0857d0af23c2c4dc8adb189e36142558c8718da210c67c8cc719a2136c3e28a690f5a0ef44998edb1d3a3cd473a85670df2305c2b48c0f109e0bbc7078e231a1a276c5538bc30a46186c58a8a85165a28542c28621123a2d1c087c9511d2a3a0466e8b291c56385c46b8cbd18e1026e5728035128634dc3e0809b09fa2da429a87ad14d21be44ad83bd15fa24cc12e83a70d52075c5ed8bf4813700d429e875f00ba26e437c895b15b60cf4087809b16aa219406483ad011602b44ff84dd19420b4c0978c051549026e3af80350a7a26e456d810f0df20cf44ad809b0222022c36784dd163e0b52088ca69128634dc29e875f0f22163413382ef0c5a044435442678df207d40fe82668223044436442ef92f20972160cb451a39098649c8c36806b2b945718035067a15e429881fd0ebe0984087826789ba3522130c2c7067a15e4349875f00ba2b6c2778a050c6a350c23784a708c625ec1f583ed195a176c0fc888d0a55043e18b8c5b13da037c27984430b7d00d65728ae3021e076401a80a592f62ada01ac10f1e6a1a2457180351db63c2c19e84ab029a3a7473a8e611dd61d7c13080a501c615cc42787350e7a0dfc6438e231a72361470782c718da19d425e8cfb137d029673080351d3a2b8c19e810f04c21a4441181d91db63c2c3e084ab1cea303c16382ef1c4612fc1f583ed0b22112433a80a51e6a1a242558d0d19aa099c5028cf904ea19aa133cd0d19aa1a24509871d105a1a444118f351ab612ac6568b330f4221942c784f905821c3430340a584ce02940548859055a2ce446987748893383c79a868915c60cf4730875f00ba2b6c67b8c7b1a72281431a8973115e1ce46a184491b0a0c4c3338493161d12fe571810f03b22ada133c591067a1d7c02e857f0cce022c05085a7013234a454181f90c0a04b425f42619e6a076478587c1095618cc4ee89af187a25b41f58a7d19fa32544248267140a2b6c61585d0821f026c3af810f039725dc4bc83bd18f6227c05882d515cd043e0878a0519f222bc4218adb0f8a2b8c01a81cb041e3c2c19e8e9d1cea398413080e30ae63cd462f837f190e361470782c7198e334426d8aa70cea328c332cb2d0dae2a12130c66507da0fac0878a0515b6281c57180350396083c785833d09563a74730805d181e16442ed80a5042e0c4c130808780521b9433686df010e199a130ccf9115e210c13a8cd109b62b6c1308f3505811b5e6868ce68ceb01742c189ee8bb70cf42ed4665821e281456d8ae3067a309c6318315062e1b7c33a84b782c21aec2b2410f806a2b8c0e58cad181e383c291820f1c463b6c19e84ab0dae038c2b98f35190e12dc1f6872318be36142b287c5058e3c2c571833d029a3a747308eeb00ba28645508c1b137a0f141e683ab18e2043c332472381c62b8c56d8c7b0fb625cc2b284488e43118c2378ae28daf32b419e8bdd0cdf0fac1f685da8ccb31b41758b2b19a2210c73a8d0d0b0617844f78b228bb715942bfc591067a1d7c02e861908861cdc0fc8c9f1a6a040425f84f30142304a177c30f03d73464177817883972b8c01a8f0b067a1f042558e9d1cea398404e863313ba26bc79a8d0d19aa15fc4d983eb04ce281456d8cf904ea22bc66884db0396038c62f837f1b0a383c2e882c7154e0c8c4e881630cca34c20e5c9dd1a1a335473080351d3a2b8c19e857f013618cc4d789b307d6099c5028cf9115e09d466884db15b6072c41d8b731045072e2388f351e161f04255875f00ba072c2e8832313a6274467e82c108be3a2c0f588cf0bb519960dd88d08bb70b546608b4e8ba3343466a8cf9115e09d466884db15b6027402e8a1300521c740dd8b2111a20b020e5cc2b1426072a133c9dd16fe1e8463d8d0d19aa027479a87951e161f04255805d04ce284c014871d03762c844688d5b0c0e163c61582c08b1f1d7c390426793ba18cc5b989d313a207d413381fb0cdd15fe4ee809d0f82026c3af805d1092213c21a830f1ace27442bf8a1f05aa2dfc3d08b4e8aff029c40d829885df0fac37641918152327a0b1c05d159901ae0b38b4a806b2b8c3af893900d607643488ae5006a32d44328ab703f60cf41f583ed09ba164404580a116ea15fa035cae315ca0cf4035897b1a9101ae49c816315ca1b7c1c58393062e0c54571875f067a160402e806b17a221cc0c8425f942610d442a41918142022c2e88a170b4d058e5718ae517ba058c509805d0b02026c3928c7b15ca1d7c54089f30b662d3c4e887230d1e2f8a0b1c9390fba01742c0895301362b8c3e0872518f62b943af81630322) (ReplayFast.packedGroup 6 0xbd468c848f08621bb42058a1f12f60fac5ec876f0322116c13085f50d6a1aa44b68b7f08f21e8421183c312d1123e56e8d1905ea2b8c19e8435061e00a45708191143e101c4bd83eb02f2309435a86a912da29f41c5448b858e06ac57a8a1f0566102c20383eb02f2164407a81fb128e26a40c48c2c88472b6c63d8531091d0e2e56e82c700b61f0458f42f581c615cc3e841c38a62122a03bc75515b500a6014807707c22b7426383e9062e0ecc1db4117956e045c25a402980ee383c6388cc91a8a2b7c6698f0b038600a47118add09562f843e28cf9199635343da86150c360e2c6ad8ced04b6358c50a85851cea159c3e086211a1a3b6c6578b1316761b3c4df878d06a224dc4638e7d1cd2397c1e98ab717b611e4086c47d05fd00a67078c711992351456f8cd30386043456e848119f2332c3da86151a9a01dc76d8d6707d63464785814d1dd6159c73a838b1ab633b412d85931ac633646c284391c2e336c68784230386159c73a8e0f18e233246a28adf19a6043456e848119f2332c3da86151a9a0e2c6768cd91ab6358c12d80771ace0fac68c85931b0a10e470b8cdb1a1e188476d87c51e1612740868add071601dc6b3802905e9127672f8d410f1a0d4449b88c71cfa39a42fc868b1a01108e74e84bd1a82269472f438b83862ac401441c380ee2b8c0e18add07a629f423c847d0f820bfe1f583ed09c20cf45fb85650b220b1c26e8ad100aa06f41f3837c85eb0c3c20b83d3061e0fac1f684e1067a11bc5fb859100de137456880570b4a300c27982ff1635090e4ee8ac483872b8c55b40299e160534775810d00ee383c6388cc91a8a2b7c6698c8700522b8c72f82430fc20c5c18783151136388c56e8cf909562b9c6658d850f6a2a9c596861b0dae12c417a83ed09ba31442c88edb1cea159c3e086370f1a12f41a88e9d084e16041c58a63129a21bc4a988c710e62a6473e805d1cd2070c36780ed18fd0bd618a831715c6250c3d68cc30cce0ecc2c884df05ea0b4e04c84af173e1442121c02915c6250c3d68e5f1e1601dc7078c711992351456f8cd315ba1f145738d85154e3b6c0928e2309562f8430d8cf90962332c6a687b5165a1b5c73a85670c6e1e341a88937118e39f473486cf05823402092cd671a3210d41f580f5143e27b4279849a80530cf455b83ed0aca049403b8add156e0fb41f5859107a629f4270833d08de2b441638bf708f211f44b581bd0f820d5402a80290a86058c21f412580ee2b7455b83ed07d616441e984e1067a11bc086830f109e10d41308929082e102c1d18c031636023460984f3031a271a086c28500ef01dc5ac8ae317c22b6a03bcadb17c22b6c659876309de2b8c19e8ab707da01dc071857d0af2090c221856480ef01dc3e08cb315c62adc4bd83d314fa05c474e846f067a0fac1f68d0d1db6398456d87631e1628142c881251296110c61f839b0e7a199c202808d0a3619fc1b280a3021604343d788e104f20eec4828d2a824b388c7078c711992351456f8cd319ee332c3da86150956186c2588caf14fa05347758d4d15b62814277875b024a126c64387a9178e2c0c73a86d7097a18dc54f891d181624dc36788a084872b6c502842282e32b6c3b18a0509de24e42c088dd0fba1d6c655850f02e21aa4318849102ee16a203bc30f15c62adc1f583ed00ee2b32092cadb140a13bc3ad8a0d09361aa43d482d3096501de6598ae3109e0cf455b83eb07da0f4c56d876311ba11e423e8add086a0c3c1e4805b0b2224a416383ab093a09e42058077048604dc092448795c2248c243460385461d8c3014a9d8ae61d8c57b426799ee31c41338a9c95a30f145684b1f992609e2414c8290e052c7621c858c960335146438b00960735145814b0f81e60fc2581cb4515652c066638aff9a9a348a56fccd311390f0e1e18ad187460e82566c3c90b2212d2098c131023d2b2656f81f8926f3bac49b4ab3952a096a2bfc57f1cd12a964c08ab312812a7e09a860b11a1034606885c6953b148c66742af860a0aba450ce6912a239f445049f390ea27ca537c415183127ce53d89f2936326c46654a179626346c67a493794ce053449b44298852104a4f9c7c112a6319a4e5c87519fd26fe2558cdc8e4b02fc39249378c8a24da4d9c7c1187126c6406857a85d7331c40682ea9353160469d49a794fa11824b9c6d7097b18843c6891d097924de2fe8f0305ba22a42fd492d9c4612ac30d48cf86ae191a31bce810c6d22867408e96913b210c26d48258c02136a2fecf350bf917ee79a85fa9013101419484b48e6b145439a429992f60a623ebc00d0fad1ff64d489a68fcb004c68447d390122b8a3dbc07b18dd1c0e2be87028bcb1edc2f244e1883613823dbcccb199919ae44f866a85d70bac595472d8962188a367ce0f0d9d11264af885282232b9422481110d4f316c5f1411188920444353872798b603243e0872d10e20ecc45583731886254c376884a8d4f1124296c72d0d4d112656d89b915c61edc01a84490f7e2b92224cae515b6281431a875d0f6e00d457183ad0192022c19e84490e7a27fc3e086e310a6212c39b885b14221f4c1f583ed09ba304c6198c6b009614b4201859f006e0f0433e8a6113b21c9a3e9cae310e21b7c55b47bf98b60eb4163808b067a1374224873d13fe1f0442586e30f09))) (q (q (ReplayFast.packedGroup 6 0x1a7417540bd817a2b742c080e30fb102f605e8ae481a3274467e89c2817b01dc56e81df017a1f444b1821307a2121c06e83eb068502f6572807715ba2b6c0e1807703be038456e8adb057e0a2410a863505fa00a403b8adb01b234f401a86350ed6254c3e084e9017a28240ba87e10dca1c8c06880d70cb221b20bac7c100521b8c184817485fb1aa41e941c3838600a469e80350ed6254c17e836310ea308c4798b0e86c711bc0e18097014e077c070895300520afc1448209042a1f0425f87e70fd217745298865077a29f4222879702c2223c12883630146241451144bf8052036469e803512a61f044258703097e0ef43fe89ab10fe242a2eec7e90fce219412786e102c2028c693861d03e90f4e3e08ab717b632541e944bf83be03844a980291a7a00d415f8289042a18d43e086e307a700a4165897b060a0cf41d48a1f0e6901de03b8ae085fb29ec34e854b0f3a0baa092cadd151e137206ccadd086a2b940928ae100520bf415f87d901b2037426e84068387223425f4125824a00a42ee412595b60f4c571812480ef2b6c03b865903850f4e0148ae505fa2b745f983d307d60bea1e9c02905fa1bb20e1cadb03860f4a17dc33d05f514d61a885348f8f35043e6878d0f06254473e87c686130b2c205830909b91f1e45387c68a6b191446385348f9f0fb427f47c786da2c9c467848f093a17ec16e475592c2254c3e7442388462b92088c11115b91ce62a78c5c8b8f3b6c2e343ff940a0ffc1ea872589da10022e3ceeb029a171a1e9c3d318b9044608888a28e13159c5d5410d92a61f045d88bcb10ad02f63b589530f8213a405e87250b3e196442980cd021a294a068c9530f82215c068853114a51c063e0857509f61c0439140218042304a244ce2317ca1222214c82b085116e621c85b90cd51bf601486fb883a1b9205ac7630b0224d4274803b093202d417546b983ea13cc01d46b78ec613a45c4803b0d851a464bd86fc8853281435b441580520c1420a84288cd7351c68e461d8b0214c44468c1c8bfb2ad43ea40d19a52213405f80d081b32b840f980d904f917ce6388d0d097a0e1c5828d46822f34346388cf7195e045c56e448989560f9a105c95310ea082c24483a70bae277a2e6ce230afd171e4a8836d0c8a14d624782dd14ce12742fd4511801a1f9225eccc913622b7224ecf031781123e78585fc890b337c31b4453896218da1f3c5850c410d16529834487b7003c3eb43d381061eda1e8c0170e390e1e1568d0d0bc21c3c1c38adc87970d4c49643c3990a24b21c3cb45101a17921a2c5cd03ea07e42a5879c82eb0d140ba430d95922b8a17fc89f09090bae529866a855b0bac56e41c38ed613bc49c81c2805300a4146c1d715c905c65098a1e822f099c10b8a16805300a4572410d8a62171a052c2bf0bed00a60148ce50df600a4052863312f6097408b83e113ba26bc56e8ce5067a25b453e87c102e2108c08641178052339455b8c7119922b7468689b119a222740148ce5067a3a7405286330f8e3b6c04e825d1c1e25ec1f08eeb006a27744d786b914ca29844b68e6114fa045c0148ce51009045e71184ab09661f0453c824302ee3c2c0b0863b13a632544808d21141e18540768e750c3612c408b8c871176178446880d512e5045e3af85f3078614c4411844908a61dcc1ed40a58052339455b802919ca0cf41db825d15ba00d408b828d0052097467280a507da0fac2c882ad0f820d54646811301e62f6c470428d8e7200a4672825d067a0edc08b80a5055a2a841d583ed07d6164425a8add006a1f041aa843f14261d7c29a8a1f08860b1c211850f03f21f6c05d80990a622ee463d84dd182a3162052c02919ca2adc052825d15ba0b1c0148ce5067a0edc01a80e30b021d0403b87c10846202414682ad8052339419e83ed0ac90a3650c8397079a30c41ee805517ee137208bc25d0052339419e80a5061e2a8c211875f15ba06ac163843507a20a341598a1f022e00541f5830c822f0f2450d817916b62494618861d022d0a3621a8534822f040438481f8814b00a4672833d04ba1d7c56e87c1051a0f2c3f083d3156e2f6c4bd80a50c6627740bb8c95084611f450f8c8905fd02960148ce5156e0fac1f680a504ba2b745ed83d307962e6c3ee87e1051a00d43e0875f067a108c23e8387055a0b1c5fb8591022e0bfc26e880911562b6c02a8a1f0c6a1c541f342ad8f8207e421882ad0a6a234c59244318d5207e464a8534879700a456e825d014a0a3401a87c10ebe339419e842307a62adc5ed847d12f60fb41c383cb0c6627740bb8c9505fe159450f8c8887972adc1f6833d0e720f541eb89610aca045a1e1c57316790e1e1f583ed12f62b7419e875f05fe15942c88adb02e201dc1cb84430cb21d6c348889e851b2d64672425d95ba2bd2052c3c31686029456d812589022b72052c3c30f5a00a4534828d16861d7c4a1853d19ca213c05d80a500520f0c29e894316861d7c672884f01760c3c3b087ad0f2221ec43b83870796219412e8add0b662dbc3bd8124851b0f0c3d6802914d22d0c070875f128614f4672833d061e10c44278423082e02ec1468875014b25541d3893301490a3614a839707560a32211c467055711e422f428d85560a3457743c395ba10d41878ae3067a00a42458ae3067a2b7421a830f0052) (ReplayFast.packedGroup 6 0x77c05e81f90d520a643188b7316c2059c17f81e10ba502f601a8d4518e2332c38b825b15c6159c72f814d014e03742b180bd199e2cec2c642fd8fc2132456e42fb80ca077c01487e115ba0afc16b8a6f05d60be6155828685d70f3423e8a8a85570a2c0708aa4850f01940ef8469055509ae56d848118e2332401a8d4519a6227467b8ccb0f6a182c54e8c870bca27946868ab30796302c2e8856703be05340148d3d1db63bac3ed86b7014a02f2122c09701b9085601481cd8fc21f745de41c384b6356c6a28c6d19a61c440e14111822200d20e1ccc719d505d657189310f5a18420a8cae3075a1f4a032c02900ca043656e8305099103765718875126a02e605380a9061901960328adc816b330c1d94021858e075c03786a903f2008467e81c107da2cba037c1d70d5207e45a980d080cb05442b38eeb005236145708035029a31c46648d4519a6129c7118edb0f8201bc53d86131a1a12f43da83c3165a02e419e834b048a397c4338e7515622b6c67b87f9190e1d8c34e8caf0be616e42c6878d0a6a0d4473e86450b9a123c16e85fb093a299c4a88e9d0d2e254c26180b500ca1b0c0fa898711e20e9c5498a9909c62e8c33d80ec81732b840a8806f1562321c6c28c71199200d46a28cd30052129c53d8d0d097a1ed459683c3060a3b6c71185671dd6053412d80b91cbe043401484a70172184c3e0830513e6037401489530d2e21d449a858103ae184c53d87c1060a2b6c35b87630d3a036436181f503f602b428c80990b4225ac26e847108122fac4c9410d817a163421c8387193a326c3058605063210244bd82430b5d037669686fd021a324205cc0dd194a02e2037c0291db62b840a884a70ace3bac6c2803518e233246a28cd3104a356c388825b165a0f2c73a806f03860cf41228e5f0ff205d20e1cd851dd605442b3802915c2129c03781c3190e31c466480351a8a334c4128711165a0f2c16381d704b6356c3e083051db6388c0a681cd00522b842538953006a1a5c43a89351cea31c46648d4519a620943888d85165a0f2c0eb825b1ab61f041828edb0ace1d8c10a89530d2e21d449a858103ae1f042508bdb156e03742eb879712f61adc45b88b316d5085672f87f902ea2fb43e78a8d0dfa0fac2c884dd03fa137c0508c0d013223cc47785190bfa0a64254830c839b303c5508e5f074a0ebc05e858d160210e467b871713f2306c69686fd055a10cc4e28c9d1936182c06886050d51070e6438e7518e2332401a8d4519a620943888b2d07960b1c6ad8029060a3b6c711814d15b633e45f689f90f8a306c2368a8d01ba2c0421984dd1cbe163424480a10f1a2fec29a81391cfa0be434585cc82eb397c6438e230ace361401a814d1a8a33dc580858d0f1a14d473e85cd022e28e2037cc71199200d46a28cd3104a1c440148ae102a2129c6c28b2d0796096c6ad8edb1c46159c775814d039a397c037824515b633dc0e18ae10ec600a434b8935060a08541a4834706960fb460984f3007605d210acc270a15070e66580bd0e2e2c72037cae102a2073472f8c71199200d46a28cd3104a1c4401484a71b0a2cb41e5825b1ab63b6c71185671dd60534135802915c20544253895f0ae60b1c0eb87c1060a24d443a84bb00de054443a84bb15c207340eb80290f823bac1828a9d0d52070c5f68d2d151a1bf426e8cfd07b2273a0e1cae110ea31c466480351a8a334c41287110052129c6c28b2d0796159c72f8e750ff2096c6ad87c11c4633dc66587170872163410a8a39050e361412d8a391ab621d457087630ae625ec0e18a7d093e10a20e1c7c103850a1e1328a7d038501be56d8bed1a5a2a3403786fd09ba1ba414c8b510142058453e824684d702f42c684390e2e343425e424580522fb45468c50839b00a4182833d039a303a10acedb0ace05342e687090a6a2fba0e6c875126a11bc01484a712be1f0425084630d3e29f42eb897b116e22cc45c81cd15b61bf43808b50839b2a745b540dd805203745f6415195c22b8c1228edb15c611bc19e802907520c140a88a7b181e08545f687cf13f234b45468c9707d6284c26e88b10b2207f40e687c1048604340518d60842b00a45718c0f02a22b6c10a8ae3067a00a418283a900be1f04570815115b61a746078a7b04d629ec5718029181e0fac1f6859109261afc05181cd09ba07ec62e426b84d631dc014426b8926208c4388bb10c7a10f2122c02901c6160415740b98f8229ec19e8029060a0ea402f8c0f08de12842318bf7058e124c122897b09ba208c092824303f6097c37180b906890856444888d124201920a8cae308de0cf4014830515c212840eb846314fa25ec1f583ed181e2fdc16380dd05f616440108c1312d62b6c3e0828706aa13cc0fd821511122234490890f12161b0c01685c1020227dc0a880cd158d08567308c71199200d46a28cd3104a1c446c28b2d079639d412d8d5b19ee332c38b84390ba2114c775814d11be028c1fd873b0f1a14d473e85cd1472070e57080351a8a045c643826b02eb2b6c3b18a051982162c2778ae903e900d601a8ae4820f159c76d814d017b3a743968ad51d3a123c16e85fb093a2ed201acce50052303c6728ae515ba00d40ef80bd01c2341415f4035817a2b7457081d7020e00d44a987dd0f8200a43718c2a81bb00a45fb865e81b3)) (q (ReplayFast.packedGroup 6 0x1f740148adb140a24c42408953111e25340eb804100c629f403a87ad15b62e0c03289b70e6e11c4354846112f6145203ac07510420cf4571848112f6314452f86a300ba0ffa03ac40704be216c42e880707aa1d940b6406395ca00a456d804f1042223c19e8ae309020e3c437894d03ae29bc15287c115322a4c3ee8a0512a60e441c486bf0a02028c4768bcd0eb20fcc03186590cb61ce42bb8be3058e2bec175812a80df2b8c3ee889b15b5019631886631a21018e56d899506b5013e2c0864880831e5c5ed857115c500a656e828d022201044b28d8504b635143e280290fc20c1418b838f061e383c73a8e2309562b941db80631dd63b6c238846f029a2b8c72f88750ace1eb4498804f19f222bc669889d154e186c3fc8d0d04ea1ed459686d70f1a14d473e87830f9a19ac21c8bc30e2e321c4d98d5a80532b94264802900ca04442708041075a025460d829f15ca0cf45db846f0942018c601803d01a603dc03a87f280cb01040528064805301040888ae5170e01bc0208ae507a21f044a98ae310ea00a40208ae30f5a21d40378ae50f82254c4bd89fb11e62f8c020868f0fba24c46628bd5081500a63ee8d6710e2309c5f68857109631340ba805d015a00a41de868f0f01029657187ad10ea052c3e08953136e281c50f8c270dca10d44bd899d13ba27ec1d387dd10ad01be020806588e2316c031c111053e2b94031896b09ba02d2031cae501120d240678081044208bc22f404195ca00d6010806480531eb4008801515ca137400b83b304ca29f43ee895310ea101c50987c10a861024503802902ca2be44db402994fa1dd41d3871311d50086026802900820c140ef806f01ba0d2c1a480a5020e2b6c56e8af5057e05ac01a813302c202f401086a90f8229ec30983230c7a0ef42e588290e1500860268add057e0bac06e8347069200a4182833d0696029408381df15ea05ac01a8a6f0d520b5c14987c101c22b6c23d804100de32ec0318c2712f631440688021138a2dcc1e28ad90261018e02680e715ba0afc17580dd068e0d240148305067a0d2c052810703be2bd40b5803514de04cc16b87c101c22b6c23d804100de32ec031897b12f226ec57d889f12822bb44e589530c6201ac40f87450b3902f6509812510e100d60b58eeb009a00d40738add057e077c06e87c11c4635146388cc919a6041c67b8ccb0f6a0384052834b067a01bc44e8029060a096c47984cd0172356c56c871712c22a5434f85d70796321c2128edb017905ae0268add1a7a00a2099c0a5009a1aa40ef8add15ea1f0408380e115b611ec0378041197600a41828133026f07ec4f684f3026e2b6c042862b12f2312c0b889ce826f30440fa4133809a03741a3834903be2b7415f82d70f8200a41828c5110e2150c63482110d5d04c6014830503f61ae44f640e781c2077c084827d01ce2b72084c2bf15b9029608480a515b9042656d810795ce2b72052c06f12860134037856701ba39d419e8e5f03be2bd4240803518e22b9c67b8d0d195e35146648cd319961ed454e8c870be62acc4f2860b09a217443c6889d07961cb40208cbb00520c1435b80a51d3a13242e340dd81c2013406e8029060a0b4456e81df057e0b5c1e6828714de0aaa073c06f15ce311206ec04d01ba0914014830500de038457580411976077c56e8ae715ea0afc2fb8adb05ae1adc53780e712f60be4014830508660f345fc8a1f14fa2b6c4a9887514be1c2a073c04d00520c1453781df057e0b5c22e82cb08d210cc15540dd809a00a4182806f01c22bac0ef82af07522f6c34880c78f8221d456e805f0a021e5c5738af5057e22dc45988b90bee2b6c4618c3b0d5101be026802915c62b740ef82bf05ae0a2c070833d060a2b441d483a1079a08c45378aef0845013e50289b717fa18c4084404d818e2b72020cadd05fa0bec1a5821515c6019401487e1009a037462880e7009e01bc02040dd85f60d1c03281df0052037456d841d051e0d640cf859280df11ec4bd81df0f82257c558869f056e0bd41f78af70d5229e4083806f053205ac52f85cf13fa280c15387730981041e3f08a13103a287c4fa404181ce2b6c14783db008219040d0850c81bb019420a8c35009a0bf417d834906960d1c10a8ae303be00a43f080e10efe0afc3018a9d04f60b5c20387c112be21c4149828b08661a7c0318afb12f22bbc57689110a26294c634803b042213cc4f686ae809b1f840268407005201940ef82bf05ae0a2c14980e101ba1f84026840708660854571806503be0bec1a3834901c21dfc4388c35005229bc15f82d705160a4c5738adb0f820bf41a58e5f124a24444938245107e0e241c0826b00c60ef429986130576131410588f502622bec577813702662d041ef40dd95da315457d406395c601943e08ae715b6297c6488020809b00a43f082fb18a20c1c02683250dc901363ed82fb18a207ec0328ae715b6077c070877f042a2b8c5d0802905f6314418384f300aa019407087e1009a07ec2268edb006a35146388cc919a62b9c67b8ccb0f6a085457181df0efe2b6c2408603057e321c17e8eeb0696397c44e8d5b00c6070c212825b0e2e0f2c0fb821701ba182c1358ccf126a2cec2e8810681bb31c466480351a8a334c44e806515ce33dc66587b515c62b6c24083cb12f6388c3e082bf1dd6) (ReplayFast.packedGroup 6 0x8d611a823b04f10fee3d285d4819b03342cf43f38a8e17bc2f6423f89ca08fa1f7c2630d5213a424c43db822603441c443bf83ba141c35d41a39342068c4cd419984d20adc2d9404795b606ec023819885930ac41648aee87270efc4a28ae2871f25f44bf81f4864f25f432b42d99cca39fa0b4c1691c4d0b162818d5e82d30b64162832702d2377216cc3931c290b1614382c5071e368a143c541050e363213ec8930a6207f434d854f04f90aae042807d05b108a60ff897f0d560aaa0d6c22903590f662ae81ac875f15741d743d39dee3c221dbce871d3506b679e81ac875f3cec0d643599e720d621d2cf3706b10e4e0b48393074a376429f8de8874b15646fb43938aae38120b4c38f02d20e4c6cf85611b5d0e4e2ad8dbc871f3624143cd730bd108ce1198286805300a4013812285770aec56d4245848a2b821c4c2190f1d0b8e10082e287032314571435f86be2b8a1b3c36715c506be0d78adc833b067456d4197832e2b6a1b1c74915c10be6570876305f106560ca8ada86b71f040f041ad835a3d121acc1ad1e850d1657187ad128a2302170c383075a0e7214bc3e505c109fe1ea834503f1093e129824e83e72b8414b827e83e307cc0f881dc835b3d0452d8f3e83532b740dd805107b901ae56e81a900d606b21a2c7a710310d0e37886ef07a90c76431831c863f14dc364431d90d207e218cca5712ea29220aec15d048d089612a81d3028a0892186c247049a019c21b4309920e24240fc4223843e2c3411142ff881e2d3420442fb88b2114412342f995c21964355874a85d72b843bb86a10e9d0b9e4f089e315e10b7e1ea881285b318fc16c41938882064c2de42d994ea068425942bb829e112a155c65909590aa657888fd11d10a9e31581f484f71f04539827a854b07e43d388c8853b290c5c68a48853329c45358af0851b20ec4168812850f2a5c538877b157509ae539826a84fb15bc294427b845e237a135c7c111bd099635686ab03e908be449822e848b1d345c687528007000c0fa422f912207d20c9c11307aa07e40c9880e842b239c5d388e084231eb452b899a841706840b341e58c7e07d20f0ca7310f2237a0e1ca471752290a0d0c983130a07d20cfc34111be29ca094c127025207da0bacb3f0d9105be1288b31049905ae1bf838282d30aa46e5416794e61f044e4400b95b619cc5b186708013002c56780088283002c5618008827f002c56080088267002c55f80088263002c55e800882572ae400541259512002a003c7c9000d04463c5800a81cf1e2400540dd8f0e002a068c56b000d000e2938002819f149400140c38a3e000a056c4d90005029626b80028103134c001407f899e000a000c0030972000203cc48d001101d616f800080e30b64004400582de0012035c169000901a60a08000808304fc000403580fe0002017c079000100a60388004804f01a40024025805e0002011c005004e001a010c005004a001a00fc0050046001a007c005003e001a006cae515ba00d4014806b15b6316c006833d015a0292006c03500d62b6c62d800d07660102006c00d006a00a439f8e5f004236140888d4500d633e44578cd315c6003c6438cc70f6a2cb436b84ab1c1e20945538e230c363a7473a856708a61e344a88639084d003e255800d1c1e00846c281111a8a01ac67c88af19a62094553803500521cfc711861b029a003c0358adb00e9003e1b98ab1022a1c4413a8bd3165a3bac007407580ea0104333400f942a3a740108d851a8a356c12d81d70e2e10e40078e750f9a2b8c72f8c73090a159c3e3406b83ae01ac0068035005202d4007c0350a2200d419e846f001e25aa035c00d062e01ac04080b597c22b8a035c66700e9003601a8029006a00fc1ae8b5f00d60032056c03501920204341876d141630cc36389611ab2030a052c03501922b8c027808180260cf423781e312d50036006803480eb018c01a406b83c60eca020c3ed198500365728add0052003402084dd007d010657280810f82019403a8adb060a2b74502833d15c60d2c0108ae110e210fc02e86a3076604343d6806b0fee1fac3fa804107a2052c4db856d08e202dc23085cb0d52059c4f3406b8f5a1f0456d8ae500422b8442a8807100201040378631136e15b423889a700d5020656e802906b901d65728add060a10743728029001a01943e0843f00ba1a8c26e8bec80cb03243aa400f801e004418b861880c70d24620404f811630ca006c035001a004c0678b4880531f740278ae500522b6c4a9806300ca24c403a81d680cb018c5728029009e2b8c0a883ad08de02543d7836500ca2b94237831707261b1c4b58bdb19720202032c06505ce0c7418f8c650dce02940f28c12814b2f6c35f80a313d6146c4b5406595b628143ee8ae5077601940eb40758f5a28143e0804100de297c4ee863112f633c2037ca0507aa1c942e5406595ca2adc5ed897b1a261402031cae500522b6c3ee804f121e21d40a887af00c60c1437a4063809e2b9443a815115c611bc04a83ad06ca01b43d7802915b6243c50287dd00c625ec1f583ed17021b9c3f9807303ae1284211806508fa04440eb8ae3012a11bc1528a6f053901963c983bb057a0f5401582ed040e0cbc1bd406395ca21d4390404f95ca00a419e806f15ca0e3c410833d15c6013c43787c11532))))) (q (q (q (ReplayFast.packedGroup 6 0x295a019ca05086a0c3c44d83ed07d625ec019876315ee25c4252403380b60f242c88b5b058e046420580a1064200cc26e46f587920c3c21a8d6707d60fb42c8817907320ecc50289ed09e22b645c58bfe894b129452b41278d2a297409345fd940a18ac4bf82108a4b1a8429242b1856217f218cc87906311bc63b1857304891bbe34a85608bc70b1c2f146e988c620345954539908e210419143ef87de098c29c89188d7b0ec45ad45958b2e165433445e388fe057c12344638bc6118c554444b8c76112a2f3c9830b0d049e5228baf1481047e093811e87bf179c17b8aac81f303e41ef419d836e0672327ce230956193a272c94309ca126a060c6bd01811b1e1c18bba8d7f1a8452146bd8f4e1fba341ce810c8a39f434146b991ca2e5447146b190be1e6c05988168d2f075c281453392c214ca1b5ce9306d519a61de88bd03e90cde52b83368ca312c4555869683e307c43344005800a07da2ebca730bad18265ca88668bf339d4329431d819219441cb4227863a089a2adce0f0bf10cde4ba855a844f18241134333938a0cdc199467b814e025c060459d8b3a3bfa069c3b305a1015e069831100ad0e1644583848ce719ec570464d83a619ca2fdc5fb15c504160828ae28337066c56d4425810610922f5c64d0bd51a8e19e8a0a890329ec31f84808bd313ac2f4469f858e145a199c33312191a6e13285608d33074451846978c423a0448e8e9512a2195e7758edb029a195a348c3a70f611936162825b0c991a362ab85988d073a5474889510842236476f8ef31dde3c0c77f85dd915214bc2ee4239990e08e2208cedf11523bbc0d68eff155e1042127c2b1049d19ee344875f0b6519ce0a3889686670ccc4e2427f928609fa338c4eb0d51092659a824888231f0c297835986b21042331ce191c55197e2f38a388bf7295c2fd4287850e17aa32bc64511b21d441b8427f87aa09fa082c7ad14ae0412328c3790765193e327823c8c93027c0fb4625938a092a30ec26301322a0a2eec1ad06b217722b0c8790ac117f612982508bf71eb425744158382030213fc41509d609fa2f7c20703f117a61d388ca8a7f254c29f45dd955e10443e143a5874a10421b8ca8706e108f643e865082d308f45368168858b08f453682c4850f08f4536828683370a6c0dc819a8bb30f543cd45d78f82274a29dc3c90a75175607180e10b65079e0f386b08433086457745d394ae025457145358c5a14d22e7ca45175a153a2dbc9430b6d16767778e910b390e761e480c90739171e48682508b6f139440b45af8296266a2d4c6f70b5116762108ede82d327040b4403594b62922017c02f006a091a2ccca5d10f2290a2c9ca9b111628fa2b8ca5b14b208722b7cae110c22c643e8456b9c6e21ac71c456194ae12fa2aec5d316ce1672060c0c115c5135e10b81f8870b2a6c13284be8183135c1c2408f811e0302186c09f0619156e54d84cc8ab3058422245578d321a6c0fa45558c7e168a2a7c895147d03be56e82b707f9015e1e480570b4a03bc08e454d8afa08fa222c38f0889151e4ee8ae30d5214e41c242f194b6295c1b24071843a01c410f42e385e20b8a2a0c9250fc20e5a29fc9610a770e5407044cf8ace3a42253c95712c20e621b4ca570d5212b42678631094d09b66b7826d1ae10d9e571836716220da229aca59133514ce498888112551096000842487f725dc1fd432791220c9a294c3e50d790e061c08ae2892b1254690452794e62922292ca771489147e1f183e503b9146e43c8a73090d070e53981c2883f107c2db451990f229dc4724513857205ba286c1cf15dd142e68f80371a410c36010801905720c32060c021003e006448680c0833b2b6c0ce8b07033513d6570836316ee13d2094c68d0aa20bca072c0e50ccd030609480c08a070cf4237846489c718c44cd431994e60c6226cc43504f1135e29c81f88237046458b811a89a7052c4cc44cf94ae25d4461419595b610740ca44cd8d4229d4525419580920652111c14504aa088a262ca591495130e56e81af161206c2260c147053e087225fc97514e6292a0bdc975097d024e0498364800702940bd8002897f29cc1178a4a89470eb41a08718832f29d451f4005832a00140cb4153828a054c2d5448381c2038c16a4425871e1aca1ecc93f12922bc21b8c5d9084909be2ec83d882d309bc1b8879902d10b161b8826f05890a1e1b8826f050d0ebe2ec83ae835b17640d6442b92921662166c48308560f3416684a2870316b45c78380890f295c24344bb8d4229dc51f44b98d5225d425942eb95c21a8457082eb0eee2e0c3a444ad92ea1aa44d044a983f21ecc0c744a78f5607e2250c40916ae102a206c41d0819127e56e82b70933057c0d844959a3e1f143408ada891f28ec51789c88187030c05781f4882710bc209448d8f822752214c3d5085207e2243c975148512062a986ea88e311fc232446d94ee1bfa234ceef1dfd118e686854c88c30f5420a445f8a9e07d2184cedf1ddd07a674483091d15079e0f381e903b9030604f80c088bb1eb45038704889b3984734444b8c4a168a222c5a303e911062a881f4886f016434744298f522052213ca05077510961d78555092a0e9439844238096126a20ac813171e2052179c53105e50a965718385074e14ec15243ff928613bc29e876b0b7d) (q (ReplayFast.packedGroup 6 0x2e0dc81bd15de073c00546bd8c6a19da325c2c50c951ad604c85a48ca339143284609895e3a2a2fcc05d0b11014e56e81bb00a517263dc88f711d116b656e81b1161606ca090c8790241169e1c78a59086d165e24d84f3182514ee18b83828a670f141d1839a849314ec0fc42478492091a014ca13005114661fc827889c7108424cc5f91d25111e6598a9b0b2e222c49c883e8673152c4798a7710f2182428c41998d2a1d7c0cc42a787ca101a148c33d17cd08ce5088967046508fe56e842f093107ce3ef823e834b2b8c04b80a7074e21e42d6416989de1d8c2e440c1834a21e41f683eb0dce295c22b845502d207cc43c81690fba03020f9c9bd17e20e541a289610bce02641ad80a301d6169c0fa81dd0bfa2b6c1bc8adc82d30fb422a866702d1069622a81fb09ba2f7c0fd808909b9030622a845707da0fac37381a512f6111c0608adb03e60a441c983ad0bf62de2148c2a7072d03063d68a5713722814271899b018202240a58397043a0a4457082a78672165c35a41a587da0fac373845708aa07740fd88790d7a0fb41f581dd07620e4c37387ad034a0fb41f5853315b906961538811140e102c0d28adc8d7b1ad457087fa8d6b0e5c54d87bd0d3514ce0258c1286730e5c1d08a9b0a650c86051833881830ec419040a195c6250c060407d80fa028230fc7630c3d10362068adc8d63247c56e468f8de22b8233dc0a90cf510de5238ba7148109de13b8ae086230c4421b45e7910a179a341c023003e0712338ca5b14b2174c26046278c4e26ba336c9750cbf296435a452792ea149a327ca7311d10a0e15187630505190e187839c8c3f0a8c4b1410190060f543ff81008bd32b8c04a821b06c21ebc2d743c7878e0e7a29dc63109590dd612081c482071a5452c8a4681ef040c07b405380a60f720e4c66703ba0f8c0e442e5861e14ea171c5f503f1072617282e2837306e40e4800a81272b8c2398375012516de0df84c28b6b152c47045a595c611bc19e8360849f075c127439d875a0e722afca9b111614962928bad0975155634a8a59148515261f682ca8a2b254c53987c111161e5a284ca750d7d13de31a8a591341001e00381a71099132e5f78e96898b296c2378a46805301ac1ee802903ed12be47d890315e1117605181750d921b2c370433992a609aa091c8d502450cd6749842086671a542624257941e2bc212ac25504ad019e56e81f70cda019c261425784ae0ccc19a833903ed055e56e866d03ee055c261445980ba212a206c1b702aa06c2200ca59111612fa1f7cae10eae1dc42d943cf95ba10d41f74381885e10320f7c5ff15ba343468a86e882e7281c108416983de2e1207eca9b171a295c3d6816900b21f841878305062e21e40b989750a3629cc3e0894301fa1e5c474827f070103f63d6897514e6146c43c896101fa1a8c13f84cb07030f541d387ad10f2205c358845d0166284c20783d708aa115c26e89610d4612bc04c84f682e72a6c5c68a5702d2016407e8879061e0c5c18287e10f5a2b7406489750a361f046248a071336268c0a58173135a1aa41c083d5064221541e786b087030ecc22c852881fb23cc43c851b14e61f043cb88e312c21a8c07880fd07010c864a283ad0a1109fe04e89dd0a2a12e202cc16914ae2a6c5c6805915ba21e421a84070641016643c816914ae2b6c54d8b8d0a3628d43e0805910f21eb456d8a071336268c0b9827e80b31024372845507d60fb422b8bf106e61b9c1d6834512c2026421f805d0d1e137402c835a864325ec39f845514e6290a13fc943172616d42f44169971a05a428d423d87c6131a0b4c9430f5a295c51b8bcf146e28b451a8a5715ba2a6c74e8f0b171a2a5c548827f0a921d043a38d8502d210d41878aa308aa101a0b4c573190e3bac63882f7155a1eb476d8adb15ba1f146868cf91c4612ac2c3889f0b6e10042d288af019634545958d531a9e35a42af80ff09b62cb41a9861b029a250c63889dd13b61aa4131898b0a4613ac2de85550a7a0c840b484d11c3208f44b78e2b0a4239d4594861f0ace18845cc86428b4b267409d84b28803250c3d6899b134605cc09d86a907aa13ac20087e10dca059a2a4c94315b616945038b93147a13ac2a445a58b0e193c4a187ad14261b9420787e1060a0c5c26e81fd12b21692327c9431672152427585c104c6175a321ce6b123a1a0a2dbc9430f5a281c5c98671134509fe3d684c9085e0f843f08305081e281c4cd89a302e609fa2d2cb6f097215244ce8859027616dc0fa45498f5a2dbc25c81f90a2b05944ce44f192be152447544a59c1e193a23bca21143a274a126c1d7089e09320cbc6a1032d0fc6539859287df06ec0298402866f0cf42a741699a8a356c12d8168864335146ad825b0cbd0a9e502847680670c3c019412194ae0482152c58b03e904861c78a40814306842aa4033814200cc18c411991020cda050c8830ec62f84600812117c2220c600876315ee257c376897b140a190c52f83a707e2152425240598146169a019c033171a146a01dca5d054900ce18786f515262a645bd8925122624846b3897b07da00cc1c883b3140a07ec02c85a515a613c423b8af30ec60fbc01d82a70a2900ce6b386f5122624945bd8033140a359c1f683eb0dce25ec37a89211226249418783c90d7a1fcc3d68b810a12) (ReplayFast.packedGroup 6 0x21432c862900f902be1618d4501fe354426d40a58aba2b6a03fca13085e082a036c30f144901662be8059045e15e40fa88230f821092030c81310be0f540c988e301e603c42de405980b21d0c6c28741015e1f040368c7105ee17fc06580ff0af215f40d08573190e160474e8e7514e6024432c813d029e2b740f78aad15b633e46a98d4f09b62a14596835300c2314c0b98ae3067a01fc05f84c680ff01b42c08059027a196456d85790afa068453980af0f82053c56e8e7518e23a742b98c870e821d0c6c2809119f20bdc2ff80cb03de354c5568d4f150a2cb407f84db06a60184629817315c60cf405f81a480c32b743e28f0b1a1a388c0d083e11dd6082c2598edb1426276c4ee814d0d3630ac2918e611c1e235c255893b1c2e186c2908e2b09622aac5948e811cd20edc2658e7d123a254432288d91de63c0c45481ad05ba0d642978eff1dde3b7c2108e9113de06dc261815480b32ddc052800b15c621e406186ab00c2295c02c84be80c3030c0058ae3014a1f042bc857d034229cc03f80c300162b8c05287c10b0229cc22b8455089e2864114896115ba1a7c030407f880e284c03f8adc8187002c57188790af215f40d0858703e9002e05280e30f8215e42be800b018618fc0ff833d16da1e541058add1426033c1f584dd0d3a304c382805505da2b6a067c63f0f2a0692061c22f03ea208c212400b8afa030c132857d0af229cc05280e306aa160419e837f16da1e5406181f5072e0eac4a584b5078a0f343e0800b03ea07fc0eb81a107d6113c26e80cf02c2092c56e825304b20b1c02a8c5504f1033e22284b3057a2b72005c697019e11e413481a502c204ec56e8409140e002c20381b310e20cb2067c57d0af229cc05280e306aa16043ca80c303ea075c25a83c5079a1f045bb869708f20ac405287c116ee28dc27a8c5f15b613bc0678871091d0ac646f80a3034a058409d8add08120ac450384d518f10bb60c48402857b262c4c88596834b082c43840cf984e0aea061c7c111221f6c21240a58f8215e42be87e1062e030c51b80cf014a02fc21281f4814b15e42be80c315c6179c0fa80a4819f0cf41d98ae303fe1c2a061c57d0af21f843988ae3067a030c11780be81871f843988ae3117e07d405fc1ff0ac902be1878aa308aa171203cc43f081202cc503849a80db1cd40368a9b00f207fc0718c3315c602962fe871880ff102426381730276150a03cc06d146e1c6c3a087c10e6a29cc03c80c311be1e5c06780a50fc2199c18781a5117e07d4057807f07ae217c42c83d50b96048c0b640a58f8229cc0368a370186237c067879700f22a6c38d8741144e25d407189bd15c60bb41d8873710e202943d18707134612a415e80bf01ae13fc43642bd857a213463a42ed92b61eb441181f50e0e02bc23042bd816e02cc5f6886c814b07d4052807f16be212a061c07900da2a6c51b8a2701c625843518ae3034a0e644a583b112b61eb41a280c309350696513897515c628f43e08a730fc20c143d68707034a0eec38c407980da2a6c38d807912c21a8c5718a0501f901e6503806d15361cd407182bd14e601b451b8a2715ba0fb43e08797140e318417f8c35189205943be8078857b30cc3338ae30182102203cc85703f101b60368073140e32fa039ca0515b501b64ba806d10f215843558587113d01b62c08ae3066602544ba873501c626f461983ad067a1f84182831507da0e6c4ff846f03c616941b285030f5e01b4039807907762e0415e802b05da04241978a2906f628cc2f741a590f207e41d381a501e2238a199cae30e6a038c19981ff0b0230ca199cae315b61f041998891113d0cce4ba873514e6038c19985951866048e04a846f0981047608e8961024513060f184c08e6f11541cb47358692038c04484de8e6321e4452869a8e4b09b44f74723812a1302390c1610985133e16c84ce8e331c6c07e4713885e2722385c5e703e91c260198ae287131da41c4470583f61b9410546cb885e27e2336c87914ee0a72002cadb05d2107400244999cc20b6424c45cb94b225d433681f9172224ca175cae10ae60baa231cadd00b610ec365428d9126149211cc23908c504263e0864e81cb039418787e107aa0f5c084834900261592084c7e1060a0f5457181090166172a084c94305190396072897502121c065718a5710f229cc14e46ff94e61552084c013062e0e0c06d8b6c81cb004c57080e502120a0237ec55311c10a3662b828c8def1f8418783d507ae026a313c9dd0c4d055e011801f001e10bc0ab46bb87da1aea37aca0514bd020e56d808300f628142738c4a82bb11fc0ae44f191e613c2378ccf7050d18263048e888dd325d419946e19ab6358a2f6c55312be17b2069ca8d01a5046e02d83c902351b2e56e815f116908863338372806b02541108bb700690fc64ba83f08b9f29f444a84510b9d14e629c898d16650a1e6a2825b050d1946707893b0ca116ae2d58adc804b147c01283fc8d7f1d9c548842a8ca33b6c71184ab1c5e186c328436194b6174c1b0451987ea1462269c14b09a62eb44cf45ab82b606c40c085aa86df01741fe42199d123a2c1b78219095d12b64ba8b3888eb052c0a3859a82cb2774053809d14e625d425c85d702ca318c256444d8ace113220fc475083d073e744836f1d1506e667b818b19f1))) (q (q (ReplayFast.packedGroup 6 0x684539859880f701ec34a80870bce1d7c02e87c110f229cc0938599130a2bf416380fd128614f41ff8169019204bc08e407b8d2a021c4a18d37010e256c37c800b0ebe21e403d80e30d2103964ba822f0dfd02ae18784b4810f021c09e8ae3010e01ee163833d0af21a4c3e0853100f607f4042875f00ba1304539889312ea05ec098852b152202ac1ea80e7058e0cf402e8a13190605943588c9307d6199c2c8826301c9039e25685d702ce07e4131816109d634a407382790a1227fc12f40ab813a02aa0b2ca1310e21ac4333414f9a2a33ea09eca5914e6224c4ba829c810f1d7c00580870d2a25d45398a59053a224463d80e3148e3c2c44a8f330f8212ac0208e9d1cea3984571805d058e19d476d814f058e31ec54b8a9112ea1a5402e8a13105a20ec64186b11856058425982630256159455080e70afa04f20a7c54302c22d3c0b18173090606fc711837f0b1e383c67c8275115e053c62f889f1b0a18fc1b8414f8ebe120c4f482d4827b1d04222412b9316264459940e792960eb42e140e392ea29cc02e809d014e277425c85d70c762d3c509889f10360b52043c69500161d7c0e580e7140a33e4457884315b61f14571804107ea083c785833d1d3a39d4730808701c615cc1e28c5f06fe321c6c28e0f058e331c66884db154e19d43288664810f04ac1f683eb01ce281456d8a0715c601041fa833d00ba16442ed8217010e276c2eb412b81ce281456d8ae3067a309c63186df099a12da073c04115c60fd402c8cad067a19bc00582c701ba1d7c1bd80e7067a017450988710b121592073c167169e2a0412240e58c32110c2e140dd98f60dea058c67d03f101ce64a840a80831a5454d840080171a54020800b0e5629cc212404184d201741fe800b0e561bbc571804107da25ec3e0800b01621ca4395875f0982115c227817b14b204f40c9814f135e059c095884501ce359433380e50a6e0c7c22e80d104290106039800b17da296457187c101621ca43958a7302f625d40b281ff027a053c4d7854302562114416883b10e2318c0738b330cce1ebc0728c8d075a19fa005cce500ba01cc00580dd12f609a453984c11d3a1f1473a8d0d19aa177c6368d1519f6335c26d875f0f8214647858041142610d42028c950a8627740b081b3036e06fc4f78d3319f22f0c58a8a850856071c3998a9101fa098c6c28e61165a0d4c6b28f330aaa194444a8bba80833c2c02e80730016037413485190f8225ec53984c11d3a1f1473a8d0d19aa177c6368d1519f6335c26d875f04f2301c497806b07ba30ac6498041139206ec0df8e0f13ba2114424883b0e7634cc1938cf917862c545428615035a1ccc07e8d851cc22cb43288f33067a28dc0c7879709d613e456b81f5129607f424c41ad8f8225ec4e4812b04d21d7c6ae85b1020605ec07383eb03f613e40f88c8d0971002e2be85790e5e002a06ec26900ba0ff40398bed1c1e3c2c0a687c104d201745398a591db6130474e87c5095639d46868cd50bbe31b468a8cfb19ae136c3af8eeb02ca14843998d85154e037450984350a86388c0b0861b036606dc0df89ef1a6633e407e8bc31cc22c542588a850c422cb448e8a150c8a2efc7408e9512a223647798f03115206b416e83590a5e3bfc7778edf08423a4473e8e69165238ac70b8d1d1a7e1b8206ece0f1a1a335466b84db0e66361455381c714b2059478589750f8209a402e8a7309823a7473a85df0ebe301c203840f125e01ac1ee84b313921f841878a07031627bc4ec89d7108a20b41938cf901fa2ccc5e18e6113222c545428b2d0ca23ccc51b818f0f2e13e428781f507b214c406e86c88a4301cc4ba826914e610ae3af8d5d0b621904081400b8016169a180ce61177d005600b801506021b1a116c75f15222954215407380e630b4317872b016205ea092c7c1179a293c379822d05ce04942da81f88983160426045098fba1f6c3f0875f1046227c2988aa112960eb42df403b95c621e401d44c195360eda073c0e7098113fe210873b1d2113d674483771d1513663e5852286e3343466a8cd709b62a9c30d84b10c42247448083fd165a3bac50a814d06e1135636886d311bd133e18f86a8899b1f04265c54314e505ee52c817a8983275c4ec826307b21d8221dc15f087609e2254c4f9085112663338aa0891f281457183ad0c6a296404a89b70f5e16921c0c51f070111d60b682de86e319145df837088c318cc4d7442592ea040a201c3591e1614ba1fac09d014e02ae05585ca878b016479943b7911620ca158c97505610ec619e83a917890dc674088db06e10eae6a282c086630cc4210403b80762b8a1c8c3911d390b7e3ad82de86f700040488823064d0d8651489b686671de43394331899e1262193c7a1064d0cbe32485c6865b250c2fd404795b6107402342ff845e149217bcae3110e2f22013c49f004e03ba176c66709910b0e41e882f10310af623a81428563295c43c84cc83db17240fc415d83da057214cca571331050661383f5143d04fe4ee86790b5104ce41186b282632a5c09f81330262050414c86e884ff24ec718425385863542114c3310c9507be053827e834b258437e419392f2189a0b9c4d915b9055e52b836080fb1a9403e413b82ae2b72094c7e3196903fe4ba8508819f224c09440cb9ab6096c30340c38d12) (ReplayFast.packedGroup 6 0x18656d80b515b632cc3b18a0509de0184098c37b01c7162c132845c80c332cc3ca8059029a3bac12d8f0b067a2b6c3b18edb18e233246a28cd319ee332c3da8d4d140a13bc6438bf708be2b745f082c71cc239d426087c11a1a3a742308d8501c21b14299828b052604c476d8f0b04b61e54643845f19662b7473a8d0d09823a742308d8512ea2b6c502869d0f2a1f045398bf7067a2b6c3b184ef01c204d43f083170aca13740a181330296196c2b680e3045e05dc61f8060826b038402c8adb0ec614fc22180e30cb61f7c21041319ab633b436b81351296110c61f873d07360c5c2b283cd09ba05640a186970262052c23c850d0ad904d67118e0f18e233246a28adf19a633dc66587b50c2a12ac30d8adb17c239842588637123a19146a68d6304b62814277875b09361ea41338bc716761b3c7348e7d066a06b43298951094a299c1438f03026a182c19685dc88c333dc6388caf1c46383c6648d4515be334c66587b50c2a12ac30d8adb17c23984258814d1dd62cb405486d70d9e18dc734891d1cfa19140d6833512a2194c53384a51e0628e42ee836b1dbe229c7448e8b008a2a7c482812f0a09117e659830f15ba06ac21a84c1134a0fac203436b9dd6053423443359cfa06b41b5833488bb0af422cc2bb1a4d10ee51c843b042e099a21ec961079210f213fc27f19c5113657089230fb1097e4af889104bd11063568893147d10ee6a28d5b04b610ea054cc7101510b062ba83b68153101448b8d4518e233dc6658d4d15b60b0422080a9025d11163f084c6888335146388cf71996353456d840509b20b0221dca17147110ae6648d4519a633dc66587b51a9a2b6c5818a95025e245c2f2442195b613bc23a441198e2332468689b0880b351467b85e51a390cd65338f03066a1042055ca9b079202aa173cc9d1936148c30682e688032a7c3c643b1861e038453f416982d20c3631b820d06b211343c642b981c20ec2010c2b903a2007c010830d16620cba09eca5702790ffe13184b2874f1a6457040a1874e02821fec97516a10f6e4ba8196878b02a429143af9db608320fdc8a703cf2c9c0a681fa83973b7c0e581bb075e079a1e0c3130f190ef629185e0875f053478141bb829a06ea1d2ce6106b20dc6734880a85cf183c17343599cea18dc73e81ad04190d5e66b871086871a0c39d43338dae1e320d8ccc5036106de53b81b6865b0534468859c864f13f4224431f8db21b6c46f42ef8c462eac10642bd92be117c13d41fb87a607ea0f3c15d03cd0a4609f82dc836b3b7c0da425f8f7611b20e3ce0f038d083e310878d041b24744a8864514ce07ee0ae8f0303cf0b74454813e83970d5c77a41bb91b2191a0dac8d91de906b67418e9683271804303415d9e660eba09fcf33074904ce0e982bc826316b40dd4001800204ca061c19315c102fe6638d56813710ec56e408b865a2b8a043c631027d02160f186ba80fb021403e40838eee15cc0da406d92be10fa017c02f00da1a5428d406d80da1a9c03680870e4e14b4036cadb137200be16380c915c639841d68e7500da356c045807b0106316c3df8f3302ca1a5452c897500823c2c44a84a3086e3a741ae839714162a5c54885411c1e0c544b087c110a6079c371885f10b20f046c28d0d081a06a4386802f0e762a9c0d68651165a32a466b82750eba18d418f40838d2a2b6c31a875d01062b8c1d680c901362b6c247409b82ca0fc40728895072e02fa045cae30136316c0458bf70a3d022e0458ae30186042e1a0816481872b8c04d81fb098d022e57183e10116026c0af806d058e312417684c1002e345c0ae86a30302042c087409b95c6026c19f80c3024b302428f40c395b61d7431a8ae30d2a026c19f808306820cec217806d080e1f8418b8667064e07fc0fa8adb140a18d43ae815f058e141c357820d049605bc27785cf0146166c3a082f281372b8c34a879f15b6281404d83f1141625d445589ad09ed01b657183ad0d1201b40e5855f14ee296406181250186316c57181cb0abe0324217813101862b8c0af8c5b062a083c19f851f077d083e571820f07ca1592107cae303f6030a098c2a70d81049603d81310f8205944ba8a97152222544ff8a0b0e7a214c194885f10b60d0c0d680a7024a152c3ab8771042a1bac1ed81610b6d07ee326856481872b8c0e58adb0eba18d404180c301c907c638a84c2839701b41d682c701160cf44ff873d0f2a01ec3e0843f0dc6072c62d84dd0f09072e1d6833d13fe2b6c3ae86350d3a020c071406d861e0eb403682910abd071e70b8ca71cd1033656d84ed019906ee26181b3142611620dbc55111bd06d627d85f10bd906b6354846107a9032e503840e805f33540654025805e00920c9ca97066505ee64385ea827f18f409f412f8f962794097416999ba1474670416592ea1bfa09ec38f0cd904c653a8424825f135c0e24127871e1842039c0730811047605b80b310d9043e21781b481fb1d7450286bc81cf11e423240e386f6110413d4087813601ee03d85790afa021c071808700f615cc2c0857d0af23c2c4dc8adb189e36142558c8718da210c67c8cc719a2136c3e28a690f5a0ef44998edb1d3a0f1473a85670df2305c2b48c0f109e0bbc7078e231a1a276c5538bc30a46186c58a8a85165a28542c28621123a195c08740e38d2a)) (q (ReplayFast.packedGroup 6 0x3c2c6438d4501521ed470b8b2d19b609fc66c8585017604ac07386cf1cd2011205dc4ab18e2332456e8d0d1362334444e8e0f004e3614553806104ba281407d837b016235143da8b2d19b213bc3b180fd190e33dc65780a91c2e336c2c28be11cc209fc785814d1dd639d474e8d5b04b63b6c05d40459cfa0112095c37b0d3a227c35084ef14e61d8c09687c112ea281408088930a5603fc0db83d5107214e2080c37b12ea28143b184ef189618ac44f810110462124418812b0bad03f6502813081f703ec5f08ae30265002e31a86a106f62b743b184ef019e1b0c07e8245037e002c26181f30ab104ce56e842f058e302411f818b030614a41c1840f07c6147c61040fb95ba09743b181330d2a296431a80dd0a6215e444980cf05e605d405180fa82672f8473080611a1a31c467b8caf1cea332456e89b119a2227470780271b0a2a9c74e8d450f6a2cb466c84b1026609740b1c37b02a728143b180e389de038a099cc870152350403f813317c22b8c072c0e515b904ce3678e69014239f44a8836d1e16044e0228edb039503ee163816e81df1a84146802c81cf39843678e69014201fc4a8836d03cd01167308c71114e02d47448e8b008a2a7c2528241038a2e8a072c3c9061e12d406d80df0a3e1bb205fc78d075d027e7078e170d9e39d40a68168804f2b7407082bf05120a3c12e8add01ce009c5398be10226321c73a8e6118e2332468689b119a228143b184ef19ee04b465780bf150a018412e837b016212ac7118e0f18e2332456e8d0d1362334444e86150c3612c4785814d1dd63a7412d8edb18e233dc6578d45013e1b5c54a842b078a1792058cc2d0f6e039204fcc7100fe0c3410686cf0f1a2a7c4f7868309a1009e56e80e1057e0a24147825d00c22b742178c0901de127c013805d06f62f845718a050ec613bc5fb851f088a1c0c13284c7062a03ec33386af013e07fc0a9814b045e07d444f81f70ada1c5429582170161044e56e837b01c20afc1448a050ec613bc2c5895f04ca1f0415e8d27057605840c381b1036503ee18a80e1057e0a245fb851f0cce1abc0ff8133040608bc3a285250a25039e1d887088117398470b8d41011502ee31b8c71061a08342ad878d14723a247458045153e0dd416240999a82083a045ce2b07490186030808b07e900ee571803b0a7a250c05d408b80c2022c12e8a9b152e28dc51a8a2d152205dc02c817919ca0cf43af8add01f62b741638ce5067a039c2388c49085e132404c82cd047e11ac18a80dd182a30c42d58591073503ee03d87c101f6058c646811301e6238a0b1c163154221c44a589150bad05e622783e107da0fac2c88add19ca0cf4163856506aa110c13589150a2e12ca0bbc25d0116018456e8ce5067a0c3c54d81ea82c70c543f08add058e0f54287879b07ae2d945098c61187e10a42c8871d02b2323c0a581f082730644171408b84ba0184045837b0d2a296463d8893097d040636181f303e903ee0808c63186a1e6a061c6c303ea208c2a640998d2a15e444980cf05e6028c2f1408b80c20fd403080fb04ba2b740b1807b00b20dec34a8a59097e224c76d86ef1cc2388c2558e0f18e2332468689b119a2227406189010c2a186c2588d5b1e16022c19e814d0f823bac2608e9d0f8a04e403080fb04ba2b740b1807b00b20dec34a8a59097e224c76d86ef1cc2388c2558e0f18e2332468689b119a2227406189010c2a186c2588f0b011606643e084c11d3a1f141f683eb0b22202420689ef15ce36140168b2d19f21b5c657865d0d9e39a4050895101322fba09cc0e715ce36140168b2d19f21b5c657807f0cba247436786451cd202844a88a671e0617741b58edf016a129434b8cc309c2159423e8c1b10e204e4036817a818729cc3e0805915ce25d434a875f0b660fbc0618d3f0daa283c4e689d907b21d841ff85c282c701841f0847f0d2e022a09ac7ad1cc100ee5718943007504b656d80a7013a12e45028490824f21641ea812d18f9022e571853d011503ee03080fb0dde2d0a073c46701cd03ee56e8435061e2b8c19e806109162b8c19e8add086a0c3c03082f51a3203ec3768a1f12f60fac5ec876f032209842fa865e81f72b7468c82f515c60cf421a830f00c22b840c88a1f080e25ec1f58179184a197a05ac2d909c502865f781ac80ff39d431b406180fe01841f08add098e0fa421787e1062e0bb406583b303fa16ec5718a570f5a250c2728ae30f5a21e40934099829a3bac5338f030c46229c48e88cf016901fe03080fb00fe0c5c18a8add01420fb426e8c510b22137c04c808a81430c5418b8ae312861eb466186670766164426f8a5705a5022e5718879011501fe07d813500c22b7416380a107da0fac2c8897b15c6250c3d6887914ae115422782f714e6130408281c103de0e540fc896109d62564135849b0fbe145c03f8a1e81432b8c4a18409184e2e4c2758a5715c61eb44ba88790e0e028207dc06109c20cf4237813500b229cc56e84c10f8203ec1f683eb0b2214cc1638bf70aca13746098c1b088612d402a84f3079a27144e3818d02fe1b941be40fb80c20cf456e813509821f0453984e10a060b1c661856508f211f460d8aa1080e21c41d18c3118aa150c4e281630536058445582db036603ec1ca4143851e28aa09ac061050902d62ee8edf06d5) (ReplayFast.packedGroup 6 0x26fc56f8aa719b2343c74e8e611cd205340588add03a607543338c09085e0332058ceeb1db60d6204dc00b03b2146c5718e6115ba002c0458e0f1b0a096c6ad8d4518e2332468689b11a9a358c21c8e1719a61c445968cdb15be2a9c66c8d0f03a60754185843500b60b1c6a080b10f8a026c1e781730566103453981610f821cec2a180b51cd2156c3458caf19f2062c37240b5829a3bac7858e9d1db60bba058ccb315b61d8c27783c90016074c0ea830b01ca04044ba8a730af204b40588acd0676286a04fc37b15b6054a045c1d10017097400584c080d7038425a406194a2280435f402d8f5a00b406f8613027901561398bf70ccd014e5fb815f058e147c60980550312043a016ca570cd9002e7078c711992002c67c8ccb19a2227456d8add0f8a34346578b15150a185474e825d00c200b42b985790afa313c643838f1b0a2cb466c805314ee04f45718e61109e12c4711837b142a227c785808b00c209740058adb005a15e42be805300d5022e77582430556276c29188d7013d01ae09e806b15c5014e12e802d0afa15e4005806106f6099405d8e0f00162b6c56e87c518e233e46658d0d195e09740168c4f1b0a197470b8cc919a22c545428b2d19b6227430a8cd91a1e15cc6ad8c871cea3a74030884f0d9e26fc0298eeb01323c2c73080e71cd239f405a88a70116129205dcae30e320482045ca9f0bd500b612e806101de00b47118e0f18e233240058cf91996334444e8adb15ba1f146868caf162a2a1430a84ab0c3639d412e8061017629dc06a8eeb12ea02641218e610962022c03d8425017e2a5c54886d70c6e033c5098f0b029a2b7473a8e9d058e0442045c02d1c46383c6388cc9001633e46658cd1113a2b6c56e87c51a1a32bc58a8a850c2a12ac30d806104ba035404c8e6109622c0c04c8e0f1c463c2c0a68eeb15ba1f1474e81431b0a0eac76d808a81df026457140df92f6032c27240cf819e29dc4ba82431762175c31f8263104632342ec40d580162b6c035cadd085e0b1c604827317ee01ac2b280cd8a3e101a05fcb2d17ad02ee0168e231c1e31c4664800b19f2332c668889d15b62b743e28d0d195e2c5454286150956186c0308e751d3a09746ad80d5142a161405d805380162b6c56e82c7085e04ec604815f0352014a05dceeb029a3c2c04c8e610dae18dc06680bb15ba01ec78587c1029a3bac1638e751d3a01b450981a9081a1cec05f40bb990e3b6c05d40cd81fa050c6c240bb9cea18dc638808b041a1004114409994e625d452b8879053901ae56e842f067e0e0c28f8c8f081d014e1398bf7065e0e0c0e4402d84ba01844ba870100162b6c0308add061e25d421a8e0f18e2332467c8ccb19a222743e28d0d195e2c5454286151cea3a7412e802d0ebe351458184e119b2016c1d88a731b0a0eac70b8cdb1db6343c02986a101763bac0a6851b1cc2350403f8f0b082e03ba029cd0f15ba3b6c1d88d850f8a39d474e868b08c6156c775814d1e1605a2016cadd086a0c3c7078c711992002c67c8ccb19a2227456d87c51a1a32bc58a8a850c2a39d474e825d00c200b405d8eeb029a29cc06686a10a36398402d83b11b0a091413b8b2d04d21de45488cd900a601ac7858d6702063b6c258873b0131033603080bb14e60534775800b15b62b741878435143e383c6388cc919f2332c668889d0f8a34346578b15150a185473a8e9d01aa0f3c66c83c900b60ec43e081ab058e05cc0358d85159a058439d865d0676150c70b8cdb14363b6c6878621019900b60058adb00c22b741878975086a383c6388cc919f2332c668889d0f8a34346578b15150a185473a8e9d04ba0ec46c28b2d19b20f2402d84b514e63b6c06f86a11e16359c20b802d08163bac20d814d0f82146c73084b102621a8456e805b14e610d413487790e56301c1598437139a06140c08a510c3a15c2098c5d5152e2a440818d4100fe03be121820d01de1e32081c3c9075605941c5889501f7286c48a40ef95ba3a2474581cf13de0ddc03582b5059e2bba06fcadd061e0f2425a80df1db6016c5398435143e1f1473a8e9d1c1e19740d58463079e0b1c70b83831dd610340b98cdb1a1e286c0a687c10e7605843108543019b3c2c106878d058604d46a040bb87920c3c216802c81632814277849b0b821d6c16f87a9107a20d40fc89d313220332016c4b5080e036c06f851e804f1104016400b80c2097401380fb01622b746388cc91a1a26c46c28cd1113a383c553810301760dec34e889f01de2a4454b86a10a36398471184ab0c3612c45398975048605347758e750ec60b1c0998a13001610346a289ef0f6a188459686d7026104ce3e0897509de175c5d88d3f13ae276413186cd048a1704330838907b104c67858e9d022310344f780be82072b7453989751dd6343450287631c1e356c1ab82c7165a336405d8e2309560dec3e08a151e16161407e869514b218d4116807b0206059454b88930d86307c0df80c31a4e058426181b3142633142eb894f13b205f401c8111099d04ae509872081fb3a746a2825b1a9a358c21c809f9db6027a05dcadd058e29cc4ba830f00b60acc3e081730316058437289c8816334346388cf7195e03ec7758e7519922b744d88cd1113a383c0138d85154e281412e876309de3a7403084ab17c20dec07e8e610162)))) (q (q (q (ReplayFast.packedGroup 6 0xb5c301829314de04644388407086625d452b816708a20dec02c805502c22bb431289750f820ce41588c910e8a2e2208cc45502232b740098ae715b628143f0801301f22b8c0708aeb15ba077c57a8ae715b60404086c87914ae19ec1b4410b95c621e452b85470bad040656d837b00b21ada07cc00b039902b644c86ad147d02a60178000810725d4262407f9786351a03bce2300ed01ee60987ad084501de707861b020101262e8804880832b6c274811d10da035c1eb40138016043456e800b060a2b8402087c114e6016443c8a5712ea01dc54680e502ce175c0b089dd010a0ecc03d83eb08ae13742c8807f03fa2bac08c82b10c7e303c0098a970cf610541bd8961087a020c0fa84d516ba02b4122407b97da002a03bcae1008225d452b805914e62b6c3b1837b105601dc30982430d862e2419c81f880ef2b840208a5706f601544ba887914e61f04005830503ae0b1c03b845508a229bc20482cb10e21064219816702c2145c17d824b049e078435c825904aa27144b088f5130203e4576407780020534775800b060a2b840208adb00b200cc1bd8edb14ae015474e856718e233246a28cd319ee332c6c287b50786303c72f8b2d1c4601dc6ad8b010b1a1cb448e8645190e096c4ba8aa112961adc6868e7500f602a203fc44f022101de43c87c114e613c44ba8a9d06d21aa450486e50bad015622383848083002c5718c0f09822b82000ccb30082026457180410002002c1d483051542042a020cce50016303c000c00115ba0104181400180ee111c44587c100aa25d4000855680ef002c03b8add1a7a01044b1821307a204cc47f807f142604c2099c00b03be258c10482b71a7a254c445897504d6028c128824d02c20b2c509816682630b2c1f5844c81cf163432a8bbe80931e3432289510162299c073400580920012093c88b024d04063e684ab0ff21b5c3c68100825b253c2e44127912a1db2017c02f15b904965e1866a80db1f0403684fd057900be01788a2819b00ac0d24045819a011202aca5900a9048643c864e804b057c1fb80248227067c1bf407f86f6111c0f2807e82230e3426e410f9312263c2cf410381ca2b6a080c9510f06040207dc4531cfa1e3448e88a7118e06d40a680fa820339f4453836d020103ee46780fa82032c9c1e980b105ba04fc07ec14d093903ee05880e7893a0a42072c00b0df5036e4a880d594ce1272054ce5f1db6173473e81ad12a2299c24e80a905ba100c77f8309114e1bd40f440d38f1a02842b380d48027004c06d80d281bf388c06ec663095631ca06ace610f05033e73a8484819b23dc28540bf87720a8420f40bb95ba31b40a740b59c32336a058cf0b02b902a6785826e8137161431b407990ae1f8403c409189ea0862016c09b005900060488000802b004400a409b855a1c3a045c1611901020e476894f127a089a03dcc7119ee32bc6ad8d450875014e1bd82a480431074250401980320082022c50b11f22f1a01dc89511160dfa013ca7b0485002e00583f5004d002e0138cb30ebe29cc01d800b03ae011201dcae300761e442f3857900b2068434640459db632cc0138add00a601ec775804502ca224c06e87c514e6109454b8895013239847858975029a130474e8c71199234344d88cd1113a1f042558e230016383c0e881d503a636143338aa70c3612c40458083190e026c67c8caf162a2a1405f86d706b239a436788d7193a326c30586050861026e65984c11542252c030897506f6009c00581d90c6a281436184f70186168c48a89ab11562862041c0450f82009c659875f0ae6049c224806d02e2020a045ccb300c225d453984c10f82009c20388710652274c50d8a191229014e56e80271966059444980dd0016014a041c02714b232cc2b9827d104618b429a81a30fda04e203fc44704150116022800b03ad01564ba81c2808b2b74013800b03a22b840308435061e05945398895084a2a5c3768aa3004e0f2407d838a805b0eac3e28404804f32cc013800b03b20fc40eb40278016075c05884ab1c4631c46648d4515be383c0458d85154e186c6698cb315ba34344d887b5165a28542c2802d0132398436b807f01363c2c77580a90f8a353474e80451966002c0ec837b0116026c53b802d12ea1a7444f8027152e1d8c054806103aa08ec0e981330cce284c372818b0985011667c8caf07561b3c73480a112a20db40228a7712ea090c7858eeb01060c4c0fd8bee808b321c022402d99662b7421780a90136002c0168ae300a7074c02a8052815302c47118c7119923514707808b1b0a334c6598add1a1a26c43da8b2d142a2b6c67b8be1195e3c2c73085450176002c0548317062a141a054ccb301622b74045809b15b612ac7118c711992351456f8e0f1b0a2a9c30d8cd31a1a26c43da8b2d142a16145f08e6119ee32bc2a2807f06f63c2c74e80b5190e02a43678e69014225441b68e751cfa044a05dceeb013e321c05480459cc202c43678e690956388c6388cc91a8a2b7c707808b1b0a2a9c30d8cd315ba26c43da8b2d142a161474e8e75008a039a05ac42f0eee1a3c361840703fa0492058c09b00162b7421a805b0469014e263823d00a6128204dc00b03b2146c56e800b1e16022c6c28c71199235146698711165a096c6ad8d0d136235346b184391c1e385c66d809b0d9e) (ReplayFast.packedGroup 6 0x46a28a7318e234341c387c1193a326c30586050d5201cc20e8c7115b633dc65785f2818303846c240bd894a0cc205cc7f908a61cec6a0826d087102c67118e0f09561f34042402d836a06ec07e802c815f343405d8adb19f22b7468687c5024902b66578d4680ff39d403f409b95b605240ce40938f1a022676d895106a201267758edb029a0122042cc7301a501fe1f3809b0ace0c0203dce2301be198c069407180be3a72033ce611cea114a02ccd5b15fd013656d829f028e0652025c04d013232ca01ec91d007901263228048807b191401e404981aa00b201ec0db005b021401780b08053031401e4025804a2b72011c1d108b5007e54d80ac8027351402c400f801e0d1c0708ae1067603ba007cadd00260cf401480e10192013c0a68001001631c40098e75067a01fc1c8889515c2361404c8e611db626cc14b8eeb01fe293452d83db15222a5c6a28d0d097a1ed4596897514ee321c12181ab07860124007801f00461a0c0a2802d0a4603b45078b38805b34342f0802d0ba2114c48e864501620b74025849d14ce25443c680a11d12073c27a85cd069e2e9410e8071043e33dc1508c5500cd01264f785630ff2178448e802d009100a63b78ae10d4201ea009c01315c6026457080e0802700a400980c8810b012c16e407f80fe00a41a3801303c61b9a03fc1d903a601ee44a8a77090e2b8c19d859080f3076444a848715c60cec283406f92c2246c1cc406b9a1a02a405740639a1a02a46a28252809f00046a28c711992334a025c13f005d01064d98c871a1a331c03f4031915e334c38887b5136608e2002cadb008e0012017c02f009e2b6c0358031009a2b740318a5712ea1eb45028409062e0c542d786ae805f2b7403c8a0700be0134064802f007e2d22017c031009a013c56d805f12ea00bc43c807b021223bc53987c10f2e0d6c031866700522b841bd8a570f5a012c1a38aa112960d1424d80eb09da139c3618c17008207e2025c0310f5a01340278adb00de25d403d835b01461f0453980630cce0b1c035887910e2304c0b383fd0096058436e842705f603e203dc04d00be03240318667006225843aa822107320d1c4a5807a80f3013c56d803112ea2b741e8814b0111013e026804f00f202146208666810b02140ac8adc80f30c5c03583b319862b72027c04f00d700c4060804c809f013c56e804d00be032403787c100621eb4017887912ea330c1bc831d10e20ecc1da894b0bae0dcc082896100f21aa2027c031009a03042e2402f809a017c19e802f075a00c443c89ff0212032455088ad009e1f84091806b15b500be017804c8063024c56d804d15c60cf4054803081272b74026805f15c60cf40a887af14e60eb44ba87c113fe03241ae8aa1009e1f841e88a050776052c2698b8106c2063a046c6590cb60af2037c06f15b90226502821080df01bc18a84c880df0134037879515c6075c21783e10a52052c0658975042101be37382ed009a02241a484de80d71eb450287c100d601bc4ee8631053101ae3cb8a7280bf1304659403d807a03dc3f8403181920a7c5718031075a32da02ac0c9008500c657183ad00610136014801280830994225401995ba259456e82bf008200640708281153501063e0871f15b6002c00c8add1a42347c340868713ca0c14539805f15ba0afc014800b060a1c7c56d8add0032013402a80f301e2246445180e1129602641cb8ae3112a010202acadd0052002c18287c11146038404c805515c5017e5e386a900e628241b48ae3057e038453983050f820a041aa803b15222a5c2e482a880ab0d54089404d8e8e03a4140401995ba25940268ae300320d0400583050752222c55040198016013457187c515b627946908d1f0cfa00a4182852714e625d45288a4d114603840cb87c106aa0104084818f025e011400c8a78809b00a418c404194e61f0428a879712c201aa014c04d00160c14020834900be2b7415f808d00521aa402a8161017a25d42eb4029809a01043e080e100be0d2c19e802900160c1447980b915b22584090408d809a2b7469e800a80ab017c02686a903be2b7457a87c1020e038456d847b0052015465d800b060a04dc02680410f82002c1828c5110e2132a02fcadd0052250c026802903be2bd457381008083013402a80291976077c005830501c22bac04682e505a22b744b08ae715ea0afc56d828300be1adc3a1804080bf013456e8ae715b6002c070830500be00a4575810d009a002c070830500be00a45758a07184e0504372897b02150236026802900aa077c56e895315ea0afc2fb881f1535017e026800b060a00a40708aeb03be0abc1d48a7312ea031a014c04d03be002c182805501c22b8c19e82af05720ea41188a7312ea1f045688add00be0e845738af5057e0f3456d82d7051613245378aef01260234487850111be0ddc051836717f60ba41fd80271366124c06c8cff00ba00a2046c04d00162b8c15c8add01c20cf418283a9055e132402f87c112ea29cc02a8111009a002c5718add060a077c57a80e1055e2b9c56d8763057e17dc19e83a900be1f045398a130dca21c42a483eb011a13cc18d86b50b7d02365718c13011a1684445411190ae2d4444540f98e7a0e4c24d40599a8e2aca02acadd05fa044407c8ae30026077c00587e101c21dfc57382bf15b6)) (q (ReplayFast.packedGroup 6 0x6dc00e40158032012456e88a31cea3a7400a8001001225d453986590cb608bc06f8a51149a356c00f8a97012212ac011401f95ba228c000800912ea29cc07e801d86f61b0a00ccadd0f82228c000800912ea29cc32c865b045e007c334401595ba228c00080090cb2196c117809915c6002c182842f052e0b2c1f183f707f216441aa826b0146005407882c7048d005656e800b060a228c04c8ae3052e10bc16583e30b2212840b58325060d00060058add1146026457183a9060a2b6c20e805f151a2a841c1800107ca104a000c01900022b7445180991a8a013c4128c711a1a12f43da803b15b62acc1a9805f009224b47308c8700160c1407289750bae277453984ad0a4631fc2e8806715c60ea4550841d151a0e0c0a3819b1cea138403889f901121e340e784f518a900260058add1146026457183a9060a1f044ba8a730ec6012c02f8e9d1542225406f806d001e03bc1aa8a970f2e0024005830515ba228c04c8ae30752017c550889514e61f043b1806d001e0d543cb897501de2a5c06f8a51149a005419f842f02820a5c01082cb182607741fc84f313ee00740d7816d0d0a07b401b4009801210740728073192226244c784e90cee02dc06b884c801329cc56e88a312ea037c5288a4d0212011473a876319ee02d40008d45009e20946388d0d097a1ed401d8ab306a624b400c8add114602647308c870012076c076860918161fe404540b5816a29cc56e87c10f2e228c4ba80df14a2293401b8039097204ac5a840b589de21b2045c5d1012501b656e88a312ea29cc005830501322b8c1d4805f1542225406f8a51149a0cfc73a8e9d0096356c05a80011a8a013c4128c711a1a12f43da803b04b62a541a98add1146012c49682c70132017c73a8e9d1cc21ab4355806d16761744033837b0186099402e84f906de022c04489dd078102d606a8a97012212ac011842f1812147c16540918032000456e88a312ea29cc005830501322b8c1d48aa1112a037c52887c11a1a321c6a28c71022e10743e280731626277417385e0804700046a2804f104a31c468684bd0f6a00ec12d8a9506a624b4711801915ba228c04c8e61190e2cec2e88be500ce02243c6807b1d162a7c51c804500463612036c01900022b744518b8d1ab6002c18287c11a1a321c6a28a7318e2045c20e80c70f8a03940398b13095a27741de404b95ba228c4ba8a7300920364025820100c3111c132404b91162b7400c81ab079203d42c883210aed01260d58add11460264571800b060a03fa012c371016a039c0504023936a1bc200cc02312ea29cc00c80fd00160c1402480db15c60b041bd806d004601241608e9d00320184119800b060a00046a2804f104a012c388803b04b62a541a9892d01b6398456e80c101c210e42e880670122008c4ba8a73003203f42b9802481232b6c36580fb011101b61bf80d50d56014c081806c804b0be4029401980023514027882500961c4401d825b152a0d4c024892d0046036c7308d0d15ba002c6388ae11b0e258c00c81d108720a3c17a87d10ba233dc182802500ce32bc34585cd014202241db8e9c80930244570804881230dec56e800b192e2b6c30f858b04ca041a011c023171a32ca024cadd03a22bd2011cadd0046228a012c04b15ba0adc01284c68047012456e8023051e2b6c15181068093032c7308ae315ba00046a2804f104a012c388803b04b62a541a98d5b14e6002c6388ae11b0a0c1454d8a91152e10e474e861701c625440248ae100162b7464b8adb020a2b740058c9715b6187c57086590c56340a024c5d10f82024456e8e9d019600046a2804f104a012c388803b04b62a541a984390c2e39842e880670c72002c18280bf0d96012205fcadd0c3e041a048cadb07be107405f8c1b13f228e403984330b9a275c0488e750201041e2778a0508b204161bd858b0579040676d802e81c736145708a971522002c1828add01f62b6c30f8a0506f6038a07fc015159903ee025825b007610e47308ae315ba013c3888a9512ea002c05f8c9718361b2c4fc85d1142610cc2eb89d701222eca017c02f01f501e60178078803f00bc00f4077805e01da04cc02f013103f6017844081f300bc07f40f7805e0bfa079c02f07e103c6017855e81df00bc25d40eb805e1492074c02f086d037e017829c81b700bc18c40d9805e164a06ac02f0a9d032e017851a818b00bc24340ad805e28fa025c00b015a012c57183a912be154c3e0819f060a2a82056c88b1365022e3e0897514e6175c04589cc807700bc0628c87000235140058c71060a035401780c50002351463880cb19ee332c38b8d5b015a00646a38caf1a16228c01d80ee815b00bc0628c870002351463880cb19ee332c38b8d5b0aa6002c18280ad15c202642af8ae30f820ea4550800f00de067a06accf900be332c38b8d5b074e026457183a91542034e44a89b2819702b40628c870002351406987171ab626d41d38573171a1d8c34e877705aa196c12f82bc815b03140008d45019602b467c80d5190e356c4da82ea81ab034c38b40ad819600046a28c7119962b7468687c50159034e2088adc819700bc18c8ae3018a321c0008d4518e22b6c67b8ccb0e2e356c175803b990e002c18283a901c21f04253803b08d9031e017800b151a0c64571830517ee0e02062c00b060a) (ReplayFast.packedGroup 6 0xa5404c8a1f0bd211cc0de8c1b05920dcc19583dc803300041d68a5b00320e0c0ee807502ad00c605080991cc215fa00ac1630152007400080c901322b8c5398643112a02ac18783c915ba06ac02d82c7023610d4170827900ae08ac11b8034800701bc571806d15c21a8453b897500060074000830f01920e74055833680070074000897500de2b8c1d68e6100da2b843508d8514ee02a46a28095000603245fb87c1002a0a7c0088029006200f40ff81d304e61c8c3388243010603e41ea80af112a08bc6438541064d00c600e800100d20eb406480a9053e02540218e7517ee3514008803d19f222bc6698825005209cc02682251dd6383c39d84ab04ea2a9c01f401595c202a46a28d8514ee2b6c67b869d0cb62e0c07b8add1a1a01ac1178a91152e03e44d98031149a321c596801517860f2c0248bc7025a142a024c66b1a8e00cc0058049009602cc05b810e80972b741638ae1152e2a4434e87c112ea3a2c0248045013a351c4f7800b02aa01746418bd3064500fe65880768053007400080c900220eb433381dd005212d201ec0010d3a196c56e822f18b603e40ee85070ce100ce73a87f90ba200be034801d1cea3b6c3c6802f0112012c0e340159a1a02ea003ca770f82154c0114003800202a40378ae300da2b8400181ff0d3a01f456d814b0436296c07c8895001d000e0018b97142625d40378e6115c601b453b8007002e0054000801d00de2b8c5fb80c9181200cc0368ae1181201bc571800700062e5c5078a1115ba00fc3d7803d00020eb4528815700be2254042864f0dee021c257403d92ea1a84074837b140a1ea4124803d00a900fe0018b97000e01bc00b8add12ea00fc020c01d00962b8a01fc37b140a208c0fa8b810776139c214403395b609cc010c6670d81005612180150042000400e8add007e0c140378ae310460f541eb805d0d621b1a010c37b140a208c1ea81f507ae139c2544015800201a40648e7515ba0b1c03180a9012a35141d68d8515b609d414f8043185610341e187b50e762cb43fc8014801f000400e83ad0aca2a82003c003141e2844509806f15c625d40368ae114ee001c4138e39141e28440318d0d15ba2b8c7308ae100fe0004102809d015235147118975029a0eb457086a11b0a29dc4af894f13fe321c44a800f066e02ec07c8a9107861ed4526803300ca2bc459681d30ce2383c24a8cf700820082003c00700022b744ba8ae3075a2b843508a7702be253c4ff82c717ee302444a833b066e147c07c8a91077e1abc526823f15b6052c57886810eca0292003c243097207e40b082170002258456e80a9075a257c4ff8895001e0b1c07c811f14b622ec01981f703a6088a001c01d000225d40378ae3075a01b457086a114ee1f04001806f15c601b45708007013a01fc37b8001003a2b741d68c09010a2a82003c00115ba057c21787c112ea0eb453b86a9091a18fc36e863d004607e4015821717ee3024047851f000e27fc19d83830d5e05140394007834e1f0413d800701022152001cbb11596175c31f86dd0046032400189ff119a0cdc07c804f1312263401980650fc20eec0e9867115b5000e00083ad10ae067c2a080ad00060d8a042c42f054e0e0a03fc00112ea0eb43508a7713fe0cec19f8337181207745e981ff04e6017402a8ada80e722ec0fb406f90f201ba038ca130e2501be0368ae10d4229dc062406d80020182034ce9d003b000400e8ae100c3259456e403592ea00d202fc00114b6174c52b835e809f2584037800f073d009e36b8e230956186c13888d10872071c080401f92a239f400f4017912606da005c00115c2007406480ab015235146c28c6d19a6343405d83c315ba02547118a97152239d41d68e9d1db60264730800b0096383c36b84ab00aa005c02487cd00bd002e0008ae1019202647308975029a02ac0548d451b0a31b466980bb07861f0404a8e231cea0eb4013800b012e08142b580211c1e0f541828755009d017e3c1802e80ab000404b809d003a2b74025842f019202ac3e08a97075a28141ea80550fc21bdc42883bb129e27fc0198a0f112a0f940ad80f9081e130c526899703161d9438a405580021f041d6806f009d012e000804a809f0f5c09381b7104500867758edb1cea2b8400e8e9d1b0a285405c8bbf004202243e6878d0e4a10e201dc00115c2007406480991cc23b6c05580a91a8a36146368cd31a1a02ec1e18add012a388c54b8a911cea0eb474e84ab06f6281401d803d002e1744024802f0f061f34707804b860a00fc14b86c6809325d43e08a771d123a2c18988fb1206277431e808704ae275201ec00115ba10bc06487c109f202dc059822f03ea03e40db8065106e00cc21383e502b6265c20784c3031615b201dc00115c2026473089750f8239d4013800b09f208bc0fa80f9036e01944228837084e263423b400b815235146c28c6d19a602ec1e18ae1003a3a7400b83130016022a019c001075a27fc29d83548047000447188e1112a27fa00bc0010176361421c85b904e22f0c67b829f00a900460008011002e0c5436040219cea01fc042803c803f229c016401d81e604a40304019800201a4391401586660222005c7f9091200cc730400999d21a2a000c00b15ba228c04c8ae307520c143e080010012196432d822f00322a8400a800f06aa))) (q (q (ReplayFast.packedGroup 5 0x321c00189651b0a003c5968adb053e1f1476d84ab1a1a001a002c00112ca3614001800f165a0012007c0630e21001601f804904b601a400e800112ca36140018d5b032627c430b8e610b1a019c02a8ae3012a0eb4002829f001e012c008c001003a2b8c002837b00aa162c15e8bf718b607fc010400f97ee010c62d800f011209cc5e98667022a0b82007c03f002a39842c68be51cea02c43c6809b0e75001e01f825b0002012400a806912ca36140018d5b032627c430b8e610b1a019c48e8be51cea33e45e1868b0b9a01ec0128e7d12a2026c02384ff00590016025809e800700040018d8500c1000e002871f0096001456d800715222a5c0008ae314ee0eb40018d211a3e1a0434387cb13ca125c67980448007000c3e08022800f013444a87cb13ca000402586a114ee2b8c04a83ad0f82000c041802300560d92002c00500222b8c0038cf915ba00a40ff8cc312f6005c00740118096000467b8adb15ba34344b28bc3190e1ddc347825f0119001e00e8001009601545718add1a1a2f0c6438c5b12be004401485070ce2001c07c400b802a0124025803f00d2018c56e8edb1cc21ed41e1866b165a2f942c6803100ce010448e802480071b642a58002800b25d40058017000a012c34e8975001d00160008049002a2b8c1d680550f820a7c04a804319f222bc6698a7715ba09d416387b5190a0f0c3358d47165a004c000801500d239d457187c1006a0a7c1d68e61012e081c2a58215120a0d9c00280268027000c36a8071081a1cec00a8e6100662b8a005c049015200040258cf7115e334c56d869d12ea1a8453b8ae3075a2b7468689650af61ed46a3801300a6321c00789ff066e00ec00540078002012c3508ae3075a1ddc0038573000603441f9848109fa08ba01ac89500ad005e025800112ea29dc57183ad13fe225419f803501be0c5c33380790ce1003e3e0801700ae2254000804b0ec62b74163896514ee015457183ad112208bc361889f04ee09142a086d5001e1c0c03885f880af29dc3cb831f0005014e000801d00961a743e08a7700aa2b8c04a83ad0eee034c001839b014e025c06682f100a6224c07c405580020322012c03f002a01a433185cd004a254405e802c809f1e341a1868a809b012c075402980020a7c04a8bf70051012e0008ae103a215bc56e40498152351201fc0151c4500f644a838300f219c406f403180d2037433180cf0062022200ac01515b900d600e804f01d500660008e890e760d341114015800200644b28ae1002a2b6a00cc01915c60264181401992ea000400e830f075a0c44288843501520c0c2038a730032037c44a83c709c2) (ReplayFast.packedGroup 4 0xb1c0018d5b032625946c2800f165a0f2c730858d00ce39d40038a13002600fc0248001002a096c0038a130006356c0c989651b0a003c59683cb1cc216340338005058e2b8c5fb8c87181208fc28f840f0372002c341873b005d002e0248d0d178602ec0018d850d16002a009c0890f1a1cec341840d0011001e01f8001002a012412d80690096000c6ad819312ca36140078b2d079639842c680671db624740038975095600146438a730f822f940098cf70032225406f8a51149a005c00080150092096c03482c70006356c0c989651b0a003c59683cb00ce39d400e895d129e00e401b88d1047e024a00ec015087e017405b8bd307f9005e69080170011006600a825b003a0004034804b007e01240098cf7000a321c0018d5b032625946c2800f165a0f2c730858d00ce2f9473a805515c60eb41cd88ab00ba34345e98bc30112013c0184017809202a400a806914e639d40018e6115c634346048bc3070601e434580190b9a01ec00f4009802a096c025803f0092321c67b8d850006003c5968be51ab6064c1e580090061004e01f804904b6000400a82c70006356c0c989651b0a003c59683cb1cc216340338c5b0026012c000897514e600f45714013803a00040348e7500aa2b8c1d6839b115601742c18bd30e76024a003c001000a)) (q (ReplayFast.packedGroup 1 0x25946c2800500b2343413a80bb190e0042002c001000a259402a8ae3012a0eb4003801b00a22f4c004829f0085001e01f8001002a012412d8069000a) (ReplayFast.packedGroup 0 0x180020264025400195ba0124000804b0006))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 6, ReplayFast.get4 done.1 0] = [0x404a00080a0000000400020000000040008100840000000a0040080000000, 0x804a00080a0000000400020000000040008100840000000a0040080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x404a00080a0000000400020000000040008100840000000a0040080000000, 0x804a00080a0000000400020000000040008100840000000a0040080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 6
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404a00080a0000000400020000000040008100840000000a0040080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x404a00080a0000000400020000000040008100840000000a0040080000000 (by simp)
  refine peel_all [31, 42, 53, 55, 86, 91, 100, 107, 122, 157, 174, 205, 207, 215, 229, 231, 234, 242] 0x404a00080a0000000400020000000040008100840000000a0040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j17.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00080a0000000400020000000040008100840000000a0040080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x804a00080a0000000400020000000040008100840000000a0040080000000 (by simp)
  refine peel_all [31, 42, 53, 55, 86, 91, 100, 107, 122, 157, 174, 205, 207, 215, 229, 231, 234, 243] 0x804a00080a0000000400020000000040008100840000000a0040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
