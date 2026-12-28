import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14e8ec)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c6588f)) (.fork (leaf 0xee1d439853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d22a452889) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da39452865)) (.fork (leaf 0x1ba2f45089d) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x184f022aa)) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c48851)) (.fork (leaf 0x1ea1d439835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba334658c5)) (.fork (leaf 0x1da1b43284d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19623445883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 53 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 60 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e72a2)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619431823) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xcd593242))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c4748b1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b435865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c53867)) (.fork (leaf 0x1822844e899) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0x129822))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2bb)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635469893)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622b448831) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744680d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(start h 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150870)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1cc29833) (leaf 0x120890))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1da2b45282d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x2023e4748b9)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1578fe)) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1bc34867) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d639c71863)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x10e1d1)) (.fork (leaf 0xf21dc33837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c457831) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc2782f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x4e01c)) (.fork (leaf 0x1822e45a8a9) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17def42a6)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda19431825) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x116a2b)) (.fork (leaf 0x16e2644b893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c63897)) (.fork (leaf 0x18628c41803) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1151c5)) (.fork (leaf 0xd219c32849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3a472865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x109151) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762d459833) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b634c6585b)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x18620c21803)) (.fork (leaf 0x17e2ec5983b) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f8ee)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842f851) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a625449883) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61d439853) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b435863) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235462855)) (.fork (leaf 0xf61cc3583b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722d452895) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1568fc)) (leaf 0x19631c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d42a835) (leaf 0x124818))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822c4578a9) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0x11b806))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x5)) (.fork (leaf 0x1722dc54839) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a6ed2a4)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c31843) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c22844e891) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3646b897)) (.fork (leaf 0x14622c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1dc33847) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11519b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021e43b875) (leaf 0x12681c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19a3144684d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 57 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x173ee02a0)) (leaf 0x1822f45a89d)) (.fork (leaf 0xe61ac32863) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3546685d)) (.fork (leaf 0x16a2644a893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61ec39833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023c4768e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17e2dc59897) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2b3)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744888d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x6a054)) (.fork (leaf 0x1f22e45a899) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1816fb2a8)) (leaf 0x118a2f)) (.fork (leaf 0xea1a432825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d439835) (leaf 0x123816))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b42682d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c629451883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21c434865) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762dc59893) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c437851) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1722a453889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x19222424809)) (.fork (leaf 0x1f62ec5989b) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 59 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16c6d129c)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12e25449883) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be344678c7)) (.fork (leaf 0xea1cc31853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d22c454889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c63847)) (.fork (leaf 0xde1b43584b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea39452865)) (.fork (leaf 0x17a2744a88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x185703604)) (leaf 0x1a631461883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d639471863)) (.fork (leaf 0x1b22644b889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1e638c59873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x19a32c6288d)) (.fork (leaf 0x1da1b42682d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19623c45883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023c460881)) (.fork (leaf 0x1822e45b839) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x152874)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c31843) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xce595242))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17e2c45788f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43582d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1422744c821) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc758db)) (.fork (leaf 0x16e29c4b837) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2bf)) (leaf 0x1ca354648c5)) (.fork (leaf 0xee1bc33827) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635469893)) (.fork (leaf 0x106a0b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x16e2d4598a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d638c6586b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15e2444788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2ec5983b) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x172ede2a0)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xce19431843) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61ec39863) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3945686d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2e45b897) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x18c7112ae)) (leaf 0x19a324628c3)) (.fork (leaf 0xee1a433827) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622bc48831) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ca2b452825) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2344580d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x5b036)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x154878)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xea1b434865) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d439865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21b43284d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14e29451883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1161fb)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a433865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62d459893) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c43786d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15229c52889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1322240c809)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16fed829e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842e821) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16625c49883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be3446784f)) (.fork (leaf 0xee1cc31853) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1da2c45682d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1f61ec3985b) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722d452835) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x188f0a2ac)) (leaf 0x1a632c61883)) (.fork (leaf 0xee1bc34867) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233448851)) (.fork (leaf 0xf21dc39867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622bc54831) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7)) (.fork (leaf 0x1722dc4c839) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 61 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x153876)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122894))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e29c4782f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1822844e821) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c69897)) (.fork (leaf 0x14624c41803) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433865) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b839) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762d459893) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba3344684d)) (.fork (leaf 0x10616f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12620c09803)) (.fork (leaf 0x17e2ec5989b) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee62a2)) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619431823) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16a2744a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x121812))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023c4768b1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17e2dc53897) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2b7)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c456891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63b47586b)) (.fork (leaf 0x1171a5) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x72064)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15587a)) (leaf 0x202304588a1)) (.fork (leaf 0xea19422825) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce394718a3)) (.fork (leaf 0x10d197) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc32835) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c62cc51883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a432829) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394628a5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c436869) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1622a452889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xba1340e80d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16bed029c)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1be17c2d81f) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c6584f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722c454889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a432829) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1857032aa)) (leaf 0x19631461883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d432835) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc56891) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1da334658c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023e460881)) (.fork (leaf 0x1822e45b899) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1776e75cc)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe61ac33863) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa25449815) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x1622bc5388f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b43584d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c22844e899) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2bd)) (leaf 0x1ca334648c5)) (.fork (leaf 0xee1bc33847) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ca38c52865)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e6354698c3)) (.fork (leaf 0x105177) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a23344684d)) (.fork (leaf 0xde19c2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x2402803004003004)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1508f0)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619c32863) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e61dc39853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3946686d)) (.fork (leaf 0x1da2b44682d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722dc598a7) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x18bf102ae)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1a433847) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e639c718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e22c457891) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44688b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5602c)) (.fork (leaf 0x1822e45a899) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 62 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e6f52a6)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xca18c22825) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2644b893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21d439835) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10e1a1) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13224444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x10ea1b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32829) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d2394628a5)) (.fork (leaf 0x17a2744d88d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e434839) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10a16f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f636c6985b)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12222408809)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 58 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16f6d729e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842e851) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13625c49883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be3446788f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac2582b) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1887092ac)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1b22644a889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e234466891)) (.fork (leaf 0xea1942a835) (leaf 0x124898))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3582f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a473869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c6a859)) (.fork (leaf 0x13a2444688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x85)) (.fork (leaf 0x1f22e45b899) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 61 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17aeee2a4)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x122814))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac3282d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14227448821) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x18622c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc33827) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744d88d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b869) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762d4598a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3746684d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11620c05803)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1518f2)) (leaf 0x1822f45689d)) (.fork (leaf 0xd619431843) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61cc31853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c4768d1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c71867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16e2cc53897) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2b5)) (leaf 0x1aa334628c3)) (.fork (leaf 0xde19c31827) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae35469853)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b454831) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1161a5) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x6b056)) (.fork (leaf 0x1722d44c839) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 2 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x181efc2a8)) (leaf 0x2023045c8b1)) (.fork (leaf 0xd219422825) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce394718c3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c234467851)) (.fork (leaf 0xea1cc32855) (leaf 0x123896))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1b43284d) (leaf 0x11a804))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c728c9)) (.fork (leaf 0x16629c51883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19226444809) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1722dc5a899) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a432849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744a88d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437831) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d22a453889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 59 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16ced229c)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842f85d) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16625449883) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1cc29833) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc3686b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ca31452865)) (.fork (leaf 0x13a2544681d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235462895)) (.fork (leaf 0xf61cc3585b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15687c)) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d432835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622bc56831) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc35867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19626c45883) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x20238460881)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1528f4)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31823) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xced96242))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1622bc4782f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b435865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844e891) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3646b897)) (.fork (leaf 0x12622c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ee2dc53837) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x63e)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x10d19b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c698c3)) (.fork (leaf 0x108177) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1181f5)) (.fork (leaf 0x16e2d459893) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3346284d)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f62f45d89b) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(finish h)⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1736df2a0)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xce19431823) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d234464889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021f43a83d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722dc53897) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x18ff1862e)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0x12581a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x6604c)) (.fork (leaf 0x1722d454839) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1548f8)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xda1a432825) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d439855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43282d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16629451883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19224444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1822e45b8b5) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c437869) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1622a453889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10c15d) (leaf 0x15222414809)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1706d929e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842c851) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16626c49883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61dc39863) (leaf 0x120810))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1da2b45288d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b43582b) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744681d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b23544a855)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea2d452835) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x15787e)) (leaf 0x1c632c61883)) (.fork (leaf 0xde1a433827) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf21dc39837) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822c457891) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d239c54869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x87)) (.fork (leaf 0x1f22e45b839) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1538f6)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31823) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d439865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c22844e821) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ae34c63897)) (.fork (leaf 0x18624c41803) (leaf 0x12a824))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xf21a433865) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422744d81d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43a869) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1da3344684d)) (.fork (leaf 0x10716f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x14620c11803)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x176ee65ca)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0x121892))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023c4748d1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b9)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da394718c5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c456891) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235464859)) (.fork (leaf 0x15a2744680d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1558fa)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13225c4a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e234467851)) (.fork (leaf 0xea1cc2a835) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc568a9) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d636c6588b)) (.fork (leaf 0xda1942682d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c72869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11e23445883) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722dc5a839) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21e434865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da39462865)) (.fork (leaf 0x1422744681d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12789e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62dc59893) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678cb)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722a452889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a228448889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xda1341680d)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23c217fc76b0d7d0bee29f852685eb155c15a42e1970a0b8215ec0b905790bce5778cad15d90bc67ef84751fc10bbe44189b485db23cc64b88f085d740d40be903685d31bc455442e798a60f3a172c7830f020552171cb7b05c31bc43d442d392e20b4a16fcb9d177d0b763bf877d02a90b6e32b86948147028c0aa42d583be097a160ca0905810b4e4b78154859b074c13042cb925624b45f4411b81760a040ac811b11e10b162228c43088d0ad60e682b48583285c5108bd906ea0f2215ec11b02b10aee09481588573247c64b891c856f219c5a88a8a84a7094c5ec42b58a7a14a2159c28303d50ac65ea877b16f61ea2157c97502a90ab64508aec815702ac5ea863917b50aae26b8730855326d408a89ba854f2f545be87a8853309d40e98264852f1bb43984295937a32544dd428d907e1f4c3e8828085172f4404c827501b50a0e5298a5502a90a06497892902b109e645d891c84ef1a645e84271884609b62ab852084d3288c5148be884cf156c5c58bd4849b2714126425986fe0e040a942538456265c126c9c902b1092634e8bd0848f1bb452a86be848b155c2ac87ae848704040818156848330dc3c8423d96c62d54294423996f22f6a11bc95512b20552118cbd5047e307411d422d88062f6c4e289be84572f644c9811b132d08a61be837b02a5089e82b9066836306c4760422583623afa111c1b11d7908760d88eba8317062c6ec42198316375a107c18b1ba9082e0c58dd28413062c6e8418f831e372a103c18f1b9108160c78dc68407063c6e24201831e370a0cfc19f1b5907fe0cf8daa83fb067c6d441fb833e369a0fcc19f1b4907de0058d9c835f06bc6a941f5835e35420f9c1af1a9d07c60d78d4c8343068469941a7834e348a0f7c1a71a4106a60d48d14832306a4689418d9a0a06340c88cf683db063467941eb96f207a64418aa88377255c5ed41b787b60f220dac8631576226a0d9ced31daa22145ed41b19d6a000475b41ab811e02120d2ca5714b205520d1cd2b1a5a027e316809f17b1067e6d0815f1b45063e6df86f31b81062e6e681631b9d06266c78d8d1ad230446b5400b801635fc6c5400b836206cc0d78d55035a351c0d58d37034e34a40d2818b031e067c0d18189001641948318cb88017002c6634189831233520d1c1a319bd067e0cf8cec831f063c67e418b831634320d2c1a51a3506ce6ab8d66836306bc0d681a11af635f46b48d6b1aae358c6a98d451a6634ac6058d2c831b0634670815b19c506360c68ce4835f35240b08d4a835b06840d58d34834306b40d781a1032206346838d091a0233d467b8cf119ca01b467141af8352345a0d6c1a71a4906ae0d581a9034a34620d5c1a71a4d06a668780031a21069e68e815d1a3d06960c581a11a15062e0c7818b19f5063e0cf818f19d5067e0d1819f19b9068e0d181a520c6418465b41a5801633120d1c18919a506860c5819119f1062e0c7818b19d1063e0cf818f19b5067e0cf81a120c2417c65a41a18016330a0cfc18919a106460c5818d19cd062e0c7818b19b1063e0c7819120be41746594191801633020c7c189199d06360c58cd7031a063c82d9059195d063e0058cbc831b0624665418b8316063482e905b196106360058cbe831733340c4cbcd1991002e5e48cba80130024634800a83030024633800a82fb0024632800a82f30024631800a82cb002462a800a800f002461e800a800b00145fc800682c700145fb800682c300145fa8006800700145f98006800300045f8800282bf00045f7800282bb00045f6800282b700045f5800282b32f3c5e58be482af2f345e48be282ab2f2c5e78be082a72f245e68bde82a3002c5e08008829f2ef4005414d976e002a0a2cb8d0015050e591800a827f2c84005413d963a002a09dcb1b001504d6519800a825322640034121912e001a08fc895000d04764498006823722440034119911e001a08bc88d000d045644580068217222400340f9909a000a07bc845000503ce421800281df20ec00540eb8e0e001a073c705000d038e381800681ab1c0400340d38dfe001a068c6fd000d033e37d8006819b1be400340c98dee001a062c6f5000d030e35e800281831aec00140bf8d6e000a05ec651000d02ee32780068173192c00340b78c92001a05ac647000d02ce32280068163190c00340af8c82001a056c63f000d029e30980028147184400140a18c1a000a04ec60b0005024e30380028113180400340878bfe001a041c5fd000d02062fd800680ff17e4003407d8bee001a03dc5f5000d01e62f9800680ef17c400340758bde001a039c5c7000501c62e1800280df1704001406d8b7e000a035c0070b7a0012034c0070b760012033c0070b720012031c0070b6e001202dc0070b6a001202cc0070b66001202bc0030b62000202ac0030b5e0002028c0030b5a0002027c0030b560002026c0030b520002025c0030b4e0002022c59d0011010e2cd8008807b15a40044039880e002201bc2eb000900ce15b8000805f0abc004402d82c20012015c15f000900a60ac8004804f055c0024025816e0012011c075000900860388004803f01bc002401d805a000200dc029000100660028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xfe4774420587ee3bda101c203040a06cc76c420587f23b9a101c3f71de906c60d8820308b23a92101c4011d6507ee11281fb08b23a8a0fdc4011d6107c611181f108b23a820f8c4011d5d07be10e81ef08b23a7a0f7c4011d5907b60f6820f035236dc10241ed9bb637820d1c1a30416080c0fd8db48347376c6ef419183e20fac0d181ef032207b42024399945e2f6a1abc9c713860d5c126428d800e0a321c6c55b0731051e0ae80a90719048e0af817b028e048a284c273026e086a27fc001116221fc42944cd82ea1032230c3df08c111de1ef8bd916a21182239c15d0c361852042c15d011a0212201c40313c60f321aac15d01520212199c53b06650b7e5ee847306a9018602e80610e61002600482de86a32f4432a8350836b00140da424782be091a1adc4cd02f211dc1ad84fe832f09846118264832b2f4c0ca8c13032d141e2948c530a490aa61548bda858b0b145ee45058f622f52281c7ad17a914063d78bd489fb1eac5ea439b87362f6227dc00110a505f60be8b9289f3001444d41818302166206dc0db17a113de34a8bd089eb1a4c5e844f38d2e2f42278c1610ca513be4cc8bd889db26f45ed44eb936e2f6a274c9bf17b5139e4ca8bd8857f000415f44e5932e2f62220c44117b9138e0af812289c3057404240df81be2f4206bc0d717a1036606c8bd081bb03745e8403182b600c2224c44917b911162228bdc8887110c5ee4447888e2f7226fc17909fd066e0cd8bd289bb06545e944db832e2f4a0ccc19917a513460af86be847708ec5ea44cf951e2f72265ca9117b913165498bdc898306045dc44bb93762f6a25ac9b517b512ce0048bbe895b2a245ee4295852a2f6a0fec15d0c2907ce3758bd4809301245e941a983fa07cc6cb81891b3235fc6c18d6f1aae06a20f9cd7f03e5128e0e3834f853609aa188cf6d069e3dba0c9c19317a50c2e185831102a5122e5e8880b0c5609da242c3e914020f2a15bc2b717b9107620e815288ff00242c285a488fb056c45185eb0b9111ee5788c9915d110162028d0283e707cc6c343ef87de40aa23cc3ef2051068e0d18d2e87d70fac69e447197b2219c50c899288cb137c2668be688c32f641f4886713350d6679383591e510f0e0ae83770785117e72f87bf1cc111767b689cb1edd116e3aa81c302b200140ab44599d360a8c74c44539cda39bc72f8e611ca630e472544519e4e24c4794444f8f522f5221fc2590a590ef614083bd02b110f62c5826a8877052c4168bd488732d3c5a58be888670f3462383c688630e2c574442597ba0b442a58440882f271c4e18be8882b255c4ad826c881f2f4406f8bfd01b505b626e816d093d103613d82608817079c0f28152838b2f4c25281c5032910263788730880f05d413041f797a604e41428192835b01f404388f083432f7420c84a90881067e0ad85c8827304e45e9418f91422bfc47d418b95fe2914579400b880e10240c5818f034e36f40cf800b1aae06846af81f7031235ca005c1f7031206b46bb8d890016367a204cddb1bc9101e6fb8de883ff376c6f141a783fe101c0f98d89034e06b46bc44079b3607cc6bf8d8683e7069c6ba8d57035306346ad41a7831a06846b0418d83e6101c20481a7035210140c64409834634c2203c3eb1a7d101667f85ed1a01100675380071d510fe677080051dc50fde77788a51de10fd67cd84031f390fce7ff8b0920010fbe8138541204907d68238181209106be827800920a106b60d08d65035e0fac0d68d42834307d41f781a303410fbe1f58d40834734ac0d18bd1013634b211ac23517a90fb65ea86f1105a1ec21f5cd39015634ea1e2cd8d1b1e1aac352815885632f54378882d05610f0e0488084877f22b450485d111e50ef643088fa877728545078be8876b000417e82c7057d0ec67ef84791fc10ebe4508aff15dd0eae14b815487531cd41d2808902b10e9e4c88bd8874b1cc40648734847f08fc5ea43a39482290c0aa40c5818a034439943a187fe0f2a1cfc1c90396054a1cec58f07950e6644189be872f1a6c5e84395829608d21c6c1cb01090e2e45988b902a90e265ee84ab083611021c3c443070b11c4239815686f710bc216815286e712942578be686e3251c4a6815886df2f644338a0112be2d441b5436d97b2265c648899886d7264c5ec43698a761064296436795162f721b2cbdb137e0aec4da43638132035a1b0cfdf157e3f821afcbd902b2186c126899886af1d3c5f44217842e301c10d435582660b121a9c6ad0d5e2fa21a8c61f0d290abe4bb82ae869f27644e98158869b1f2c5f4434995822b1c5f4434793722f6a1a2ca4f149a05521a1c8a911e50d067098e28867f397c1258e60867b266c5ec42b588320ad219dc88305710c5e2098316857b26fc63b89bc82372f4415e811b0d250ce623f8be6866f1bb45544335a02205e480942bb81660aea199c4190a550cc67ef8fe1159a2b3c0ac432f82b221844cd432d8796313c1e34035806a2f4a195cf451ead05967d381651f510c8681883208653314429443278f662f52191c4190a450bae175903a86430bac81c431f95722adc5f4431d96e62da45f4431b915623ca18cc41305e90c5e29d852a860f14ac617852085af0b5c4358bdc857b02e415e815885df2de417742e385c62f52182c53f039a149a15ec2bd023e)) (q (ReplayFast.packedGroup 6 0x984238867f17ba0f7c5ec83e317b6194c317824d16120e646498bd3078e0d1c09b817302de02ac2208085006519fe5ea86e50a0a038c39c4471964a2c9c57484cd17a50aa6154892f0c122f6a154c2750cfe18e40e9847117ba0aa431c8bd516fa2f6a154c53d07e20f7c5ed82a904a6026c5e98683826e0852340c53d0a5919fe31c81d317aa09d40cb86e50e72038c2828b7d17b519f672f87cd1cc119ee06380fc8cf302f405b84e48bfb04dc22340cd8a0203342274477867a02e41b5447187c60fc41ef85fd08ee02e4238467797ba28fc4338aff01a919d642d84fa8ce30a4c150846c83bb0c3c184815283b7076c0ee81528cdf073c0e881528cd32484649892285532f6c32583cd07320aa2333cf4b1e9d1996706874d1c1d198e76182d71d89194e5ed824d0c5e0e6464983cd068e0fc431a83bc8c5f18bc5ed46519f1e0fc47c8464f9d8621a4762446f8c6a12ec05e850088db11bc236464d89d202cc25a464b87be0fc419742b797ba28fc57f86d1056d00ce019815285532f545ed82a90c6a18c2324c6f1081201e603c87388c831edc32045bd97aa1ee42de418f90ce063a323c4d102a919161d183ae8c870a7c07a46418f7a2fa231fcf651eed18f6031805900f60ea212fc29f02fe097a31cc1d30c7118ee5ed887709d2047c49246398a4614f45ee8a37075e13345e9462f8c5e093425d42d585360b52318c28102b221dc492462f97b631dc31a85f88c5b0f7c1e446239fae3fa230cc3ff078d185644189248c270fd41f582eb0a1607fc190821888db11b45f3461190fa217452084fa8c1f1eec0ac460d861e0c24205460b879a31241e446098c02324c3024607925e1802302c5e91245180e47a8c8d11ed18062f489208bff18840fe42a997aa0aa43dd85008bfb0a040ac8863031d17ee3dd86350a0117e65ed824d02b221dc27445f797a2176447a85c3010e31c41cb45f58c3a07f22f9c3df079903561b380d5098917c612f8c2104c917be06984ac8bc717340cf45df97aa1b943dc85048bbb03ac06785048bb72bfc43385d791e6020447d432f97b2094c1268629065d1756126815910c213ba2e0cbdd15fe28dc2e042a997aa0aa428087b902b1174e0e985cf8a7e148a0b6c4ab02d917265ec886716c20daa264c4c9093d171e5ec8159049a18a427745c5853603d22e1c087010213ca2e0cbdd083a132a2dfcbd916c211c22dec6e90a0916ee09d8aec8b732f4c26e8c15033516de26a891c8b330a043e385988b6b17440cf45b382e2054a2d8c91d1242042c1d445af80760d8a2d6c14909c516ae5ec88670b0916a60ac828110f22492265cbdd098a132c43186d102b1169e51d8a3d02a9169642e84fa873f0c9c64185008247054c1cf8122883b2aec55e8158813f027c5e8441b883610721b1cbd1050a0d8a214c42b0852054a2d1c53b0a5916865e982850256064a1f8c3f114322f622cfc313062a054a2cec09917b1166e5238a4902a9166616587c10501165e523859390fa13ea2c2cbd914020daa2c1cbd101be302406c457f9f863f52107cfb71f26083a2bdcf711f0115de7a68f628aeb3d347af45739e563cfa101cf031e2d07be0f782028ae3399473c456f9cca39fa289c3f31c9d143671c8e4e88b738e472a4209841238a20fcc1f91c0911666f68e04880b07e46ff44019bda37fa1fcc3f708b2399a1fbc3f3080a39421f9c3f3080238ea1f9c20907f238aa1f7c00110fe24944698852841308041fb8e14840307e41048e00835705740098229035507e610081f91bdd0bfe3a681bd08b5089e51e815f0dda1b2c17f418d831a144a0d1c18d1b06068c1f98d948403063410082271b090cd619a83ee87eb0fd4286456d9fba3fba2b5cfdb1fdd15a67ee8fec8acf3f6c7f645659f7a3f322b1cfbd1f9515867c582228abf3da47be455d9ed23dea2adcf451eb115667918f368aa33c9479b45479e4a3ce22a1c1b31e1d06c674281b08a6f3a1c0d845319cba39c228dce5b1ce1146672e8e728a2f38c4722400b8016388228ac00b1c3d144e6c18200831b144c0c68d5c8a2735646b841afa07e06ba10cd03d035d081e81f904283ff40f482141a7834e38220f6c1a71c0d002e0d3800b1c1506a60f68df0834f144c0ff8219040e06a40d38dba8a2707b46fa451183da37ca0d7d041035d0bae81982ea87df408c1f7450da0420fba23cd01f08f1142e80e8478866b3ff419a43f59ff60cd21f5cff707d508967f9822484473e64111421d9f2e08720b2cf9502ca0fd47d0416582ca3eb20d9ced10365082e767820a840b3b3410242039d92080a0d8ce97036107ee74a81fa83e33a4c0f841ef9d1e07ba22cce4d080b38dc200ce2707f338441fbcdfd041307e46f542019b26068a0fcc3f307ee08241008db31b2207e21fbcddb1bb90fce6c082279ab235b20c8ccf1032107d66778190835f089c0d781f5209906be0d79054844f089c1f981f520950fce0d79052866b0cd480783f3200d0cd619a901887d70fac80683f320090fae19a9016844b089480583f32005089619a90148447088c1fa8fa4844705947d8421d843a0fd47d1421d82ca3eba107c20f07ea3e7a107c1651f5506ce107821d03663b7a10ec3f91dd9083e1fb8efa8417082c10781b31db9083e1fc8eea84170fdc77c4205840a082c0d98eda8417) (ReplayFast.packedGroup 6 0x22fc45e81548f7f219c57f88f28f670e6451383cc8f63176447c47af90ce2d844ce4213842604dc5e942bd857a2f6a10ecf8704391eb65288a4b0a451eae0aa86eb0eca1e923d4c5eb0b611e9e5ed895716fa12ea3d2c6cb09a11e8e08b81588f13013c4aa88810f111e862c5852689832d7c260479f90f619240ac479d854617c23cdc52309c21e5a3ccc1df0d251e5e20f842102a5172e2e5819e8f2b0ffc1e9479385360ffc07d478f87462bca1fcc3f90ac519de1008209068219dc6fd43ad875a2f6c22e8bd88e2b3dcc0b2c7151f0605923c6c7790eee05521d6cf6d075a3dba086cd8f021a36323c4c3a310be13ea2bdcf27189a3ca2107c57b041d1e1e5278ae88f0b28144fd4279910609e23bacbd50c6a1f34281c5011902140a3b9ca4f15e11dc63b386370be91d8614d80fa894f195c30e8767094d1d7e0b7817302a5037606e8bd08ebb08dc2ff475b870a009610a802504351d665ea8e4908be394c73447579fd20faa3aac6e70e6d1d3e2ab81cd0a0d0b861708bd48e53259c4b58154894f25ac31b81fc8943129c25044539cde114c7248e528763068c33e815886733f7c7f083b10671008e1418022890312040ab8acd0e511d1e3898fc686df02641b747458c4e05623a1c12b17a51d06330865f02a9161604c809b0b0916b60bd85ac8e7f1dec5be8b468e77187c42f8154813f202c31584f68137026c04f472d97a612c4396472f8ede2d545a3472d808e064a395c12f04291ca600181588e4f220427d4725944e0cea390c39909d11c7e095871d850a085238dc12f088103e60aa82831102229c27d40a39472008e5bc8b46803f008c00f84da80e701cc07c80a28e333cbc22846f987be0de4305468f91f6175c08f81588b3b0fc413a80d901c2285c2ce44dd9c1a383c0de81c302ad00a60c9802909b90416082810717cd049e093814109c50c8e29d83228cc700fc0b981928ca314f4349459b8b361692309cbd90d66139a2b0c56120121a3a2b0cbdd20123f642b686f90c251446804861287f319442b0420f8cc619441074225a01208920b2c65102c907d60fa851083df193c0f742058c9e08120c8c1f503220fe473f420b8c9e082a2a1c64f0a8507e60c881f503f1069e0fa81a68a2707d40c8851287ef07d40c883f6880b06440fa84048e2f06440fa83f91cf108260fa8191041108060fa8191040106260fa819103110fce0fa819107e6395228bc00b0a2d0fd680483f4866b402419a43eba0120faa2b2c6630ac9158e3318562843b194410e42238ca23e3411147158cc63ee2389c6631f751c4632a865902a91c3e50f84c085af21a416b8bd8891f195432c81a48297052c2714021832600840cc4185891e2c241794183830606140a9470d867e39b2385cbd304f605d40c940dd81ba2fec06d470990fe19d2383c4e7191a1392382ce5f04a23982381c2fd0606054a380c635068d1bfe0b7840c8dfb2f545bd86f10a091bee5d38ae88df30d847f446f78536099237aca2713f51b7604c809b06d503665e880d9180e0372338c54b0ce10d661ac8f1b1dfa3c1a36dc53d03a6085a36cc4fd190a113a344c89d114605520cbc2750b16065a28ac8a115dd07b657f8af283530e64513832c801707d428a81ed1bf61a240d4800a83db07b400546898cee379a331cfb314a23ed20facdaf027236c20c8c1910d122f442f081f48c9f193c5ec86628ca33e447c786510daf28845e841a98352069a2eac5d517b11b560b986be8da705d426ac4d5093d1b3e5e9803b09561b3609b81928d931b943a687388b5f2f442d7866e8d8f2dec5258b46822f045c55846c18c922f522fdc5fb17a91afe02f86ba8d7b2e9451f8b468d7700ec01846b997ba05642658863024223ea35bcc7109e51ad65ec88690c560daa359cc7306791ac608f811909cd1aa626b849e8d0b2bfc34246a791062ad2351c8f5023223ca34fc17317a51a7608f810b068d1a6e01f80308d33021c04084f4822f045c554402d805a055a34bc28102b2218c47d469597aa2dec2de46938aae14b2250c4a117cd00265ba80088d2312d431d84e901660562019c27500651a3e7ec856d0c2618e67f48feb05e23f3c7e9454590ae13ea019c0330c160f3431c81d3032e099414d85448ce30264341454587322f545ed868f16fa11bc33841a39cbe1f24730418d8a8a06020c4c18d0312068a347c29b17aa2df433f468983ea01240c846779c1a06e470746718b6218ec2f4815888df2f6c2378bd48c9724bc30440cd8dce2ac40738738806700cc0e9827505360992019c63917aa00cc066827503a6065c132864917aa2f6c5be83ff078e192c18683df17b215045a88bdd07ce0f645258aef0ce21a12325ca4b05c61bc4554867f0c6a1a22066c0cd03a6192c33b468d8f9a0562344c87b02b11a165ee8b090bfa2f4a33cc1ff043119de5ea807988121bc403c464b84ea065a066c03307e20f7c31c81d304ea03343258bd50bbe2df45ed464b8c962f6a066c67917aa0f7c5ec86770dca03345ea8b7d17b5033606685050a7a02ac3e4821b010a04bc0ee86188cf319e45ea8b7d17b519e65ed8bd517b2093419e886102b218d433c85008ca738d471e447197aa1b9439c80e3064d0aa659a8b3115d100ce019892f0c122f6a019c2a90c720f7c5ec854104ea2d445ea81d3032e))) (q (q (ReplayFast.packedGroup 6 0x250e20e8ab3156221e4374815892831bcc49fc12b09c524f65c281e88fcf220c13387e71565173e1ba85ce926b180c2ec83bc80a71b240cc4035806a014a33bc6770926213232dc8ab0cb501de03b84f4924f2b145658be8922f245c0aa48e9827206623e9c7bb0f72175233cca270fa518164418bdb106a2e143e38ae5103a0d122dac7bb0f72190449a815886430bac1908678810f021c302454f8bd616d2285c50b064114be297854f0a51233e297853517cd23262a08b61088119de474892712ae2f6a26ec8c909b90d8646783608ae723246ab86768a23233c288437986f215ca0c8cd57119206422adc3790ab50cae1bc832a83f3355c0fc45139aae232428943f79aae23241fb44059aae101238bcd5711921c5a104cd5711920822100cd57040106266ab8188868323241a043f39192355c1f945179192145a005c8c9001638c472342eb919e0baa190c8cf064124ee1bc8f40927323247174937919238b2498c3791e85249e49888e90922121c3c18781110e249c473493191d204dc2438ba70922292c29e844116a22d1c5bc8bda924f2e9c51f8aff15e9247e57f8ba7147e228457a4919942e178427b45c9942e1722471c8b511c5245e1a286ef15512446140866891d324444748bda92232f544888bda8d33057c12c41198d3209340ac811909dd245612682bc9223124424381370a7a239c2258c6112221244249844d03a614a2488cb85146e24164418ab292071bac030405380a600c2295c52b1866148a474c491090e124c17a82b5026e14f44738b87089628dc44188e892030ffc1e348ff87fe0f1a47ec6e7157a214a307c7b90c1d23c609684e291db2e143e348e9957e2aca01fc03f00b9239e09b853d0881238e5028bad0cba1bd2470cbad0cba2002061c33f1c9102fe05f80c306cd23767358e350a1920ee41d8b5101322f6246bca4b08f515be2b781f082832f4c0238bd3025a12fc0c9412582820494271457b8af63c4a467cbdb205a2e1c81743799e760de479d8bdb12b63cf21bccbd906f23cf2229ce5908a5233613b8c6d049109461ff832c835b06b40438c9911f1093e128824f02ad232e5ec8861111d232671181d51c491c365ea8e4b1cae1c32463c53b06ea148a049c0a70126139a462c58706ea0c8a461c04d0bd6225243ac8750a4111162248c19088923063a38fd68b672eb423d41a197ba0b440d0417782ee16ca2b8c57103dd22ee1398192916f042c0908ab289bb355c5e984dd021a19da456c29b0be1086e29e821a91370a6c0ba827b0b1209aa094c4190a7a17f208ac11502522aca44cc58f0fc90f3e1e78c4b0799225e20e8bdc912b0e2c334489387060f1a1e8ca0914420f42438cd5710e1209671f8e53104922463848f1e911f2f6450b862b074d223629d8419064630cc29545fd97ba12ac2fe488b87be0f32444c7fd1ce9221e45488af02a922165ee8aff098921d662c852690e71dac3b6815490e335fc0c4486f97b2280419e486d82ba0552435c09b0132139a434caf1193a2bba39dcbd90c261cec1b64859946e2bba42bc58b0a31215646088c509ed214e5578c951561214609c813706cd02de05b836c909f05dc0b88258909b09cc0e984069097012402388f88cb717ac32d85b4909307c47348e7c908f074c2c58260908b2bfc5ee81d3082614f401283850d09210e3788ab48c9f04b422041f18c9e07c20f7c64f03dd07ee32781fa8a6f193c29b41b18c9e06c22b6cbdd0a76104c224456194962bca1b0cfcf04163f5c2b0856d1f8a14447e083611fd1017602e803090832f6c13381e88c870194321483f826e09cc3378091042920f652187a48ca739b4229845f0ca502e605c898713021a3a41dc54116a6085241ccb0914c22944220483784ce155c555483597b62e1431b87d690671b9c3a4873890572f542388c770cfd1ea645b87a8904b0cfc73448238a7206020f9c2a3053607cc39c481f916e20762f5891c90372aa46548aaa89033f7c7f08acf0901206603180690ba9204e4098bd8902f00140ac48138e8a094a298cbd9138a14c2408c01700220962407c63308e5203657c8af490130a8c41682988c7b18f430448058dde1342363c7690d8d193e74582891d11069e32781a71006380a0d3c1a71c35200e7068e0f185237ea240cfdf09023f823f6c6590b691fa62c3862d86ea18b23f3cabd17b2107431382528fcb09cc0ba84a2884f0724213814a8fc32f4c024828503351f7e4558a3715fe2bd23eec2290b9d1f6e0bb86be8fb3187c0fe47d797b612d464f84ea8fa70e641e347d187fe077419647cf970212ca3e5cbd516f61da42de860f0a091f1e3788aa88f57220c5ed4789813208523aec97317b514c643286128a3309d413044f38a62146472f8e611cae392c61c8e48816b13cc05a84f68e2709d42b2c1d304d5158e2a08b510e9d088e1118564840b088c2b141f183e20812327c1a71c391596389856484171c4c7e441b38416193c0d98f108eb7082c786470984163c2a144c28917a51c1e1d187aa886f01443ae4435886a10dc3ad459b80aa166a359c0550f11184644e87088b2f22a4308448392de165a145cbd107be0a2a0d5c00d0355120624184808b5b109c2d646b18e0e2f62004ca2d0011047e08c8bd9023e1acc358445983ea11623e2c2a305361b6636c8bd48f83) (ReplayFast.packedGroup 6 0x1e5c29140cd819a153a4e0c1c7115926fe0738aaa8d0714f434149bd8b1607943068259078d25ce31a8972844309cc0ef858b0442086a4ddc8870b260552260ca1716061302110c5f104c208840b7817304b224ea4dcc7970d5126de4e484ee936b0d0422d499b85ee0e824cbc17304b1208614d81df0be1130641084c08643162c4cb42259fca0fac1128320933328dc5ee499783be22b2440cb85110229343e349958de21b624c9c75f069d05065e9827b02de05024c6c98d1cd11c3e5ca8b0310421c3a45fcd8f021e363245ec8bf117a1c1a29acbdd08923054221428f897a14d41f3828f03012646055824301f5240e430892911f1044608889028fb31f640aa498f82aa01c4398498d88be392a4c5caff10b125f63af8260854b0a9407a493b83be162c43a426f84de09aa26ecd691bd225f41a0800509b90ed63cb83b484ef09dc27b471992761c624c4cf1b12e9261e46e833f1cd11b5618786d48cc72f4c25f8662930b3a040fd48238af20f84411421b826e086a4c1ce17126d26065768cab15d125f66b48bd11bd22f4c1a085730cca0f124bdc66f127d25e6095814a92ef0bfc70749759e5e24ea4b9c7cd09f925ae0eb81d902a52596024804711e523a650b88e892c32bfc51b8aee92bb0d0471f483990722bb24a8c3410a190c7618e8b46910b219c44243b18fce00141d848dd9c7e2372331c66317a5237672487591ca623724a6cb51168d24d673e81f09207044c5f341ed946e07b2411c28710451a063cb86808f472f7429e8137097e1e5c220462381360daa2b3c0cd0f4514462b387470c461442021c27303a6010a474c2811269239e2ec88f4913328dc1d7486584e6211a41eca510e370ebc5ee44f9849a18c40ac82811926218427c4701949a18421bcc86715fe0de22e0c5c117b91b8e36186e309a117065b085c08d672d5436344a384ea128a2dfcbdd0a7a1c6a230cb5f16b22fa205cc3e315fe2d842df84610c42221c05c46a991ce2f7233bc5d518ea0cba302ca4b174e2de439745b78a6614a22d8c07908390de63688a948407080c1bc459390b61c9a2a7cb850f3e1f1a24bc7650ece055224ac9c90d61124e19686b089230dd444644878de60aca237c12f09c500e601c8bd288c71bac2684445888a2f721ebc867074d0d2e5ed89c90e0106fe3bc81be80c32dbc5f44039807201844ab8bda84ef01f413b40618cee2f7401c80610926125c1a5884d16a228fc5d38b4716fa2f6a1a5c1d50ef609cc13040a187f60f5c1e5406191322f5201cc67717ba124c01c80a1069621345ed8495092e196432a83a3114211bc0af8259105a1bac0308aff12990d2e5ea84930fc90286249884d0926125433b8bdd0072164c2a786550cb20e8c24380a109220c1c23182bf1296124c24a865d17b612441838267105a0d2c41583c70732195432c83a30a9e0aac57385b115ba2b9c4168495092e25342f680610b6e1bac43e87108b6311bc0af86eb02a6113c39881d9015618d42f485230b9e138412681590a82219404d83a688df19642378710890f164c01c867717ba12442438495092e124c354884d0a9f28dc32c865517b62e1449e88830dde153c48b4593807219dc5ee8491092e124c5ea82d506972f6c1a583068a9f0e2c237c237129d0d2e32a86590746155c42086ed0e220e2c3594039892600e442642ab944228141e4403d8dd620f201ccbdb0cee2f7401e854f014200e401e882d17b60e0c0df81d317b60e0c33b8bdd092a125c1a58491092e057c23782aa869709640ad8aff1142165c1a5454f946e135e44188ec88df0e2c2c9434b929a240c0aa42ab82be24fc0aa86f30bd60aaa0dfc6370fb100f65ea84930fc900e60e989510922124c2918521007a02841a5867717ba14e401c8bda80870a7c21e403997aa125424988e3078e0e64302804317aa099c24a849311c60f1c1cc83c9007220b41398487092e135c263882b17ce11bc2a78a430dda1ce439881bf0bd608dc47484d08a9f256411b838b0a9d11be26b8bd50c5e11bc2f485b11141254624987e486971254249834b078e238c5ed40a1892621343fd80a092830934313836c92031974480481d8bd6067a2f3c7070b9717ac39840c192a618ba050c0a1092e124433b8bdd0bce124c42680c10fca2f52060cbdb0706075464380c102b617ac398894104b103063bb877907161e341d1894e814f288450283ca8143124c42681d50cee2f7424884950a4202840538493092a25745ed40a78182029c24981d504e22f545ed8777071608dc2f587ec818328dc0608bda8143179c249884d092207542e7867717ba12540508491092607542918541092a09c45ea8bdb0eee1de4471853107160f2451085930ef21ddc1c58c870f1a17ac2e58950814302845ed40c1814e220c4a9826703d20f1c06083990716207411b495d92a60ffc1e3459390be29042c94951874a204a4a7c85f0b25172631585c88bcf125c24981d504e60a7c13540a19106238c0ea83c70792148c29083991442150413385e701421f5a4a6c69b0062178423cca1710ce23ca190c33508f20c824a5caff11422bd24a4c1d7127d238e4a988e2928f217c43f84fa928b1d343aa45cb8bca172a213c12b084d120e42f84828fcf397c1278e608bcf28dc3f3826703d203041c586b302aa179c2e5c5cb02a9)) (q (ReplayFast.packedGroup 6 0x2d4c4b480a294e720a4418841694e31bb4323438997ba04dc1c4431b90ce2bfc18d4885851209ec27b46539c7a1c3472c8652846b1bcc378823487e72c240cc4249910a2f72061c87103ea380c4c18e3f07e609240614a6f87be1e52536c53d0826148a321c3ff0c85137650b84dc8f8702b405986b08f6324bc3d846098c123f7a152c0a905491c76046871c8def2f4450b83508daf2f7420883850bf91b3e3e1859888e702bc23942039dfa080a2d2c63303f90d761ae84de87d30fa436b456190fe1692109c00d0452024427040979016152c04b82890425081e1038bd2897b2f4c14286ce831b12f40c6445b91422c24255856084a30c3412843f78b12174a1a0c275038e1bda0c8c8b10e81030e43881f51c06260c200834108b638d41fb8191018615ba535c4b10da5299e25586d2932b155c2924825913e209238ec1370e3918662c3861888ff08dc4ca43fd87fa155423f426784ce2f6a3edc7db02a5177607583270bb9217e51d885e94cb2d541974a6392d60b6248cc32f049a2462530c4230b6d02160ec80848c330c3430c47c1975a1f044fd49e796c2279a52fc2830e4d05fe2c4817e82f705ec0eb814908dd205e1ff83c682ff05fc14f87128c23294c30841fb9cd207ea127c7c9102e093a4dcc9b917b9297658484bf13322bba52dca5115d126ee38489ba948f1ffc57449d197a219644e8439f873e2f52522c8270a0928d60ea85f08e1704e43854a3396862cf45744a31993e223a2adcf330ab528be43386a88e0b2f4c2558bd304e61c1241cc83915d128ae43388f29453292c499472d97a60a14396411797aa1bc403c844f022e1412510c1e70be1080e7898451040524ce5ea8b7b0de20b8c37e8079022f02c408b4705826e066233ec67d0e0a215a2dac9330b69287e1ff8432943b0f8c1e4471b94a21c6a509c3d907f60f32506c9ad13dd282e50b85d105d920f643a883d0a411c6e209871a940f0a8c2f848138a7a074c29146018c02204a470cba70df6202c24783608d9b20b4470456d88ea15b2300c8610c25089631c8224840f0a1436641179562045c2ee8158835f081c0d740898c0217a404444bb8976324c1a348e1901623824f8c28113e1280e2a08b550a5527fe5ea882d0ec6274a4fec4dd083927e60e6831513f2167a3f6cb6109291a3e2f587ec892b18a424a447788ee1a3c19e461b9392186c358475b8eb63c7a4fcc2590e2d078e0f1835493e317a449149d397aa1b943dc89d293df0a0431885e90cd102de05b84fc93d705d40d947538ea61cca193cc77064d0bee5bc826705f527a63728504936f189c4db410f9c922f5471a8dfb1bd235a44388401021e2f42286cd8f06a6363226ec62713922672213c171084d043e26e850d021d0226044873693cf05542d386cb06cd278e4f1815493cb078c13849e38bd620b4204485f90be1c9a4f0c273069d277e2a08b510a452776378811684332de448241ff83fe08624edc6f1128d275e3738aaa93ab187c1b5417d95a605f24e9c32718ee177a256c0e709591d663ac89348e97285c0df88f30ba205523a4c7490e962fa24e8cbd1142e174404f47e799260d2a278c6290c6a13c22b8c5cf18ba0bea0f7cc5d0a45068e17b8794821f15c40d1870503de363c6c683c5021e00143f34841948221024e6c189080126ee78f89979e6623324c3c37507b60f224bcc37f070225f2136c25904d925de05484e085f70dd417d473b8e621cd415586eb0ea60d5c39d45b78a9a16da370ca430eee1b1437084d0929f05bc4cb404382d2010a4a3cb851106206a22dce351c7a116c4c349398cd201d4301474f882614f43a7493782c6090a498cb83096521be500886f123331d427741bf8caa06fa0f7cde917a615c40f7867d10af25dc70641c982de072235ecb7d0d7920fe12c843285cf281417346e3802a003441f4543949e1dac37141b383a6215a0d8c1b1036514de29b854285d706c42a1420785d6081a0ffc2eb03fd156e498855a91bb24c47aa48cd92623d4a0d3c1a7127107ee74181fa9187386449b411982322f620e4c1c912f1226e51d8946908325544a742518cba0942411c1df1135206648c8bd08097012c461406b80d620623f2c55710811d962c787e4886f012c21b459b809e166a147c579051d130e2618822807b1d9401e45c98b922f620d6c8cd17a101f603e81ac825304a45ee4249849223724d8c0e706c926561a289ba931b17ac4168408927b1e5c4e6492786ea222a436c1df1325209650086f48fab2f543bc8637105a0b823e8c27b132517963ea8ac902f9178e2f285e28e2f02341aa46ef905a03365c280cc8da30dd41ef860a8c13249c7f0422384461f4216cc53d0a450afe16c82be8bff19a430a85ed073203d201fc303007d051e048814689db1bbc49e43e58c6e17fa11fc90b09d9021e80d808682cf05ac0b3815283df1c5c0f7423b847608fc3798840807f05ac01f42418da209020b2c9b102c90f0e5ea8b85105a26521b0c82d0ec62002173c3e505ce029a124c98d1049088e05483c2810f3d9c043416593662aca043cf77043a088c1b081651ee63d6c7b04081810e1824040824883e317ac43640ef81de2fa20dbc375036d06460c881f0887b077c14d843c813f027c5e849cf97ba2bfc4338366939b14ec114852a9397150429a49c38a7a) (ReplayFast.packedGroup 6 0xd1405187f50ff629745ed80090cbe1984411834517aa0b8431a8b850de2009c20c853b09561fd43fd8a5d17b6002432f86610cba208c1a28bd505c218d45c286f104f6004c0ba88ab0dde1924415815705be05643cf8019012a2ad401483f1023a048442540a381462f72048c6d10c5a0f7c1898375062a0c8c3d98bdd136e208c04885a701472f541708635170a1bc4415807902b2107443d8ab4804f16c4353401f8b1e00241ef80a317ba106429d84ab014a004c0ba801f03ca23c4096864f058a0b3c0138094803f002413d80a501462f6c5ee84ab0ff605d407f82d7059216bc0a5800d02b600ec3f4801f0cbe03e20a5c22902a6102c0d5826b06d202ac11783c281ff2f7420c84ab0d51028e052800901fe28e40048bdb0ff61ffc32f866101461e24411813917aa20143ed874081ff05d4316837506260c5414585f2814b00245ed8a5d0ff61fd432e82510c5a249c41188a5073220ac37e82e3016227ba048c15d0faa076c3e8400997a229745ed81750ff6163c07f814b06260c540ec8375114a094444180130fea108c205800917a2052c18983150816196432a8a5d17b605d43fd858f01fe07641418b790fea02940af86ed048e0a5c2cf86a7027217a420e8273012214fc11d8775043d00265ee84ab0a760da40ab879908d605845ea882b05c626544348a0d00110766211837507ed052e0ba87ff17a2163c07f86550cb20d140ec8bd10cba163c1288a5d0fea19645ed87ff0ff6195407f834503520cb415c85e916f20dd40a582d30dda1ce435380e70eca2f5417188a1141907661ba81d9084612ac1998467093d07664a58bdc82972de444180230a82108c3cc8bd510561bc41b286a681ff2f445ed8a5d0caa19643fd87f5068a1d945ea80d3970a045a00fc2470e15004e0098bd100820f7c1b1401382ea004c18a80348027004c06981d9071212ac0ba8a5d0caa19643fd87f502a609140968021003e095412b89950de61cc42f680ff17b602ac0a582a6848b163c1ba8322829704b420d817503b6052c243899483b3195432c87ff071d034e5ee8013123e0dec1ba83f6814b195432c80a480272f6c3b28012814b1a2438882d30149004e2c78377002a29745ea8245087229745ea8245002619543fd87f501a61a2437581d8887314fc52f42458caa19643fd87f50de209145ee89db17b509161bb80150b1e0914191828312650c8e2058322848b163c44682b317b5034e211858f06ee10e42c7801508162f6c211837704a219643fd87f508da14fc3498a5f16860b4c23186ed064e0a9c0698635135a26bc122446d8006002221ccbd513ca1e6429d891f17b9076615380ab03b109161408924814b21f42cd40098caa19643ff8a6f0b1e094452e842306ee160c3fd87f50ffe14ec19185a30d261b8c004891f091e154c33f85fb0e1e2d1c4068631144a1ecc21c864107ba0f54003824508da02ac052853494df2f741c7c3a3129502961c784e08117022c05284e082af0b7c0ab4a5f881607ba47ccc8f11f129762c48175053e15924cac153083623c22d7cbd10b5e19c2309c0370bf9139e29d84131329035e27386130136035a517c75f081926665848aed15ea12a44cc46758d1219d24f8ca4b15d109e617b827893c30a8c14f8408936f17ac19d47e78b0e0c344b147a797b618d44e48b7d12ae1f9c3d348d996fa23624a6c8b3108107be0f7852691b3255c51f894c82af2f740ab838511b11a6e2f6869a8acb09cc2b2497985ae28ba4b1c37514dd02565e88243012a055a47bc8f711f519c614286708ae715cc5e940bd970e2f6a059c0bd016613f2284c53d03a6142248cc5ed053603d205cc0b917b11eae0268a708c032f6450b86008ca324645ec423b838e2782118c23104750ae61ff83990f560ae2104c1cd0ca1030e10480c290d3016c4f846cf80aa297a35ecc5312f10de64b486bc84272d841bc415182a21b3a0ecc1d90425158651d856089ff28ec27f482582ea21a22eec0cf0bb91fb64a988248e37108c38d417b885605ea3e6c4b114b90f964ac83e48e2f26dc5ec461b8c362f6224ac49517b11b363f68bd88c0b1d8c366459392aa164a281c9570c090ca6194852086fb140c5ea408f86fa023a193cbd5064e1412127c7cd049d18464b186108397072c38b470f969e1c3a0dfc959037d100e1f484029517161c18089869513011c2d0486f8092035a0ccc86f17b100b6223802d03310c7621c831c8c2f24ec5ee442597ba04dc21245a58c2e1692212c4bf08491b7e0ea8541165e148a133c1d504ce2cdc2904239847213a2362c96b0b9d191e36f86c50c8d0e265ee854b17ba0b241c447e98b3e1fa2543c83100112a1620c816c95030f741ea846c91b30b3c29a40b591be0a0446c80b4805b0084016428b97a20a2c13a866f01da09aa53fc58f14fd15f62be818094cf10442c7830d14cd29fe18688fe941b18d450648f798da23da1b8c15906e2239a1cdcbd90a7e0dd41cd4a7d94a2106428a47d797b62e1431a87d694f719a40368602811f023c0f14a7995fe2bca3edc85d01f22f6a3c4c2750a7e074c3c44337949e0cda2c1c26716fa148227fc85d0e4d00a65e8802909fd0abe330865f055d13fe1218582855f0a0c0aa82af09fd025604a80dc81f325a407c430b86161f6a327c64f17b929d604780dc8147)))) (q (q (q (ReplayFast.packedGroup 6 0x9642d8402386aa0f04028841917b602340be8bab0cbe1984513874103220abc1418001004607543b7867110b62f62011c02309560b5c5ed88830a822a0c327820706160f5e373829c82db05b45e9429d80f61a42028c17d17b629543c08355174e0a741e0805700a210643d586ed027207ac353847514ee111c2558bd286ab247c5ee4099813214fc1aa43c194962e9c23d435583ae1c7a158c4210b7d0a762a0853b053a2f620fbcbdd0dda0cdc55a841303ed023600a800d12d60234158838106a90a9603282a485630ac4055838101090b2e45986fa847f15e41ee83cc840f2f7455a8aa908ea11220fbc475088d067e0bb899482fb2de45ed417b96c20f5a0b2c05705a61b3a0a2ca7517a101ee03d891c8247176403e84f4817f035423b409395c62b74573859106020c4c18a8499093a12340bd830110ce123424e8499062a0c4c5718add15ce16445d3896b012615044ef850717b609641c1884102be05945cd809316ae0c341808ba315ce2b745718499174e0c4c18a896b0b22150428389df07062f6c420825902be048c1658929017e02f424e897f004e05143f286f309c60ff20a2cbd5104e18d44a1817d120e05120bec3a907fa16b20b2c8f302ca01242d0416597a21d2c5e98bd502ca25220bdc4790cde277c1e0827317a5059637987e4828b242c274412397b602fc05e886711f629ec4bf8155004e18cc31b8bd50ac605941c640bf925e24e2049c30110ce123424e8ae315ba2b9c0fb8301125e0c4c18a8ba712d6164424c86c510ce123424e8ae315ba2b9c5ed884102461fbc3fc814517b62104494892f12d61b1443380bd012602f44b5806701aa298c12c812f09c61bcc3f281e917aa05ec3c685eb0751024e140824d08c6024c5e887e904fe0d9c05f815508fa14620a2c5210a0e09641c1853d02be0354140824d08ee1f0c30d88db02aa067c483823e82472f6c1898315174e25ac5cd8ba310ce127424c8ae315ba164409180d514c614f412c8507025e138c05e86f30fca2f542a48151138e05f2091cbdb125e0c4c18a8ba712d6164424c86c515c60a04126820706020a045ed8591062a0c4c24c8ba70d8a25ac497824d08c62f44573884117362e8c433849d15c62b7409c812302720c4c18a896b17362e8c24e849915c602f40a287e50de6138c4fc414597b62f540a8863506f9048e290850704b20e0c1c0853d02be138c3e1861b08ee1314379802711b6051416587db0b5a048c4a38bd48fb7055423e8829131d081e4e7853d04fe141c3e187da83ef180c47b8bd1009207dc024820683ef0d9c0fb47e98f86009a3edc0bd004d146602481f688f3219c337851917a211e45e985e110a222ea3e8c6f110351e8e29f852d8b0e108c29642c797ba005416387a28b5321cc24b832117a915f614089210bd216a22a4cbd502a2291416542878a920a1c1ee857c8d672e9435946b78602161c24f442f885e24fa28cc58f0a310e5e35b83968f930ffc1ba83d284971f241258bd487430c341d041db83b625da3d0c38312ae148a3c2c4ab0f091b5e4528a78872b2f542ab839482c3058436b479f8ca626121a1caff10ba0d0a3c8c27312f91e261f4860a8a4b149c62f852489a70a4c13744c7898e134c5f34785883225e22e6c5cd11e91c9605e81168e17201c40a8be888771bcc21d87308df32eb43ef46ef9106207a34bc52314a2106457445518a7a104c29445478a8e15442bd8f1e8d2707744b143659142220c0c083648c3306fc23f440190e210021a6c34d09dd16664278618869b0b5c4644151925a24ac0a8834d0b3100fe01f883e8cff22844f746478cb21954383462d87fe26f2312c8e917b117ce14088e70d2d0c5e1ba8316891f2eb424745b18b3e0f1a2d7c9530f09164e4ed8bda8b031c6c26b432386462f722b7ca5115e9144e1ba87a0809b013402880570f02191a1e0c3c104c113c63ae896914fd035e5ec833d1432035a1b7c09b06dd136618684cf974e12ee525847a853b2de44ab8b4685230a4414e8be68953395c73643b1917e0ec2247c8ab14f1121e7898451131111b651b8ab086670c341994467915607b221cc95308722f6208ac87b022a22dc0da446397b2189c4338a170e2e0e9c4ad89de8587202c161444f824223da0b2c41d02c910e64b4896d0ba501ee03d89248837056430786350f690ff60958bd287131ba455e8a3715590ca62ab832886cb2e140df891686c71fac23d4333914a2582191c4c518fe133a171c513067e15ba170c13700410b7e45a89f0858b0764373881b08910b0e31281ac857f12a401c849e854f0b0c15f42978a820e9a145c0bd16fa14a213fc95712b60b62131c5d10f7d038e012802c81a30344071879084af0554344868e802f04bc00b896b0a7a009212aca8917a5091e2c4884c81631414058844e848b02f45bc887484770dd42d1422f853a13641fe421f92ae1be45ec41d9959e275a0cbc60f049a13c40ac4181949a164a0a5c2a3053e192202fc5ed00be1c9207fc0bd170a14a40ef8bd481f32e144418aaa812312a404840a58aaa16040ef85288147074c0cb409584fe0602048cb0915dd00a65ea86eb105a183c193402789762f6a00fc2a3105a098a00cc1e511e1004e2fd828080132f6c52e87fb0fea002400f8589012200245ed8a5d0ff61fd432f86611046) (ReplayFast.packedGroup 6 0x26ea243cf07090d13fe05e8874898b13142bd84fe8857363c3558d8c824b10ac09245479e261d6c2a340cf92462acc55480cf01690de62c583788ac339841258e5e8aa72f6412685328a8f265c2284511843a406c288453597461f3a299c62112b21ac2295c25904110de620983788a3328243c4407f80fe11ea287cbd5170a16f227dc04317a512ce3208326819303244df449391062acc06781e889231ff457441fb881e117c0fd4477949a21ca207c95d0a8d09b6211858704d9053e1868587150901860a780608237046c0a943fd97b2285c16b8a310d690f5e477809e86f30dd429d879880af197402b421997b2255c10c40579756015a1b4cbdd10ce279a1accb5306f10d1e23a8548850b1d6c142407792aa01da177ca3d0f49015e4b4805685d3294424d8ae8857f2c2415642bb961212ac5794189831216b215cc2a5168d068e1ba83db03450a262c38490850b265c1ac85188473254c19742358aa615345f3421994ca2f62024cbd1081e037c0be80491455059e15c8e350ca504fe2a081ee81e7224c24940eb8a7614aa032c5ed00c901fe3788881105a2eb45d38b9b174616344ed84d717ba29445278ad500fe07543bc848d0ff21e3412b847d0bd60b645e88bd300921cf41c0837f02cd01fe44089db17ba135c5288a4f01e62f6444186f101f222845c2882d04320e0c09f8883170a1bc431b88350f6a0d1c486891b01d6180c39e807f049904fe1a289e30bd61cf409f80e706ae0d1c0558642843322044ed8bdd09ae294452780f317b21bc407c8b85105a086429e852a843322843ea83ef01620d143c4859082cf0a140dc81670b7103ce1ba853b0a561f5412b83ff01e507ae4028154833f2dfc259418381361a2c0be40518b3e014207bc2d711f503ce4458bd080af2824185405580aa108c2c3805701e62f542ab81df0c2221745ec823b17b903ce02b86f114a621fc5bd8ab505ae0154211861110ba2f645ee853b08ea14d45e9408d8ac22f6a02bcbdb12de01da02ac04f00ae060c11a808d17a203dc079887f14a6161c22d82bb04320e6402a418383060b4c5ed418390fe294c45984fa811b03dc07982d710fe294c000808d033e161c0c1419f811a03dc079887f14a62f7444d8bd905762a2a0c1cbdb05762de40f5819f0dce0c040c1829d070219e20cfca8b06020afc5ec408d81ee03cc43f8a5304722f540ef8587000218441fe845b17b22f741ba836917b608643d980bd035207ac1cc83df062a1bcc3738289011a248c5e989190152067a144c2890b6a0d3a165c4ab0d510236468808c85772f6c5bc81eb144e0f5a11ccb7b05d1015602a892717b211da10ccbdb04720bbc0f582190dce0aea11ac87f08322f742998bd50a1e1474529858700022f6c0f5823514a20b2c4b7841917ba0ff211ac29b05aa08d405481828a672dec3e8452d8a9a14cc29645bf860228722dac17517a516c61718de8831337ec0c4457b8af63c6a170cbd304e60b82135c17504e609aa2d6cde908b116662c48419093d06960d286fa8b230a042e683bc89db294420984ec85c70b8c4c188c3100610022b0ca27053912d62ca8ba710ea2f6c05e855712090e564da8849096a0cfc2b0406580ca1cc20f0c1e1072915e6254870c8ae716d430745619c9225422a4c4471882110a2a3cbd51c960cfc72981fa8313062470188c31bd2273228bcbd910ce2d8451885c88363145c0d841f9831207e228ccf35119913fe79a88dc898b3ccc46e44bd8e12151a25ace6b1269069e0d38e408953069c721400b834e002a22cc5731c7d0b8e438845883eb21c40fa40b987be02e2061c0c305c5048e0918bd083b700340ed449d8b161f22246c7790eee278a23cc3030d3511de02b867480531dac01440ad815a2f6a038ca5500e101de526807682f705ec5ec443b861a1b5a217c95f0d6505c60b8842e8293052421d42c385862f4200cc421003103fe5bc80fe843f25a410f4463946e252a104c4130411116e02c8868889325644074165809e05921cbc39717a10b1e00882c6809b29240264017801e005a0c0c8a903010ff644e856087df17745ea43e592aa217a1e0c8a30d1d0dde3b383e486ab229c4b384fe8617227c37a42ef85de2f6a172c9710ee106c627981b0859b228437d41b18f3e06c20c4c18903e90ae65ea8e4908be12a211ec0bd04790abe16b83a6854b255c5ed420784e60b320fbca170ba222120c8c377028d05f65e883f101b5046e1ff82a4815b27240578026811b234c46a88f5125e0a0408d8347015e02b427a40718dda07aa011c02317a2195432c8bdb02fa02340c8807080ef22cc393407580ea01da038cba705062f645ee853d1106184423f8bd305ca116c038419180462f4432a8659174e0a0c4508ae900122f4a046c02317a2195432c8ba7071d01c63d5813903ed01462558177093d008e02883c10b0e2f6c038835507822f4c25584190b0e02345ed8023055e0e644938bd9040e247c29e85030322184c35440718eba25a44ab82d317b201c444582b8855f01445ed888302fa12d404e838b17b6220c0be84b5013a0f041aa8bd3004601440468a4b174e247c29e8af5055e2e9c5e984ab0832161c3688bd90e5e1aa42fe803707fe16640c842af923a01c40aa83ee840f05c442785b083232f4c14281370956106425e802d002e)) (q (ReplayFast.packedGroup 6 0x292c029801f0599014e5ea876517a5003600f802100a603bc5e88053003e0084043800c81df2e9c3bd88d917b5021e52c8a5717b606fc12b400d97a2014c00f8bdd0ef620b45d38021001a2f6c3d38957037e2df4543882b02b217e45a3824d10ee08b45a48b4d004e02ac04388b30a89021e512882d010e17b42f5891301ea055457a86eb03e604f40778326810f20b439887350dd6225438881430e162002006c087082614f42c58799102200345e9408789ae2f6a029c01f174e014c46b400d8826162c13981c90a560034436405397aa1d945e9401f830a043c04380530b2a2f440108b95173a007c5e982730bd2016c5a88161114a22e40dd8bdb03a617c415186bd0e7505865e98bdb03a61e7431e408797a6014c2ca8bd100422704087801f16a206145ed89570a6225340e985f105461e9c0ac882b010e0e92087cbd317aa014c2ca89c080a7007c0108053021e28fc5ed88d90efe1df4218410f848e2f4a029cbd317aa162c4e0401f8b162f4c73a8e351ad216c471e8dfb17a235fc4e08bd51c92394c0298bd302c227046bf81cf17ba3dfc00f8ff11f8207d471a81a70b6239d40d88653130a15a40c28f490656008408781d10325014e029820683273c247898f1b0e323d3c2a38203032507464e08bd517ba04dc5258b7b0de22f6c353853d08260d1a0e7cbd305662f6a0c9c2f10aee152410e8bdb1eb6117428d85750e2a083c7e283f90415058600f8ba505bd014e202884908560ec200fc58f003e2f540e3822517a5007e00f8a4b09ae2f6a00fc16117ba10442c7802117a22f4c0ba8273044a12ac09b801f03a2073c17081930b3e127c01c805282c32f543b28bd280a70b5c2f08bdd026e12ac50b88a1064a240c3d880530a7a05840ac42c9849a18020c2c2c9030a28fc1d741858b160612159ca4b0566135c5ea418597ba152c5e988a10dc60612164c24717a5068623a86848043008444c8bd9034200842c481d30a7e0dd40f78bdb13b62f543b28bd2857f162c4c341a18342008448f41a1857e06845ec802103a6162c2e78a51075d0afe0d0802117b216240e985cf0ae22f6c4ed8bd509360b52159c1c71159069611a87a2834300840d08aff11420bca0d0c24717a505961b984c7093d021e2f582dc804b0fec1ce402197b22f742a5802102ca2f4c09b802505a210940d08a5107b60e6c04d8a7d08f623bc47587e30ff213da012c165004a00845ee8f4b17b23c4c71a85b11c7a07d40d3865309e62f4477e845107820dd429b85590656021c0ea88c4810f162c45081d517b2152c7a58a6d0a4e148c34b80bd14a222244c2857b010e2f543c6887f0f8d05960128bd917ba2f4c2c58310804b2f4401080250f060f043c082570d1206945e9816508322f720b2cbdd095604dc5ec854b08820b5c0b28bda804b0acc0128595057d00965ec8bdd0a960acc5e986e30042075401285f10f222f5400082dd0bd6278215fc8a113e10ace2c7802103aa2f4c112c273080d082e105857f0b920892016c3750d2d00865ee802d004210645ec837507ed00860108bd30eca00b2127c8830bd2116c19d88a5035102c63578348812f2f5437882b2804300b45ec8bd1057e2f4c5d38bdd026e09cc255817500122f540108705105a1bc45bd86fd01621bc4416880100f21ce4127809705fd0ace3ea82b282a3054419342bf805a2f4c2c7884c805b2f645ee854b060a071c0128375005a16342e9841f17a609cc3718992805b071c450858b0d2d00960e388a117b22f742a58bd3026e09cc3718025072a2e9c52d82bf10720b24167802c872b2f4c0e388d70b2a0a6c2f8402d8ebe00b219fc58b0b690c1618288d7060a2f4c52582cd17b22f742a586e3114216540c242079c92394c5ea88490cfa0e520c2cbdd03a6081c3c88173030a0b244dc430597b22f7419f8bd517ba152c41683750b160c1219fc58b17a60c460e9854b040e1b8c0b9816f0f2e1f72182c1d30b6a21d43d68724810f073419f88a11fe23d2c5ec8bad0b1a3dfc18287ad17b63d6c05e864b09ae124c28d8e4b0622021c7298f4f1092121a240c65506890ae65aa876916f60ae21d1c3a317b90fd629d822903dd0fae2ad8450835f3f040d78bdc866b20bc49841af8abe18e41f5850b066a06ba0ffcfc117ba3d842a4821d0b7a23047e2856b0e2a0fd47b781ff13b2142c24087568b9b0cac2bd85118aba18fc1fc85108b7b3f045ee855f0c720fac28581ff066b0cd42b585bd05e23f3a2b4cf130ab21142105c20b0ad117261058fd88b7b1d1c2b4455f8e8e3f622a4cf671ef1146e7b2855e8017002c28d44f3801613ca1fad01b07e9142e80d850a82f705ec5ec41eb868a07aa29ac00f12f510de3b684368a6714cc5ec43598ed20d62257c82f0a690b2e1658bdc857f12ac15f42b185622f72143c54917b907860f08bd483af12bc143417183ae05c200cc16f00310a16142854688b30b8c22c419f945a2e8c418819e8b6b074c53641f983f2260a0b5c0d50d7101760b5805c890f3bf424340fb818e03ea0bdc9c90c521b340bd895b0f11143e452889f0791004e5ea8b850a1e004a259cbd50ec612ca2cbc7290b2e05522d6c07104ad10de32a843686130c24187811a84d309a43e040eb86ea03aa2cdc66d0cd60d0a2c8c59b02a906d643c8929036915ee77e8f1308a2) (ReplayFast.packedGroup 6 0x2f6c5ea81bf0285069e01080bf17b62f4c5ea85f1140e06220d0c33f04e61af20c4c29f170a060437887c50c6e11ec527898e821b35a42d88bd1031225746c78d8d021a1a9442b418b97aa062c0d08587017e062c5ed895310ce2f440108b6109ba2f5425385170342231406a88c506ea0c344338b61142e27dc24e839315fe148c2eb8a5102d506865e880bf142e008431588ab0bb606845ed89530a2e129c06a85af0f5e0dd429d858b049a26944d181ef0711068643388ab15fe0efc32b878e831700840d3818a81ab219c5b08bd1142e18ac57f807d03420d9c06a86cb049a221c4ce87bf0ba208da0d3c30d0b0e2f445ed851707fe0cb20c5c0bf17a200842c58bdb0a2e0dd430583930a4622840c541a5957a084a03ecbd10bb201f41cb4157834a2f4205fc0bf0b0e055c0d780bf061a2f641ba858717a20ffc1e88021101609440e080bf061a2f641ba8587034d07065ee88c50ede2f6c47f84f1100220a44188a4b11561c3c406831d144627ea0d7c8ad17a5069e37c88fe83270a441378be682af02fc5ec802102ae064c5e841a58bb217dc2e188f883270c342c38bd501de181412f8bdb17aa18143b4835917ba2f4c5038a671451055e05f8bd9118a2f7418685870fbe03ba09fcbd10c3a0b6a05fc0bf11ad038e1ff8bdd0826162c1ba853b0c1608fc1ea8a8108ca2f9c25b815703820d7205fc58b17b202fc5ee88c714a211ea05fcbd906ea162c51b8467087623fa010c58b017e069c010804317a502fe5ed8bd1027e2f6450b807f10ce038c0e4819301c62f4c05f88a51156073205fc1a701c607245e98bd100fe04fc05f81a507020dfc0b0419394a206842b1841513a902fe5ec8a17147e2e9c5a882a5087602fc45581cc817f10ec5ec886715fe02fc53c856f04120aec42784d4827f0724071855706ea1e8c0d38571174e12ea071c07f0392069c5e88bd501c62f6c5ec8aff10ce282c4508a17037e25340aa86e10be61c5c0c9838312ae04fa0d2cbd910ce2bfc53681ef0a8203540d7824881c7038c0d38bd300860082071c1c900fe069c0718571174e28fc247843b01dd038e5e981a70392038c021802081c70c3421186d3094a05d40eb837509a6038c0d2419397b227240c941c997a6069c0e480430041072603f81a703922f545e986f90666073647f894f0361072603f8bdb146e135a0ddc24b0d1906c6139834e835f2f6450b886715fe176c47d824d02421d141d341a797a609cc0d386bd02ea05a403f8aff146e20944c5800d114a23fa0d3cbd304e6211a0d0ca171482290c0aa888704c5064e31383a683230b245ec407f80fe010c5e9418587320ffc14e40078672001c30440e387f6038a0b8c0af052901fe2c5807e8163363c6c683c50d5a02c20a8cfc1050a3c1c31f8f1b043a06bc7e287151ec23d3c4ba845082870d1423d412983a615c2077c3ff0659038e1ea83d2810f3f3c7e084c50a3614441fc80ee80ff01fc01bcbdd08322f4c1658129006e12ac09b853d03a605d413980e280ff050c043807f17ba074c5368bd304e61af2043c07f02862f6c0438bdd17a6074c5c286f10a7a088413985090be20a8c35e87ad12e60332077cfcf1eda0eb422e866703fd01fe043814317b6003407781a303a615c42e78a5100fd03be5ec8151010e2f445ed81bf17ba14f420980ee82a3021c5ed8bd117b206fc02940ef878203ba043cbdd02862f54006808702a220845e9415181d60ffc0c88a51084207742d9832c810f2f740a18bd517a608845ee814317aa07345e88bdb17a604dc5ec8a17063214f414d82730aca08540b78173013609643d688a106c6291c27b85d11106021a0a1cbd30286074c5ee853d082605445d388d682a321940b78173087e228452584570d0a2bba0a1c14317b6292c26b414397a62f544e08ba711ad043e2f683aa818b071c0b0400d8b160032028c94102b10036010800d048e2f4a006c00d146e0eba006c0c517b600840068bdd03a601441bf83810f222f4a028c1d30b6a014416c40c5804200345ee8bd504422f4a028ca5109ad008602880210b1a161c0a8402197a20084028810f001a2f6c0c2882d037e05c40a189db08462f4c4338a17039a1d3c1388427082a0ca42b1884f070209b42cf833d15fe0bb42f085d9006209342f686e50e660314256418597aa01445e98765113105464508980828706fc4168a17078225340c7838f0f1a095c5cd8ba30dd60542087cbd3001a2f445ed802111c6130c0a183010962014408789db0846161c0e98a6102ea028426984c70d6d05c61e08644828700840288bdb021e2f440df814282c309cc4c94143929a20b44418a370de22e144f186490812123426886a714d2107442c89130fad043e5e9810f0eca2f52087c89900a300845ed800d021e2f44450864b003e2f4c1e08bd506ca161c5ee84190a7a04a40e9852903de113422a837f070205c4028401f97a2285c1e0858717ba10640e682b505ea0a2413f80bd0e02220c19b81550c3e01ac5e98bdd02521e1400f410f97b62f7429e802117a20f0408781bf06ca104c077410f8b162f6c5ee800d17a200845ea874f110607341e0829b010e2f4a077cb8511060d1442181a10a29021e2b2817302de096412289c3066e057423f405389ae26341a2401f83b20d7a006c01f001a014c416864880a7))) (q (q (ReplayFast.packedGroup 6 0x2944388844904ee022a04bc097005a008c0048bdb00422f644e88bd1142e18ac405809d00461ffc004409d813e09dc0678b9b17462f645e88a170916027c4e88bad101616341ff8bd117b218ac50b8277013a2f445ec862b142e09dc45288551126194204ecaef11ca034c04e865081a70ffc5ec824d142e2be44728651111e224c5ac81dd06a602a43c940cf9142145444180b511ca249432889ab066e08da04ec15f046d025e016802300122e9c3a78bd100422f7428b8bda80c72f6420b80d2805b008c0108bd50ec600245d38bd1101616343fb87ff005a018c52888c717b218ac50b827717b6022c2fd853d0515018e011802d00121fdc0108bd50ec62e9c2c68063118e14ec2098513017a045c27d4063805a002401187ff0fee00845ea8763174e2f44405858d17b218ac50b848b04ee018c2a0809707062f6c3e985d50c6a0e7a04bc023004227445ea8009174e16345e8852317b613b430c408b97b2093450b862b0baa056409187a080e3104c4508a7d1106033a031cbd9142e18ac5ea876300c6183c0ac80bb015e1394280838309fd018e5ec8a170c5608ac4658c9f17b500b65ee88a11315008e5e9802300121634456402397a6091c5e9802d00122e945988b3f0b1a00845e880710be20a8c14f82930542177c4328c2102de28a435e841311422f6c0a78113004614ec2d1854d0216025c03185d90c96182c04583d515022bfc11a846506e223cc25b84df05ae061c225409797b60084004802d167e16345d285f105462cc414f85df029e05644328a2900e22cf40b78c210d7a044c4508bd505420a4c5ce8bd10e1e2ce407180f905ca2bfc07c809d012d038e20985a30a9a22845ea808b0a2a18c457c8a250c821bf2045c0ef03ba022c071411397aa2f440a5814282171464201867e81f32bfc01e88630d4623dc2e8810b0b21025e431869d11ed01c6016800900422f445988b39167e2cac2c68bdd15fe2f6c2f888a105460a7c2fd89d30d822f74265815910c6113a01cc5d702d500b65e9802d17b62284004858d00422f444568bd50be20a8c14f8039034200b201cc4d7170a1bc45288ad501f21f14463873901ce18d4312402d97b62f440108bdd0a2e00242c688ad17aa15c44ed402387ba09f40c6400997a600b4010811300122f6c4ff84bb0b1605d40d84009822600e45e883c1005a00843b78bdb00462f6c016802102262f4401c891f17ba104c0b385870012155c11d81508013247c5ee81670ede2f544168b7d0bf60a0445086690bd200240a14023812e01c401184bb110601542d682d30bea16940558281114227bc49183991231059e450864b11c2050c1bc8bd482a322845e8880b17b2050c3158a17125e01d4334414f97aa18d43dd837c82872f6450b82188227044c1238bd28227235c016407d9496124a016c58b114200e40168bdb00fa044c4628021028627fc441845b17b22f4428b801e82872f6c01c888308b600b45e8807d022623145ec80210a2e274420c801f005104365c286f1105a106a014cbd9049a043411b87a10052048e2a088ca8227118c5ee40bf9106116c11383c10afa056405f81b51476169c4d3899f10e61c442fa40bf9106116c2be841d02b22acc4d281b48013202c004836080fb2f6c5e88021005a202c01c88a1017e0f045768a5b118e2f6403e814317aa1bdc21b88df01560a6c2ff410d97b218ac50b806b17aa27fc01481bf0ca2216c12b40bf91322f7203ec80b08f612041b0402d97a6091c450807d0b1602fc29d802c817f0c845ed8bd908ba3d247ad858b00723fc45e8802100fa02fc7e08e7508a23c4c77e81f517aa392422f800b05d61564195855d0be20a8c14f8dfb0b6212a40b38de9130a10042bd863f040a062408687ed0eb23dfc0a8410d9afe043205fc0bf118a145c5ed407d97a60c845ee8bd517b6276c03e8bd90b1615c206ac03d094e196c2cb40bf914207b203ec32117a2285c5ee886715fe282c45087bf00422f545ed816d0ce60ddc06a4039829e008401c80bf0a062f6a01ccbd30316053c05f802113a22f44405807d142e18ac2c58bdb0302069c0d784ab083205d4186822f118a1324297803900d60b5c09185c7069e150c13e871108fe064c2458437022602ac3c941af834e162c5ed81af0a760dd43d6847a835f27440c0887317a213044058a170c5601ac1ff81430caa0d4421b848b04ee02ac2e287930c8606bc23981590bda1abc5ac86e710021cdc4188748835f0dac42a88e515d9069e2c58bdb17a20e0c0d38419061a231450183fd0071069e4e88bdb12b20d1423d418b817e00840a789d117a2202c5ed816d97ba219c5b08bd1142e18ac57f8181024628dc191836912b227f20a7cbd3064201f601080bf00fa2f545aa82a50d8d00e60ba84ab00721662069c46109c901f60c58bdd17aa2f4405f8021029e10642c3830d00fa202c4e8876302da20b41b0865517b6034c5e9414f8b16069a069cbd514ce0d14069407d861a161c5ee8bd517a2285c010862b00fa00845ee8bdb035e2f4a03ecbd3029e05d453384ab0b32281c378803905ae01f45ed8377170a1b6431a82610ace07dc1a241af8b0e2f540a78a670be222041518b850de21b6431a8637131e293c06641a780422f545e880bf034e2f6c1bb847b068a174423e41a7817e00840d389d117a2) (ReplayFast.packedGroup 6 0x24ec122891d0aae17ac00a40af84b21e5c3af812d09b6251408a406397a2202c43988011736067c5ec862b091602bc1cc8615027604d403188330d420462057c87305362f445ec862b0b16202c0038433001610dc04383ab02be09645e9817308f1002e05580af0bfe002c08c408191060202079cbd500122f6c0ef829b110622845e88bd90c56162c0038a37044e2d844c083e509221fdc5e9863d02362074036891d074a0e6412680f308660bf41c080c482372f645b0862b101608dc04381550a6202ac2248159048208c2088c58b03be07345e940b592b608dc52786ed05de1f9430b40a583be162c297882911062f64245853d0a0e03fc05280b5073217e41c686e714e62b0c41b40b597a22f64315800707961d841f086af022205e4031401191060cdc1c5400980222f6c5e8811b094e002400380b5068a030c09040b5816a052c5e940b580222f6c0e980090a7e046c5e884a7146e0d6445e8bd3016a09cc5d7826102de05cc11481ef09ad052e003800902362f6c5ee82d1097e2f743788b8509ae15b43534121944e1bba05aca3715d1004608d8bdb0012001c1ed80b506ea162c15f80c3022e0f3445283990c2a220c13c807b17a6220c2c58b85064217c415186f10bd61f1431a8637068a135c421841d02422f743e5853b0b160dd4003831714be11a40084143892619342fc413f88260ca2091c493053903ae0758bdc82372f4c1908bd4822f0c0c1e4411597b2094c126834c822717ac24b400983a62f645ed8bd300120c845ea8b850de2162c06785f10db20a7c31b80970226162c003809d09ad044e2e58344801300245e9408b800e2f445028a190b16266a004c58b06422f543b480090d2a074c067400997b20c845ea8bdb11061e9c52582b9172a2e743b48b7b0de22f440898a1101160a8c14f86fd0012056432085e90ea5044e5ec8bdb054a2d545e8862b04a617a41908bd50b1627840e985f08117162c0038bd1144217c428f81e50115043601e8a370861005619b82368023004400a83b4821716545d583c681f321bc5e840ef838e0582071c7630219034e3c681ea80e3162403840cf905a281a061c58b034502fe00a81da81772f6c513863b17aa02340ac887d092e053a05ac1e503ce1c0c15f40b192a6224a028c05117b101c62118070815b0a9451f8b51174e1cfa04ecbd304e6074c5ee82c7082614f42a88a6d026e0e0414386630ebe054c22a8534812f25342f3405f9746017a045c7030555021e11b87110fb1020e0038bd1142e0f5a03ac8b1090501c617c8a6a80bf28b419a400783a6001a02ecba706c100c616b89ca805b1ba45c28029957a28dc35340238e921ce2010c8a1050217fa00fc0bd022d002e3fb8919074900265ea87690dfa210c3db8348800f00240118bad00460084004858d003e002c5d388c717b227440038bdb13fe2f4c2a1847f02ba0b641bf81608017001c3328f7f00b6019c00f83310ac2008c004858d00423bf46b481f517a2294420c8413083e10847f88fcf174e2e6c5d186e717b623f44298fc115862b247ad850d00161b9c42980e713fe150c5e9858d005a00a45ec83750612205a016c7f70e71002e26b84931afe392c6f4824503f2002c10083750af2103c5ec8f490a6e12f422e85cc80532f6c5e8880b0c560604388811b0612206402e401f97ba2f440108bdb0a2e001c01180090b1a007c5ee8bd10a2e294447e858d174e15c200fcba70b9d001e0118009174e00840048023000e00b45ed841917a2202c2c688c517b218ac50b8071005a00240148bd1000e23145ec8a17004218ac0118bdb0062202c3f984fb00be007a038c277035a022c16c8383065e08f4056405f97a2176403a84f501061cd2014c0210012008c003802d17b623145ec89d117a2285c31584191016163401487ff04ed00c6003802d17a200840118009174e231428b8bda805b00240118ba717ba2f440108bdb0a2e00242c685cf17b62f74018802d000e00242c68bd10042145c1ba82710046017c4418a51049e12640d48071058602ec05782fb09d501c61e08227017e056444e8689022a06d4439861d134226a40fe405f800e00242c68bdd17a200845ed85170062173c004802317ba16345e880210a2e195432c85a7044e095c42e86890fe6220c405849903520b04492892b17362e8c56e849b0912166c1a183230bc20c7c0ca8751051900c6004858d17ba2f440108bdb0a2e173c5ee8021004600b400380090b1a2f445ed851706ea09c41138bd3061a0ffc1e889011016294421688170f2a27d44f689f306aa055c0388159022a02f4292839112ee0dec0bb815b00be00c40aa85e1027d01c616180bb02e100b65ea8bdd00e200b40118009174e16342b8407193b62f6a016cbdd00422f4428b8bda800f2f440108023101600242c68efd1ad207d47f88ba7175a2e6c5d18f7f005a025c1ba809d118e21d42738bdb1eb6294405e8555000e025c0118009174e00b404e858d118e10845d68222800f3c4c22888a11132145444184b50fca37a405882e3095213cc6bf820108b2114c29b855909f637ec3ff88ed00e202d472587230c2a394c7078399144a07ec06183cd047e2244783848707d60f540038086813b2f74450898a812f008c0048bd10042202c2c68bd90c56285c4e88bdb030221cc04b8a4f068a)) (q (ReplayFast.packedGroup 6 0x28b44d68ac108c20eec197408797b20a945aa8495050227bc33485e90bd608642a981550d32100a041cbd90c5227241d340818b1e1ecc28789ee80f725a4046407781361a1c07c40738f5202ea037c63d19020222036ca270181018e31a84fc805300a45ec406187e61f84301405d8fbe2f7201fcbd30b1200b2018ca37034900b60e984cc8053280411c402589de00c4358401997aa2e143788635029e1f1451a401583a60982008c3d90049002e0048bd10032002c302824717a5002e00580090b1e001c180898680170044004858f00322f640e9801517a62f6c3788009019e002c3ea8096802300242c7801903a600440058bd280332f5400ac0090eca2f4a008c6f117b62634416807900221ce2005c27302ea0982004c00900fe2bfc51b851480132f44004800b0c0a2f542c5800900162eb45ed8bd1116a238c00a8bd880232f745e88bd9037e0d145c28763000e07a4353841308ea039c20d811d00ee034c09c853d050d002e2c5800917b62f44405800700160f6c1ba81b7022e182c21988a505fa102c1cc80191106067c13c861500f617ac0088029146600b441686f1170a0d845cd857307da1ed431a8637068a135c421813f112d00b62c5800b000e0dd40db82fd17aa2f4c0a380c48053002c1ba858b00122f6c00383db036e10cc1cc82790bd62294441801905fa045c2058bd1101600a402e8b850ee206141a289ff005a124c09f8bdc8053001c2c58009001606dc4528bd5002a1fdc27d8bd50012001c2c58bdb001606dc452837507b610cc1cc82790bd6004400c82fd022e102c5e8880b10022e9c17d8883030a1b9c014873917ba139c06440159302296c4f880ea802311dc248400b8012162c5ed8bd117b218ac281800b105a1d8c3788b85037e00fc4ad8c9f12aa005432c87ff003201cc323834501a622943b98bdd05562c2405a80110d4e13b428284750f16020200ac0070b162f644ad8433073212bc5c286f10ec620b45e8862b10160d845cd801517a2202c1b08bd912aa327c4ad81bf170a18ac00388a515c20aac04f827700de08dc06987070a8604e45ee80e310f62774421841308ea047414b8286802b287c03180150c2a15cc282403f80122f64005803f0ffe00640048bdb17a206fc5c285030b16001c008810d013900fe5e8800910162f6c5ec862b00160184031836117362e8c0df8b850de220b40038883069601b401f85eb103a1cf45e985e103721f340b4819481030abc222403f97b6220c5e88009037e2e142c58007068a2bbc0f486a7161210745ee841308ea111416b807701a605543618bd302be061401f406d91062e14378882d08121ce44c6834515de1a9c09e80e706ae18bc0c28027144a02ac48c84b280c709dc045808080c32f64416806100c62f440df8b850b16001c441838b02be150c5e980e3045a00fa031cbd1101620b41b0806115c22e1437884090e72220c35389131361018603c804317a5002e003800b05ee2f54088400b8012228400c800b00862f4a00ccbd10cb219541a28a46802b220c281858b000e256c4aa8433073224742f588730169002e5ed888311422f540ef800917b2140c2c5800701e62f740418c470016256c3d980148017001c04182fd188e2f6c4508bd50b16002c40e806d17a609e43d9838101dd002e5ec8bd1000e020c623830301e62f74004880b17b618ac450808111062f540ef85030b16002c526872701220b5c18c82b104b21ecc122814280172f445ec800b1436284404180f317ba00244058bdb0c5622840408bd50536067c441887300321fdc4148aed0f0e05540438449015617fc09d8a7300c21184274811f121602940ac401990e62f540ef829b17b2140c2c5800717a2018c5288a4f068a021c0ae80ab0e06006448c83b905b1006639886f300322f4a031c88317aa077c2c5806307320ee449d82450aae048a031c00706062f542c58bd1086609640af8155010e112405585ff1232078413c83a9136622da005c00701060bf4623830301e62f745e8800910162f6c5ec862b114202042c5809f0bc2002c5ec8bdb11422934393885a8017002c0368bd304f21f343d98381015d002e5ec80090916020c0798bdd17a2202c5ed862b11422f540ef829b033e140c2c588730a7a002c3fb88290f0e1a5c0aa80870772112405589190bfe04d42dd811908c20292005cbd90012122c5e8880b17b618ac45080f317ba21cc29e808317aa077c14d858b1002018c52787ad010e0ee4005406391422f545ed800900c62bba052c0d10ea9020e0798bdd17b6220c4508bd503be00245ec85030b16020c4ad86790029020e0798bdd17a200244058bdb17b218ac45080811106162c003808302b620740368bd30bc224743e683990cf2029c1c0837f015d020e0798bdd17a200244058bdb17b218ac450808117aa0a6c0cf88830a06001c04187f70fe220a4576878715d2266452d8a4d068a021c22480ab0bfe04ec0528a1114360b9c0308a730e41029644181df17a22f64315858b1016029429e8119029a14a407f86b50aae0b12041cbdb17b222840418a4d0e4e216a041c00917b62f540798bdd17a22f64450829b1106140c439808314a2293c1a28087089202ac2ff8a1703be2f445ec862b0b16202c08c853d0dce141c07f87390aae0322041c00917b222845778082802b) (q (ReplayFast.packedGroup 6 0x128c5ea82a303662f6c1c0838306ea074c13a802503ba167c38183b90036007432580050d9220ac2dc84910ef20e8a002cbd30e362f6c5ec824d005a0564140800510c2035c2a0828b004e02ac31b80fd0c8a090c5ee813100c200ac10d4025804a2f4a019c7d500632f6c02981b2805b2f6c5ec87a70c6a009c05e828b0aa215045ee861b0c8900962c58713053e096401a88a105462f6c1ba8bd907061afc35d803b0bda03a41d2863d049a2f6400081d304ea1674048871b004a026c31380de804b2f64277836d12f22f7421a8024802b0064004800b001a29fc00a841d17b6001c038876517aa2e14378846c802b016400a40298cde1cac0a9402196fa2f6a00cc00b00fd00565ec8bdb12a62f44502800b00fe019c03480508017002c27d401397a601040e185b88003162c27d8bd304f60004009801500320e0c1ba838106fe2f6c5ec875f005a2f544ff876307861f5420486490de22e1407181810e7202ac2f68021049a0c9c002887b10c200a41ff80fd0f6e19440cc840b04b2090c1f48a15141e0e8409681bd024a22841f98aab15da2e8c1a4402f97b209340ac86b1000a090c0c1402d97a600641bf838104f621b2014c30f02b6043c35d402197b22f7436685c080332f6c27d80010052182c1ec801917b200540098bd304f6140c016802f000200a40108bd2805f2f544ff83c30812192437880e3015617b439c80050daa0ffc31680f501fa21d412d802f008a032c06382430f3604cc0de88cf096e0672010c60b04f60ffc21e829b11fe05bc010402d800200a430583e30f1200645ec801317ba28dc1138b6100622bfc433817b017208dc457803880532f6c00c8bd91402005427d801312a600b400c8bd90026140c5d688ab00522f4c13d81df087a0ba416c402d97aa27fc1e186490c6a19da014c013175a017200cc01300021b445d688ab0fbe2f7429d8019061a183426c8a5b0a45006600083df0f290056009800117a609ec151882d17aa1b541ff843d02de2f6c12c801917b200544a988930042182a00ac00117a6004c36a882d17aa09ec21e816f04b222843fa88230fee077c5ed8019002a1e1c5ec82e9140620c45768af910522c0c20b853308fe178c12283ff0d62026c05f81dd078e121413485e50051008603d81dc8033023c349401597ba262a009c1d3005a2f54010801300022f4c13d86ff04ca1af443a80cf017a00cc27d8bd317b6004c010802d0dfe10340b9801504f61af443a80bd17aa033c132828f00020ffc14980190de2192403287390f8a02ac07e810105fe00f4083887503de08d42a084b706b624dc014403d819a294416c40338c160ffc47f81dd0de201943e280ab0cf6138200acbd5019e0fd400a402d90422f4a010c1d317ba2f4c26688a1131500564638a5100320332009cbdb00022f4c13d809f002600840168bd50ed2022400a89d302e6033c20582b70c1a1474153401397a609ec04f8bdb09f6004c4108bd280272f543b48b7d029e00840098bdd085e00cc528851d0826033c2a7403383a62f4c13d809f0ed2000410f80cf114200ca016c82117a5004e000821f06b2182c009402180022f643688ba5007e235a009c03d017100060008bdb005a27fc450802d17aa0004416802106ea2f6c009402d97a600841bf83810ebe09ec21e4021914200045e9827b17b600844ff843d1046012c5ee802d0552082403e402d93fe24ec05e855709262944409402197b622840008bd304f600b4010843d17aa20b4009402197b600b4450800117a605d40b9825b04ba01cc416801309f62284000882d0c7a00b4037883d0466008403480e280e7000412e825b17a605cc0ba8bdb005a2f644508bd50c960934025806f107a02f42ab8883066e01cc1cc87b300f6270c5ee407b83c602a407d4073871a26dc11b406f8df6295c043404b82ea22844b0402d914213ec0008bd304f60f7c3d9802d087a2f54037867f00d2038a016c3df0f6622840008bd302ea05bc0b9825d005a2f543b1867f029e02f45be883c805b25845ee84cf011e24f2000cbd300020e041bf81d3145d000604e8bd517b602940e9807b014e01ec291854117a609ec016807317b62f6445084fb0c9602745ea803d0a2e219c0008959046e025c02585eb0dca24a4048819701060424108817c800300b45ec8bdb129a01cc00088a1013a2f5427d86cd0066044c04840a790262f72039c2a3053100b603d85d280032f6c04e8bd50002254c4f98bd9014a228403d802d13022f740e988c6805b00b45e9400197b602745ea80a5014e13ec04e8bd517b62284513806f00f601cc05384fb013a2f545ed88a1144e01bc03d8bd304f6075436f8267081a1bfc132852302e602bc5ea8bdb0002048424b40af82a602bc5ec8029092a280437287a90db216a4055885b0c461382039c073017a0c1a057c3df035614ec0728bdd01aa0512039cbdb13a6289c0a78072814f0a8c14c40a594a2160203dc4fb17a609ec04f88a1014a0aa404e8bd50ed2029c2ef8a2914662f6c31e85fb02b221dc03d80330e35029e1518298814b2f4c0ba827b0029027e28f86bc813b20845e9408d94020232048c8a1074a2442046c9690e820c2a044c7690f72058c4e98b7d05460df41ff899080272f643b186f1170a220c1e183270026053c22d87b70f7a249420d84f9144a) (ReplayFast.packedGroup 6 0xbd3001e0dd4000801917b600140e98009000e0c04005858b00861d94135800d17aa0a8c1ff808b00e22e143788003146e0332007c01117a6003c00081d30012162c3b2826b002a2f5415180788023010c5e9400f8002001c00580c3001a010c5e940058002001c0058bd9018600340218bd2800300040028bdd1142262a001c0b317aa02c431a80b680032f4c3b28bd5000a2f742c9858b03a62f4c13582a102ea134c00184230002284c29683730022131c24f8bd3000a2f744f5891f17b60c4c18a88a500062f4c000858b1426108c0e9826b05420a8c0ba84d302fe00145ee82750a46148453081290a7208d41b98bd910ce2bfc4a680931296290c00783f112ca16840e2815303e21cd2008c58b0a720f9c04a400f8006000453f858b03a605d4211826b000a2f740948bd90126252c52188a50c9627ac1e780f1010a167c017802b046d0006211858b03a6003c0028bdd000609d400883b717b610e4009830d076e00044f5858b03a609ac0028bdd00062eac02b836f00aa037407280850b3e057c04c808d17b1004e29181290a822f642d58a0100ee0c6a008cbdb0b16074c13582a10eca2f540ba84d3000a2f74001801313d61f9c3ca8bd907b202b400840138eca2f542c581d30846000c2c1826b054205d426989eb000a2f7444f867900260f7c1ec83b30c0e2f64008810b00da01d4026808c8027162c0e9826b054205d426989eb000a2f7400183d307f603b4008805706de0372008c4230a46298429c8164801f00145ee800303a609d42c583e3060216fc1e98bdb17a605d43b2826b13d6011c3968bd501da03640708593041a015c0f74005801e00144f58bd2800b2f6c00780030b16074c20c82d9000a00040e9827517a600dc09b883a800b000c2c581d3001e106416c800517aa1dec5e9800517aa000c2c5800103a6003c20c82d90042202413a86710956086c3418bd912f21dd4152858510d61b7453f80111432016c040400f800a003a008c9c517aa06ec4f4824c801f000429e800303a6162c3d680110006003c0218bd2802306cc05182990546228423d898b15de2f4c584871d0ebe04dc0b9841f088e270c3408457167e28a2007c53d0b16074c3d68bd5099e11ec404833f10ea1ff400f40058006074c2c584a30682072c002858b0946003c0ba8bd2801f22844b04005800a000401b4005899e270c34f400386fe0e04001875f17a5000e00183e3004a0e04002800f003a10a42c584a317aa1c4c150829303662f6c1ba8bd903a62f4c0a08255008e130c5ee84b9015a16dc0828be701b2238c0504003800a00740008275000600443a188448023000413a837517b2001400e8381001e10a400180170b161c4c14f80250022128c5ea82a303662f6c1c181d30026286450b8485142a283c1cc80ed01b6006c2a0820d10d6138c4e489c70de6017c011867e8037001400d812b17a5006e00081d30b16128c5ea8381000a003c00e842917b60a2c1ba8bd904ea000c00b871303660e0c271801b024e057c14f84a305462f6c5ec8275029217ac2f4894d0059006e2c5837517b2000413a8005003a0e0400784290006005c389829f03a6049c0af84a3054606cc1c18bdd029217ac2f4802d003622743fe803715d9005e16b886717ba14f400b812f070d004e2c58713053e001400e84a317aa0a8c45085d711f60bb41c0800f085206cc1ba8bd907062f6c5e9894902561bcc0a487e10e72242c483874d12290046001802507020014007801d0852162c0008713053e128c5ea82a306ea2f641c1827507fe22842428011031e2f7429e8017025e0e14221884501ed00465ed8929121a242448782bd13920ea2001c381000a003c00e842903a6162c01885b70006009438984a317aa0a8414981b317b60dd45ec801103a600141c0800f003a10a42c58713053e0a8c13a802708de1bcc0098738804f00941c08005001e0074214858b15fe0dd45ec886703a6049c0af8713053e128c5ea82a317b60e0c13a802705161504014858b09462f541c08005001e007421481b30ffa1de4015838e805300a437283ef0bde0c9a014cbd910ce040c0018bdb049a00a40c8886b0d120122013c00302be128c5ea8275004e1b945e9812b0082066c0e1873880232f7429e812f08de154414584550036111c34287fd0ff60ab425087ed0021009e5ed8bd9049a00a431780270d120e6431a8485077900c6001858b09462f540d98bdb06ea2f64010877b003602b45ee401b804a0e04002800f003a10a4000858b09462f5438982a317b60dd45ec838306fe074c097846f0db61bcc193824b037601b400d8877045a28641e5402583a6001400e858b0e260a7c2518025036500be5ec8867001e10a40e9812702be1c4c14f84a305462f6c13a802b129a00b65ea8bdb02aa1e3431b8471005100ae2f5814912922f4a014cbd917b6093431b80270516150419e861b005d00964528381001e10a40af8bd517b60dd45ec83830faa009426c833317ba1544235846e804b278c027889b17ba14f4237846b0a52015414186fa803b162c2518bd517b61c4c14f81b30faa00c200dc00f17aa00040e982750a7a04bc0148217013601ac2ea81bb00c500162c58713053e128c5ea81b317b600cc450825902b6162c0008713053e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48800000a000000094004000000000080000084000000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48800000a000000094004000000000080000084000000820000084000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48800000a000000094004000000000080000084000000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 86, 91, 115, 158, 170, 172, 175, 205, 207, 231, 235, 238] 0x48800000a000000094004000000000080000084000000820000084000000 hsat ?_ (by rfl)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 119 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
