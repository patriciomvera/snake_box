import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x19a324628c3)) (.fork (leaf 0xda1a432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2744a815) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1422741081d)) (.fork (leaf 0x1d62b45588b) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c54869)) (.fork (leaf 0x10f18d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x4f01e)) (.fork (leaf 0x1662ac51883) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d234464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021e43a869) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15623c45883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xda1942682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1c22844f899) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1a433863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1161ef)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba15426845)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe61ac31823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a228448889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61d439833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a432849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846e8a1)) (.fork (leaf 0x102a03) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239c638a7)) (.fork (leaf 0x19224444809) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21d439855) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1da2b45288d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10e1e9)) (.fork (leaf 0x11518f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c63897)) (.fork (leaf 0xf61dc3a873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0x12689c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744d895) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ea2d459895) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15a2744888d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e899) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xda19431845) (leaf 0x120890))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc31853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xda1341680d)) (.fork (leaf 0x1d22c454889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61b43582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1da39452865)) (.fork (leaf 0x2022043f879) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3a473867)) (.fork (leaf 0x18624c41803) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1111f7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca334628c3)) (.fork (leaf 0xd219422825) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1be36c698cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xde19c17827)) (.fork (leaf 0x17a2c4568ab) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xce19431823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a472869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1b235c63857)) (.fork (leaf 0x1021c436869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6604c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1d636c668cb)) (.fork (leaf 0xd219c32829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0xc217c2d84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2444688b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea354698c5)) (.fork (leaf 0xe21bc3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e2744d893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc39867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xde19c27847)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b859)) (.fork (leaf 0xee1cc31833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x15222414809)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61bc3686b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21742681d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x11e23445883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x110a1f)) (.fork (leaf 0x1822844f89d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10e1c5)) (.fork (leaf 0x1ca1d432825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d439855) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c456891) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1a224447889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61d439863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d452825) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x116a2b)) (.fork (leaf 0xf61cc3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d452895) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021842f859) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744680d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1a232462889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12581a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19631c61883)) (.fork (leaf 0xca18c22825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2744c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be3746d8d3)) (.fork (leaf 0xe618c29833) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043e861) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ee2e45b897) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x18622c41803) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16e2644b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23a472869)) (.fork (leaf 0x13e23c4580f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be3646b8c7)) (.fork (leaf 0x108a0f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc214427849) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a433865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742681d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x10f1d3)) (.fork (leaf 0x1da1b42682d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1942a845)) (.fork (leaf 0x10e1b1) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d89f)) (.fork (leaf 0x103163) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d632c5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x202384688a1)) (.fork (leaf 0x1021f43a86d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21742a84d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d239c53867)) (.fork (leaf 0x19226444809) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e899) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ca33462845)) (.fork (leaf 0xea19422825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x14224447889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1d439833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744d88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2e45a895) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1be17c2b84f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023c460881)) (.fork (leaf 0x1822844e891) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62744d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1dc33857) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea19431825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xba1540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233464851)) (.fork (leaf 0x1d61b43584b) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043f841) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2e45b837) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1a432825) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239454869)) (.fork (leaf 0x11018f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021c434851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x73066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a433849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744688b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1ac3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f821) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1101c7)) (.fork (leaf 0x1ce19c31827) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1a432863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61dc39853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b435863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba1542681d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de39c638a7)) (.fork (leaf 0x15623445883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x14227c4e821) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1101ef)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d432855) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e22c456891) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619c31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a224446889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc31833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d21c434865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61cc2d83b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2d452895) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842c821) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3544a855)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x87)) (.fork (leaf 0x15629451883) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238440861)) (.fork (leaf 0x1762dc598a3) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca19431825) (leaf 0x121812))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043c871) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1da394668c5)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21742d855) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14622c41803) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b435865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215422815) (leaf 0xda19416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b235c69857)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5702e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e434859) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee39c53867)) (.fork (leaf 0x15626c45883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfa1b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4c821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xda19426845)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc39863) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846c8d1)) (.fork (leaf 0x104a07) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c63867)) (.fork (leaf 0x15226444809) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e4748d9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1b432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2944682d) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45a89d)) (.fork (leaf 0xe619431823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c63857)) (.fork (leaf 0xee1d439863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21a433849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2744888d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023f460881)) (.fork (leaf 0x1422744c821) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762d459893) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ca1b432863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1ea39462865)) (.fork (leaf 0x2022043f861) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x18628c41803) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2b45588d) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac32863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239464869)) (.fork (leaf 0x10d18f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c436831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x6704e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21a433865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023e440879)) (.fork (leaf 0x1722d4598a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2f45d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2744688b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc2782f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844f821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10d1c7)) (.fork (leaf 0x1ce19c31847) (leaf 0x124818))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xee19c2b847)) (.fork (leaf 0x16e2d459893) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219431825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16626c49883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61dc39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x19222424809)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742a84d) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13623445883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f89d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10f1c5)) (.fork (leaf 0x1ca19422825) (leaf 0x123816))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x10d1ef)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d432855) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d45683d)) (.fork (leaf 0xe619c31843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d21a433829) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842e851) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19a2744680d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3746a855)) (.fork (leaf 0xde19c2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7)) (.fork (leaf 0x14e29451883) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1b232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12589a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62d459893) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec35863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043e841) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2e45b837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee2dc53897)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14624c41803) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43582d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xced96242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xce19431843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c437851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5d03a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219c32849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10e1dd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45a899)) (.fork (leaf 0xc217c2d857) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2444688b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1111d3)) (.fork (leaf 0xe21bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f891) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xee19c31827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c4778d1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x10c163) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a625449883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc31853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x104169) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1922a444809) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca1d432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1422644b889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xea1cc32855) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3b47586b)) (.fork (leaf 0x16224447889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10aa13) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1762744d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d459833) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d432863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a25449815) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61ec39833) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043e879) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1722dc53897) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2681d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3a473867)) (.fork (leaf 0x15224444809) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43584d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca334648c5)) (.fork (leaf 0xea1b432845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d439865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea15422815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619431823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x11218f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433829) (leaf 0x12681c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2cc52895) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe17c2d857) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35469855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844e899) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1111c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc33857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d459833) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xea1b432863) (leaf 0x120810))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61b43584b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3b472865)) (.fork (leaf 0x2022043f87d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1de39c53867)) (.fork (leaf 0x13623c45883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce324638c3)) (.fork (leaf 0xd219c31827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x103145) (leaf 0x1121ef)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac31843) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16228448889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a432849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13583a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x10218428821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c64869)) (.fork (leaf 0x10e18d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x4e01c)) (.fork (leaf 0x15629c51883) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x106a0b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc59893) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea1b434865) (leaf 0x121892))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf616c1d81b)) (.fork (leaf 0x1762b45582b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043c841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3946a8c5)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e641214349878e0f0c100434583662d0a19ccacf15222c7a195cb4f15962b9c1904327904e1e6c43a432590a221645ad432395aa2b5c1cb432195862d3a18fc5970b050c763768b3e86272574189431b935a26945ad431392c2080a188c6f1167d0c3e2d98580861b0dcc1b881fc861701ec072430986ce0d940fe430786760d0410042fd9fd63fea14ec29d1c590bee14e8e2a85f30a7471442f3853a389a178c29d1c4908be1178d4085df08bc69f42ed845e34f2175c22f1a750b7e1178d3884db09b469942dd84da34c216dc26d1a5d0b661368d2c85af09b4695426f84de3452165c26f1a250b261378d10858f09bc68742c584de3432161c00b1a090b0613d8cb4857f09ec65942bd84f632c215dc27b195d0ae61358c9284e709cc64142b784e6320213ac27518e909fe13a8c7284bb319413f825d18ad0ad613f8c5285672cf445442b1967a191a157cb390c79048e59b8122811b2cec04642ad8d8e20fa154c7250e4e2d6a153c88f146a27ea151ce3f1c820a7e1598b4a853b38840008e228537206c40e881f1042080c47b88fb16b50a1e0d78b4282832cec1328140850701ec03a427d9916323413bc681168909be68482091a1509b66938d2904cb1d8c5a642399a2e2e1468c42359a863514119c17b168508be69a82131a6d042e67b8cf5199e2e04668400b80163394679400b8506042c13d8cb704f232a413b8c9904e6322411a823304720994136822f00163fe47fb8c188017002c613422f845e30d2136c26d187d09961328c4c847308e462e4233846631b211ac26f18f5042e13d827904d609cc13a8ccb199a32ec65a8ca5194e327464a8c8318ea09f412e823518aa315c6288c450216310a13ecc6504fa3182141c27b04f209ac6708ce3199e33441408cc7196a329c6498c8b16ee3232140ccd1199e32e45be8cba84ff09fc6208205188509fe11a8c4484fb1c045a0427b99560834656427984d609dc64b426b84f209ec135825d046a319c6348c6118aa315c6288c450212310a13dc27518ed09e61398c8484ef09dc13a826f18f109de1398c8684eb31bc0018c7084e731f41038c7e84df08cc1358c6a846708e41198c5a8473099411c8c4a84cb09b41328c3c84db09b41378ff71fea305a137c00b184909b61178c3284d708cc12e8c58846708e41198c488473099411c8c3a84cb09941358ff51fe63052135c00b184509961178c3084bb08cc11a8c46846708e41198c38847308e412e8ff31fe2304a12ec00b184108e61178c2e846b08cc61b823504723fbc7f68c0e8473002c60e4235845e30aa119c233046a3fc47f78c10846b002c60f4233985a08be59d8c2880172cdc60d400980122f3c005422780122f34005421980122f2c005421780122f24005421580122ef4005400780122e7c0054005800a2dac0034213800a2da4003420d800a2d9c0034003800a2d94003400180022d8c001420980022d84001420780022d7c001420580022d740014203967a2ce45ab420196762cdc5aa41ff96722cf45a941fd966e2cec5a841f980162cd400441f780162ccc00441f580162cc400441f3964e002a0f8cb1d001507be58d800a83db2c4400541eb961e002a0f2caaf0015078e556800a83b72aa400541d9954e002a0ebc9e3001507564f0800a8377277c00541ad93ba002a0d5c9db001506a64608006832322fc003418f917a001a0c6c8bb000d062e45c8006831322dc00341879166001a0c1c8b1000d05fe43e800282fb21ec001417190ee000a0b5c873001505763b9800682b71dbc00341598eda001a0abc76b000d05563b4800682a71d9c00341518eca001a0a7c73f0005053639e800282971cec00141498d42001a0a3c69f000d04fe34e8006827b1a5c003413b8d2a001a09cc669000504d633380028263198c003412f8cc2001a095c65f000d04a632e8006824b196c003411f8cb2001a08cc657000d045632a80068227194c00341118c46000a087c6210005043630e80028217186c00141098c32000a083c0070c2e0012082c0070c2a0012081c0070c260012080c0070c22001207cc0070c1e0012078c0070c1a0012076c0030c160002075c0030c120002074c0030c0e0002073c0030c0a000206fc0030c06000206ec0030c02000206cc0090bfe002a06bc0090bf6002a06ac0090bf2002a068c0090bee002a065c0090bde002a064c5e50011030e2a58008818310ec00440bd858e001205dc2c1000902e615c8004814b0a0c00040a385020002050c27f0001027e13e8000813b09ec000409b84f2000204cc2750001025e0ac80048127054c002409182a20012047c14f000902160a680048107052c0024081822a000203cc111000101ce087800080e3042c000406f814a0012036c0a3000901ae050800480d30274002406781360012031c0990009018604b800480bf01cc000405d80e2000202dc06d00010166035800080af01a4000405580ce0002029c0630009014602f8004808b016c002402f80ae0012016c055000900ae0288004805300bc000402780560002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd642cb83df1732162a233c3df169d04fe104813e87cf28c4519847708cd0f8e103807b06b601d21e7c001079d0f8610383e0801300241f14375969e0dd418742c9831e06a416483e68bcb01ac03083b68bc32cfc3758bd90621175e4cc8be5134109161208b8f048916165a7858b1732161209dc13b1681029e10680a68b1316245a745818b022d3a2eac58b169d17263f38b448b8b1f945a245c3800e21d22e0c00110fd085e10b8ab08b7f28b45a645bd944e2d322ddc219162916e65128b4c8b6b28ac5a645b1844e179a2d7c6e9167d16b63758b3e8b530834353408d88220232142c0010509169e00186648b4b08544f341178412045a220c2150881167e10987748b33081c03a40e381c62cfa072c0e5167d00c61028030836b06d45a142cd800a0b322a7c2170a9d06c60d88b4280cb000c032459384121d0a138c00704e10cbe1978b4a8b0f089c58f4337866e2d2a196c32d1695160e5618b4e8aff0024594457795762d3a2bac7e3168915b65628b4e8a9b2b045a7454b957a2d3a2a4c583169d151e3878b408a8b081c336453f8e262d0229ec709168114ee3888b408a731c345a04537801217b2164cc0311d10af6545849d13ed09d616482bd19fe34040858b4119ca33a466a82750a6732e43658cba857b339415e443f9dc610fc772453185c60ba40fe4175968605d409b82868a5f265c601899c8a5b2d0c09981bd0371113e22781fc8a5325b44b98b5a899f133c63142bd857a33b2261c4c31f7d14762618fbc84fb09f464744bf897e327a28bc1c5168514565a2881f0fcd143e7cc8a971f35141674983431d2913fe6e488231b9513ee5a2881d0ea21faa0a8cb45103a1fac0a8881489f327445a044f591a60b944cc44f39c0e135c70244f19bae37245cd8dca89df1044045880c89d700041ab84b489d30d54203839e836f06dc5a144e7959e2b2c5ad43638d220d8a272c53502ca140226ec8cd0c5e239226dc7790f0207fa26ccb170c7d135e4388b4089ab094412044d384a20904268c1e903ce07f2199c6910e110b0e1998b4a857f1e0c3c281fe857308143124281968a1fac5f587e684f71d3c3f142798102028c0fe426f8ebe2074408426d921a24240ff426b878a0f045ac42399d260d4474a422f9336301c4cb400b84721344117826d04e6349413782bf0572002c135827904f634146838281058632ec65c8cf719ea322c64680bf0da22cfa161cc93194e0b0c65d8cf7193a1bd45a042c3996a328c6598cc919ba339467742b98572330c161810b19b10afe161810b057e3374678800b1a0d134611a8d4e847335846af84d104723542268c2731a420b7417782cb846a3532139c2cb09a20af46788273057e337a268cd03057a339467642bd84e6336c66c828104eb097465f427384ba0ae4662425d857a1344269827304ea133c12e44d384fa3242268c4bf1941133e5a58b4318c2013c62f44cd9c26001c70a44cb9c9a001472744c99cb6234c72e44c79e3a0fd478f44c59f222a347c744c39f7612747dc44c19fb6089c7ee42c19fc600247f242bf8572332416084bf04f2329215cc2bf098209f415c44c1897e328a13ecc8b191a09f403f8b3e897f326c2088c9c897b33d467b87390e66080a25dc35705160e7a0d9c8cb136a18b447241af968606bc04281b2897326d431b88c511c912de5a78ad30f5a2b0a25ac2ab05c60a12259c49d1566162a258c6790fd912be3f48b44895b3dbc26e8f70895729f453644a98d521aac0ff44a796821a1c3858149102512964fd8bff13f9128e3f08b4489430224100449f8b0e2d3a24ecae5168912665a0870d027a07c638b820283ab1bbc59f416b83aa05ac0f88b5a892f02a405681fc892b118422f81fc891b141c2888b58890f2d2c1fa8336890b23d447f8202827b2d04386813d0e11120e120824b173a20fa23fc5970896163223bc7350e6e2d6a233ca37146628c451a82030e5e1cc45ad44659ede28e47b8446392e225dc101445d82c20d321efc35907bd116e49086cd132d11663ce879916b5115e3cd87a116b51156042820086f324841bc4449918a07fa223c91f088d05fe0bf8447918a2662222c6af1345110e35a8921133110fe4b58967040510f65c381b4887728ec51e8b5a8873231c472433186622d2a21bcd7d1b2505fe0b8817f11c910d63bb813f8e9a1d0a09dc13b027e1c3a217cfa3042e3e92213c2630709107e225858a88333b8c1e48ee488270d642c344118d262d02206ceb71d95101679582151e590fe67e283f887ff2edc2c443fb8896160a1ebc3d71f9d0fe61eb8fcc87ef28cc5188b5a87eb10d45a543f38d5e1baa1f7caf115ce2d6a1f6c8c911c90fa65148b4c87cf063c0d488e287cb207440b43e395e221b459443e18d5219b21efc5970b0905162ee83be812b050404a854502890f7635d899c87b70e6c5d2839c87af3f2410c8fca879f231448f888110fd0e261c48b40877f26d435789d5071d0e4e3e487c703fd0e3e464899a87171d845a643898e122f7c385437f86fe2cfa1c3c6b50dd10e160f0823e837306e45a1438382920564101437f8dd22f7c373437d8f822bdc4064379923e07fa19ac33516950dde10c85c486db16145a74367967e26d435d86e886cb0b5416781fc86c72be4406435f95aa2af21a9c2090e961de43a1434d8492) (ReplayFast.packedGroup 6 0xb2c1fc82ee8e9b207c101474b903e16a23a4c2e705c213423a2cda91b791d0e40f88128e832cfc31988e70e1604bc5eb81d48e7f19c42a2473d93ee056c4ff473b910e04a239cc62905711cde0ae815710291cd653d8731912604a6472812911d91cbe319871703a91c9e53d80ae8d132d0438a86890a8d1c9628684e48e2718dc54588e48d1b1a342a245278a4e1402388cb3f137a18dc38743838e2e0e0a387cb3f0cfe215c2d7470d849e097c1a6470b825e04a42d641478aea051c2574709967e1c5433c831c815f1a7c36b40ab815602bc0fe46e5908a1b9441f4701935226e41fb426184c206da37ac75f10291a860f086a08de3104429e46ef94ee29c234ec5970d391bb60cb8b83033903fe14b83c3073d03f607f80fd16b11bae31682b88dd32cfc1f3869f0c621782373c4110a791b963bd877703fd1b8e3438825101d1b8631782b88dbf057c08b46db84260d2236cc6c7167e211c38a8679136a0c7209fc777027d0f963af83e48daf27fc4fe888f0dab1d5410146d393fa063c4fb46d1934e26cc1fb46b98eaa1712355c8890b811aa642286a78efa20fa352c687103e1a8e40b8bed1025153624e85970a991a860588664839b071c0e683488d3f28d451b820284ef09dc59f443d968610f41a2469d893a152a227c44d089d1a6e57b8b4c84c309841348b588d331a04336807d07b51a5e145828482c700d4057816300611a56090819a8d270a3c1424681837a07041a44677826e045a0c9c19317160652336c1bd03820802335c4530cd3165c2c6466791ba23844fb466584c609440b0824a8cc700fc0e081988cc32d3c568854a8cbf1afc2a2465d8f5a2d12308c8d1132d180e20c8ef0867326cc1138859067112fe7b984be8c033d2c7b245ff9e963d7a179cf3d1e260bca2fecee91df917ee75f8ed88bf33afc76945f79d323aba151c2a31d0517d67378e82899b39bc74444c9899a13222f9cdcf1bc917c66e78dea8bdf0b7c6dc45ed9b4a36e22f5cda51b7d0b5e16b8d92846b08d46b744f39aaa35ba265c2351ad1131e6aa8d6885e30bc43018f6085e3131c17886011e7d131e2638f4c85e30b6417985ff1e290b6616c85fd1dfd0b6616c85fb1dd50b6616c85f91da90b6616c85f71d810b6615b85f51d610ade15b84f31d350ade15184cb1d090a8e15182b705b20bc471b42a3854639c215bc5e9056e17cc6fe45e98bc617c46f345e3898a17bc6e844c585be17b46dd42df85be17ac6d342df85ae17a46ca42d7858a0b7c6bf42c5846a0b5c6b54283840e004c1848282846b0b1411a8d5680eb081c054807b03be01d2193c851000e0c9a21ac2090f8e10d2261cb191159130658b87a48287178c0a1425d84ba184213fc25d19d209fc2628cfc858b097416284c119d510be21784c28c131824261460d885e183232dc6090c1919667b68f7e8caf3dac7bf46559eda3df2329cf6b1ef919467a28f588c9f3d147ab464d9e120bea324cee11ded191e76f8ef68c833b8477a463f9dbe3bd231eceb71d9918e675c8eca8c4b3a3c75246239d223a92310ce911d4d187e1768e7a853b37c414e461d9be60a7230dcdc71bb518666e28dda8c2f371c6ee46159b3636c2005c00b1b15184e0058d888c2333a4162425d8c2209746604611997a335a160cfd305810bbe7e882c085bb3f4c7eb42cb9fa23f5a139c2731ae50ad61398d70801709cc0058d7484eb0ad46ac42738c220b2c17782dd04ea09cc6914611856a3572307c2b51ab50b067ea82c087af3f1c1eb44c39f6e130a306cfb5098514767d9851c8c173ec428e442f9f1a10ba304cf8b085d133e7c484ce8c0f3e1c26744bf9f0a12fa302cf83097d180e7a484c78c023cea17dcf1b05f50be678c82f8880b3c5c20284c71e4910162028f328c0317fc3008f11098e3c82300c4051e5d17fe77d85fd9dce17ee76885f99d7a17de75685f59d2e13ce74084cb854639b2176ce3d05d90bae71d82ea85b738e416d44c99c6a0b62151c2f10992132c71982a31c85132e2658e508993132472f429d9c060a72163ce01058d0aee6ff82ba899b37ec15b42f18be60bc42668df909e63822266c4cd1c2d17ce6f185f19b9a17be6db85ed9b4617ae6c885e99af60b7e6b382d7846a354a162ccfb04fd08d6262823505be0b5c68d8cf9058908d611a8d46898b339c260ccbd19a509f6628827c85fb313c13e42c185fa0b042608fe085830b047f442fd85fa13142608fde898b0b047f3442f885e3e842628f96885f10bc7d544cf899e3e7c2628f94899f10bc7d444bf897e3e742628f92897f10bc7d342fb85f6131c79442fb880a3cda17cc2f9098e3c9a17cc4051e690bce17984c71e450bce2028f3085db0bb417982a31c950bce2658e5885db132473342eb85d60bb41518e4885db132c72b42eb8992399216dc2db05d60a8c72342eb8996395216dc4c91cc50b6616c82db0546391216dc4cb1ca50b662648e60853b0a7416c84f31c210b662668e1e858f0bec16384f31c1d0b1e2668e1c85770be415d84f31c190aee2668e1a856f0bcc15b84f31c150ade2668e18856b0ad417682751a3e0b6a15ac2351a9509fe13f82eb05b20b1c68e427f846a352213ec2bb097e09f415b827f056a133a2f3c7591689162e3a787b90b2512d60b784d488ef000425a441f969e165c20f43df969e))) (q (q (ReplayFast.packedGroup 6 0x112646584488b132d3c2a48bb90b11273e5a1817912cd271e4d789a2938b06745b8819a93831aac59f491b923632ec46149bb8d6a19c43d5898e93631d5c53e89f689472fcc25140bd817a08024d2cdb509fe36f46e9499590222f6c40a475b8c0e1af645e875a8d571af4355499395a627fa4c8c915123207fa4c7c9190d1e15124c6cad31151261e363897c8fc714243f144f19bb213c46da8dbc930b0d642d9847e9303091c5bd823e92fb245c4e8852e92ef2d2c1618ba7066125ce15583570d2525b659f885712d92276485889c92e307f424b803092db2cfc4da86370b5925ae4d7899891bb1eb446e493984a2065a270c4e1169a080451f893892d322f47a949678a6a0a1a4b2c8491512161a4b1c41112a1257e44a894e92bb2e841cd495b8d9e1b340ff4957852e253a4aac9b713560e6a4a9caf9158d25461dc8ba7076d253e1cf8b7507312536434880c929726dc4cc4277908e19fc2d7407f80fe09da49dc513127525064fc8be913fd24f63e08af7158d24ee02081949273000c10149379146170249acad3158d24c635d86ab936a2662308c8c50d550e4e4cb8611119e0e4a497c9b713560e5a496c1ff114623142e0492795ea2b1a425c8451096065a48ec93100fe0e6a48dc6cb1681064647681290322080a483c6c10d19149e57b85768a07140c293430f969e0784187490586aa02c4216883883e31c540f848ff832a024c0cb48fb968214e45ed853a91ef26d44cd43fb969e165c1fd404f809e2d2a470c03902db05b40ca48dd969e2bdc55d48c399ca042a3bbc88905791d461ca8bb5072d09d62878d65168635443d082751ada360217ec2fd0ea1182617e860885e31ddc79c827d0f0e143c178464d8eee1932179cf390eee0bca25fc2fd097d181617e8604880b1ddc202460f8a1e183a264c78709910b6e3c382da8bc7143c13e85e31bd50bae3c382ea8c3f1e1c30f42b58a1e0ad2460c50f04e908d613e850f046909ce2878272854709f42878787054517be287827d0bdd1316287827d09890ade13e850f0f0e0adc75744cb84fa143c26545e98a1e09f42f442d78a1e09f416b42c58a1e09f4162410b8a1e09f408542df8a1e09f416f8dbe8c2b002c30a465b85fa196a217c2fd085d183617e860c899f0bf4267460785fa181a328cf390ca1193e79c864e85f31ddc17c42fb8eee3c2c17d48bf9e723d0245ecf391e8522ee4e08586808b0654022819a917305cc0bb81fc916f091c5bf8248808f14840ca8041008e0dfa45aca7514f22d6a459cb450f4e207c14048b1867a11045ac48af84a205bc0ca43d586920f6a1e6c3cd07aa2d62456cb4f0f822be42bb48ab99ee1c7467a47d59d7610643ea48a98d3e27f2453c179114b098c123433f84fa143c6b282d6867b0cf419f8b58913b26ac4cc46278c86189c15c489b9cfe2d2c7508ea3113314147438e691ce5225e74e8e9f0a0a39a42fa487b87ae182c1fc887a911b203c5f9880c84bb21a43df825c8f5f1ebc5a2488395061d8a0f1c81f0d0e20420edc1db03c616d2440ca39169921fe1fa832c90fb14d42a188c90f9329ec5384613908a2d12005c50f0c26002c3d08d6280170ad4005450f9a2e179c68c42fd8a1e2d3213ec27d0f922cfc31d82fc8eef3c3c786877713862cfa43dcfd9058118be360868b0a89062e31784dd0316239a43ccb4f15ee0c8241acb3f015a094401a80e4809305b441a4033809200cc0184877838621d620b842116b11a560de869490e726dc20585d690e31e9407f820090d7104434883b690c32bdc563485b87ea27441de483d9102227c2e04189831216d241dcb450cde145241cc40b080102ce05980b1133120de36086c503fd0d4e0ff876106a520d601a8030905726dc205899e9053151c08a853c904f080c36b888f035223b2412cb3f0e2e18cc397881997ae16b23a1c6870e85202e38c871b16b520264798a7711d91cbe3978b3e900f1fd45eb86b8900b2d0438a86870a8d200e5a280f902061d5436b815d095d200647588ed0c762a340ca47fd8d160f823fdcb3f10ae18dc1bf46b9968a207435c47f5968a20743aa84ae8fe7239c0c588e48fe318ec0b680308487217c0b0824282b315d40ac85c885230a444fb8a7a8fdf00e401845a796821a441c4408788b2169a03bc08700ed06260c485b88fd716842c7858c8fd31c8438f8b5a8fcf2bdc37a47738ee623b23f2c69110310d1e1a382008fc7140c5ac476784c61d9a3f0c8830b811f7e7b18f7483a335dc0e88d788b37166c1bb47dd968a207c33e827e8fb316742d847d59d861f4e76b8eec84ff2d142e28be70b910976345880c82170974085827e8f9701f433647c985fa010c13e47c39ce63a1a3cbcd770f2e35e23dbc1610f391e9603e83c707b51e866bb81c51af10f6677183d91dc91e76100866d00761bb23cccf4f1ec51e4e16582ee8f2336846d444639dc6118c772415590260554406478f910e17023c5c2e705c207f23c3ce2f112a38c23bfc28f03f91dde78684231e1d1dd612a824f16b11dae40d876a8ee72f5447547718eaa28dc4fa46f5903a1bd23b7ccf719ea03d407d820082b7056c257476d839e153a3b5c82116b51da676d8ef080ef01dc2cc476782f208fa0b1c04d02c51d963a781fe8ec7136c534475b9ea61d667b38f788ea3196c30383d70c16) (ReplayFast.packedGroup 6 0x2d965468a6896c72d3c5698a3a96c304745afc52103292d7653e8a6e96af0d74485839c96ab29ec53446a990d21e9c3544537886614da278cb4d1f822c0c7e141cf9b8613c20e6c1cd039e09aa5a9c31d17a60c420adc15d02b52d460b38b429693047433b4b479b1a1ebc6c74b3d969e165c1b0854896772d3c1b585b316352ce65a785d906c20fea59bce9311ea3a5258dcb4f16361602588cf751dae3d8c7768b10966714945994b3592d23d9a599c5210be728d44ff435b8be6132203ac08b06b601d2598c5f90bf9250651a8940965f0eec5bc83bc965b0d241ac83a0965704840cc4b2983fe26442e04b27969614d4172832c858b14cc5a08ce511560b12461c8c30a6714cc5a04ac59b5636f456244138b66104a592c9ab164709b42eb4b21917e3a2a58fca250eb5231e46388cd03fd2c7653d89fe96372f0c24f4b198f621ecc0ff49598d22256258bc85f085a2bba2c9c7830b252c561f48c010b6905b601a816c96270aec6e98de8962327b47a743b587662ed41da4b0f8faa27b2586c5e70329056628a815885772a9415d427d954a09f2264caa509910b1e55282c68c3b2a9430e429d954a0a72151caa505450ade55282b696172b244054b098d5e26d44d14b07810a020c0cd4b059eb62d341768f670cb20bf42328f7895ff098c11f47cb873e0e6c14987ca95f716442ca8a9889172254245899316892bce2ca85b095af176c56b40bd87ea216c03480bc8417083c105828680d30ef403483b295df101c1aa840095d701343f846bd86f2082452746399ce63a3457486211d6a18e4763863f1db627c47788653144a1af417e4ae99d1a226a1afcb4f12160d7a573cb4f122e15da572c6ad108e20fa3c8cdd709e213fc3c84add95a62d1256bc8a716f61d9a3cfcd770f3e35e2562cdd51b3e17b23c9caa51eb62d342f58dd31bd20aec7398e871d3a3acc7618ed71dda27b41768f670cb217b42f984c90bea17dc2fc85fd1ea23d8c7bd8607085e0f5c3c983f90a3a1814520c4651ee913867b78f7114821382561ce931d2a08e41a348cb906e07fc465899e958300141014abf880a131a55ec25b09ae091a55dc17b084d2ace46489ab0bad1ee63dc87bb03fd2ac674984851d292abe464889c955b1b3415f4aab8f5a2182554c35d0aed2a9e24e85970b05143e2878b4e954b37dc12d8df484e709cc6b28d6c95473aac1ae8ea889c33dbc2708f708a87150c5a546eb8d6e1baa550cb450f6a2b5433f85e7108e15d254fc757112627da391c7230e52080a015c02b0339252e205894a86171a4441440ab967e07f4055830a953b232c39c4a9b93f22ff44fe46c39686059414346bf8d7e1b0c0ff4a99838606fc5ac4a9794e22fc45334a9189a227d408b4a899aa213cc6c08d830f42358c263496b84da25aa2bfcafd0afd2a1657b87ad15a62b1a0acc15904052a0657b87ad0dea1d3440a48dd8002134446e8b4e94db1b2c1bc899694d721a4356854694c3135c13188128d4f21a435686a694bf0afc43486ad107d296603f83108c8b19141964a5791121c4a529cb3f0cf61c540ea4a519eea133a287c90b0a1d073e0e481cf069123f63c086e08a1f2b44287476394fa1d8a30dcad90b75185e30d86171b92372c6e08b9b1b6922f62ed84950b011e1e4fa85970b091b6e56989f68ca30d741aa852e8c9f2344534464d968a2b4c0a341eb93ee07ac4fd450f969e152c5fd856c880b2d04672853302150f067498e9511f90a9e057869f093a2fac57189fb054e225410186db073d09865a183c507821a0413042f38c9a0bca17dc2fb05e50b6e17d864e85770aec16d42b5856a3612139c2731b0d0bce45e865085db22f47aa42d9880a3ba4781427d85e61e1c13e850f05b10bae175878705da39f250dc2eb1cf122fe1758e76880b101445f42f99e0e0be242fc0b51435150e2a18b428d631ac45a046cb8d962d0212dcb4510be096c59f46c98d922d0250ac0f91429276e44f89da949f14c40fe844f12e5293621683f514922d02516c9bd1459270605b80ad1381201e4038b448487211c121478f918e1e3a148c28f05211a862ee86a08507003414140df81da037a483c919120d138e48f861089c3138c270444d889a0d5c1478476809302b402446858f5619bc34285448cbf1ecc341866f0cbd13ce30784f29497135c434834c949326bc357899c948f0fdc1f388530639291646888cf03fd290e57a856c947f2a0c3f94a3d912629ec4724a3b8f6a152a517cb4f092a1522516c67f144d28ae31988ea945312541424a2791262b8c49f4a259e0a0be2511c177144301340184a1f8a4616c250dc0b703f9285634f875513f1284e3a7859294232d3451a88a10b79283e5a785dd093d0f8633983e0941b2b842c34a0b96022d324a9c7ad12a5282606f81fe93eb114422981fc894719a4335845103f90d4e5a284a30ae9037e07480df0f520d4a4f8c64d0c9d27762328b4c86970d2c4ee8b58809f013c5a149ef9dda27b645f8f01080913d64d584f488af35dc22b8d7883a735dc0e98d7893cf2cfc18e8bd103a92796434883e8f7f1efc3de81fe93c7008400f876f167e22ac5a049e1912a27ea4efcadd0b0d277674989d71d29276e44285c093b3222c2e0434b9d2a3a4c1a58b4a869f0d2c1a78b5893af0d3c5a545fd8bfa0bca4eac8cf057d)) (q (ReplayFast.packedGroup 6 0x301e5a28d9f09fe301a641ce69171932067768f6713da0bb2620cedd1de12e362668b95152339fc2fa43f99eea0fe23e5caf9158d1d1e20e87ca8027005c0098a908d4f2134353461d8f621d1a175c61d05d50a7614e82ea8c3f187430f43d7853a187a16ec3d705b90b2e1eb82ca8c7b2e3431e4c25971a3b225c8cb8d1d8d0ad615a8b9084e709cc5c842c79bde0b1a5c7cd83171d2c0e5818b4c8d6b1ad459f4b97972e2cfa5c3cc25167d2c5e1688b16817b274405e4b5398822d3a4e0c20506f227023c3c787169d22f645e8b4e94d72e1c59f441388262d3a50aca6b168126fe0818a14922321744df4675921a19d23decb53167d1e3e488878e827f1ef43b0813e8247179c09142b1809e0ac2159c29f056531fe3b0894c983b22fc2f68c1c929b1a444a642a1967e0f9c34f867b16a50a16150828497d321a44144a0d93e23bc45f449bf937e283263ec7a7107d178e6e985f08577178c15d427784ee2cfa63dca7b112627da475c9ab13a22672471c8eb180a238a63cc7610f52204258acb410d222d3458088050a8e20a434f8b150b7e1d7c45081f098ef223429e876118eb043c0ff4c738b2e1622638c9d115c131be31f8edb13e23bc45128c6d9eb62d347a3846505f931ae4de8a7f18d510de21b85ea98d721745064a47948e2cfa634c9ab11922682222c8c913a21112633c9d1106e2672632c60707f1318e16786388fa71f4c17c4b6d83362db40cc427584ea2e3a544ca89171d2e5674f8b94881f17742074b6784a205a45b34c379ce630da630c4ff1ba5317e5a18d650f420ada62eca7f10ba22ea612c1f1095207523b7c8c90f91147667b8cf5184a1dba1fcc42f0c0a0f5c28e82dd07f20b025a4c15f16912eae5718baa98b71a9437a820298b31d3c5004c5797b609ba62acb0315ee3142629c8c90a861f22628cb4f06d62c6a627c213158531364058b52989729ec5374c4995c6311e376819d0bce27da622c981069a02b426846d58daa12923accb4f03c2177458d40e59ece1964232875880b301640724bdf837e2f7a621c2ed1ecd103e21682d1081d31064fa8b3c987f0784209475d8f521d7235acb450f561ad40ac8bb1976216ba61ecb431aca1e84262406f9aa22d0c6b287a100dd2d7e1288b5e9877125c26a4c398162135261bce87185130d64d588c913312d7e0208b5e98670d5413583bc986317945964c2f9bda0b1a616cf6f11023dc2615c2bf14dd307e6c08b8e8ceb19d460f4c299d3a2e52613c04112713096109872298470aa434f406f898e10da033c06700de2542610c0430082239260fc7ab0c5d0b3619d82cc8b3f1d7c51b8755103a167a60ec5f109e1306e21b8daa98332d0467288ab05bd305e21b85ec982b0d54609c349094123e67498e95078223e45ad4c118c0a303e28e83f8981339d47434c078bda0d6a601ce871dae300674e8b951d85225e44b8b9497ff0fbc5634bfb91262c725bccdab16f12f9e4b48faf17cd2de66da89a51b7a2de2250c3bd07720a942504bf99bd20aea5fac201060e0b325f9c4371b5636f25f8c2ab07652fbe6678b3f1682339445585ee97d32894329896917cf3d9c3accf790c0e21ea31cc2ab050917a659f88470c7113262f484c885fb194c4b4875905f92f8e31988e697c33b1476b84191dd92f7e12b819697bb2104424884b14272d6c10c8a988ebb1d8450947478e8e1d742c94bd995c61c9a551caa303f92f5656a8aaa881f0dac20780b108012b864d588c913452b6e5708adb16b52f462e18b5a979f224c53d8ae313ed2f3615182b70bee2f2e2828e68979317d42fb496f92de16ea42cc8590b0d2f163d487ab03fd2f064488a0094772d3c56a8a3a977f232453947e1913e1f82353c7c10d4d2ef626b898097771d5c1a94bb7968614d45a54bb38d5e2d025d8c125063909ee33f8ae304f52ebe268858097571cd43934ba18ca625a45d04ba9899e21ea1ecc63b137a224c47243d387b2080477183d31dc9225e73f8b4b1cea3a1c44b4ba3841a19b25d0cf671e9e1ff67bc8f6314a221ea339c6730ff92e7e12d8246915303e4081875511512e7644885f29737083410146e787ea1b9a5cbc9e703aa2e0e31d8194968f0a8c2fb48af823a22ba582cb4d170607fa126c24d04be091a552c7f90fee16e2551c30d08ed29065a68f5b1ec62902305c60b07f1292648089d1149118e633f8711170e0652278caa309e218e23c9c4f1160914ce2788aa30f2509f65518533168e09f219fcb470a660cfa17ec4f105f90bc65a3853315462a9417845f7954617da2f1c533168e178a31ecaa30c791036551840c846b14cc11a42a38a662d1c15145ef8a662d1c2f744c58a662d1c26244cb8a66132a2f4c533168e17a216bc533168e0b5a085c533021510de5a3843685bf2d1c29982de8c2b2d1c30a400b968e002c6cd8db287af13c41eb43f989e20fe25cacaa31d652e465a38d98971f2d1c6cb4b8d95463ad25c4c2bf14e52e1e4de863b0b5d2e16532883e97071d842dc458f969e163c2d085d497031ab40f886f28e9b20743a64b7d823a045a5bdc6bb107d0ade5a38aa30a6639fc15b487b89e2183443d4b799baa36842f64b7794fa1df45344b75951a065a5b8cad316892dbe3a786da96d72d1c29984cb0f4210da39cc6430e712da62f685f18be20aea5b3c04116c1) (ReplayFast.packedGroup 6 0x640e5401f8046007c0e54d6f8d8e1b6469c87268013274c54a80088ddf2a4c3774b97863a096c5cb4d6b934e139a6b4c66d16d9329665287929acf2b4c5a24bff89ce2ffa6b1c6f90f790cde3848726805f0cdc017832c9ac32b4c05744b3960612ca5d4cf4717512c2e5668b0a9abf0cb4143809f00f2217a374c6e9167d3246183833498eb20a41014ba99d9e180c3ea8c90866b2d2c19a8b73066d0a4624e82910e9e2d12326cb45104e1d3c3264a4188961c923fecf470ff91f3e7ad8f5114823d8c7bd8ba888131f3c3e687bc829f053c63a44038812100c54c4d5d912a0e5a3fecf4f0ff9356e3da8ad30b051ff65a68f5b08ca1ff2145c28b072d35665a28ad3100d355e59f81ff118e12a431687f303e216b228ac5151689355602583449aa7102c03d83969a9f2f4c474402b8cda080401583448a2b19e428a46eb919a0afc375418f91e6063c4764cfd968605e429a8263171531c64808c70971710f40db804b19f900b60db802d050d06c64f38b8b0361353642385ad063a18cc33c869e9a970f1c1cd4d498a26309a6a3c3f5085a14ba6a2c75715a61b4a456cb4f122e22b2514ca2903f9350e3ab8ad313f935065a7836b0eb134fe3b587a70d4534f620c8ef0890f2d2c1fa848716e60cd269dc45f08c215f461d4937911224da3e2c7c50c5d34e659f89b510490c863d781e1064134de5a787ad15ee0c8269ac07f073534ce60785fd1a6317fc25f4d2f85be2fe2496c761125924d63da893488ab014c22a48b186ee22c2696c04d087934ae1e182a510b534a63ab86da9a471e0c3c28378925b245c49649df8ed6277a0bacc650a6a05946918c1306920ca44a88175011614c2693c6810e8d348e0de8d229a4b0de45424d23826606da130cb430a6a05946328b4304c20d22690c07b03f9066e2f387570335249e56989269a3f17e477685fd13da310c0ad426182660982493c917124d3476434888c98cb2d0c0b2853519d5056e7ad8f511ec629047bd8c64828f051c0ad8202975b2eb41974d1b91260fb653d83ec8fb310843ec48af8a1a22ba68cc28b1a3123ce0c381a90b790a6e47988f1053534661b286389a2f117c23b40f3967e01f420b80f301c501b612d82510b5d01ae03580610771018e036806307712c8e5228b2288bb094422e4d1583fa0d94689c8b91441344646488f713362cfc03e895492bb25741cc495b8c1e2d0c6b28d6d12b5343e6d48dc30f2123de46488f697772d1442b8bba9a1b2cfc33f89af06392d761198b5c98c307fc41b86e085bf230c3078d6d183e36ac16f8c611689342e7bc860710f534263d98544927f26f449f4b81820218cc5c04cb3898a32ca0e8cb4f06f2152a0e5cd771af22d0c0e881ca8a4f2d3c3e085269a0f0d741aa85d69a0b062c1014445936a245c2224ae7969e2bd45734d0386ba0f0c4a748798692253a32ec44b169e19745a68b4515a621e2675c1c1009610f2595c3490d022caa3ecc51f0fb1277e2738cea935b26b44ef48f38ed623cc14d4d018d8e31f21a8cce509950d1e1a8834699e70a7c19649e789ae279a63ec86918f91bc636386a886d31bc41f142e186d20b8219dc33b19e52586485896099ff103431f4cfd8266080267dc7970f3e080a67cc26919c533ce15283368e5733dc3958cf4953f2b8c54f4cf1969e1ed41af4a9f95162a7a2dbc5b70a6d33be29c813d1845072e0e58200941b29f44fb46498c4e080a08dce7315d23a345c886211db618f43248a0c8027046c096801299db2744363852e99d716ec5ad49e784ca0a1a4adc7a1183d1b3e36786cd12b609b452285c08dd31ba41f3867b13cd1d4e3a98a3713f52a4652289a285872a442fb40bb8c8a1b8205cc0b901760b0a674c62703fd339e2d58b58984728c45198c2299c716ac29b4ce1809e14f266fcae31939337628984e4866721a41994cdb80960d044bb4cd9885a10025c4ca7b171132566cf8da9192a2d1266bcdd3058d12c640f84b09903181c7618f791dae32021f4c5bf17da0fa263fcb0118fd322645f8c8899ab0afc3ae81fe99a720b4533475581f21d543f64c8d967e18cc38b85ac8d6f2cfc35b8c8c999b18cc2d64ccb969e1f0457b8582999310ac54c401b8036006400e879c998f3a8431e4cc597de330e1ad84ff168933065a285ef09fe0d6a4e2c1bd13892ede5db8c5291f323e4003834a997f224c47242e185c218e2603c49d100d1cde561820d156116d66d489a4831316d40c4873704052f866da8c0685bb2f844f642c185ba0b0265ec84716f531c63638c70997716cc186858c99731a543ce4cb78d1614f265ac0bf088132ce27f85f099630b1c1754949853e25241de4caf9dda0be2656c85f084d32ae5438a3113fd32a65f082f8994f286c7454c4f989e2ac2652c5f905b1328e12c8af29547125455143b588220ed20d6c1ad0a7932861fb8b5b150e27ea64fc9d30afd324616d8c9092c32b4449e493f8cf6258449f4c6f972231ba64ec1ff19371d3c4fb4c99893a2b442c44c9789a209441254c958bd63182649c88b126d1fb63d3874d0fd90bbe568893c85970b2c1774c9185f231b258acb4113a22c52647c9a517f11c8e67b872319e9323659f89bd0c5a09da13dcb450f62211c13d4c8b8216131a644ce8b190f3a845c848a582c2229207eccf701fa33d2642c7a715c9)))) (q (q (ReplayFast.packedGroup 6 0xb1c45f80bf168605340248b4a817f03f45a18507151a1434289888f168205bc5a285db0196242c55a8ab715720d7446a88d705920fd405f891f12420afa05fc4b5049a0c844c084d704ce2d343a1826b115212144a78b570b2202fc220848c81fb3a54311840d0c7e0afc74a87a119ca05bc6cf8b450bb6032c48584191d76245c7678ab5156e0d746f084b5049a0c844c08c3917f22f846da82671df239cc5c684ff04d627c45748c250faa253c5ab8edb13da34f42c880cd1e9e289407e8cd112d20adc7b485f90cb230b42fe8f790c023dd4267842f0582303c25f8e7f05e10ca64d9876a859305bc1648d81105a20c44018329021e047c3268378859312d461c86cb133501260f381e9154614c4026804882232d0c088414d912a2d0c088c9210a262ad42868a8d13ee05342248379021a23944bc89b3134e2d144c982c911d2043c088873d123e0afc55a8ab715720c845a088fb025e080c253871f10de0fdc5a64329827a14e4097820281972d1406540d791922d5206acd27032d034632c815a8197032c6a888c104e6002c12c890b0b2a108420c8ebb122e3b3c55a8ab71572247c49085cb1b1e1f6450f85111e8e39a47c08a7b119229a415f8b51168635946f08b590f4210146b68b411b6a307c03784ff1b5e36ac5628619039e0b1c5fc83d7117e39cc7468ae90c4218f45c8863f1db63bc416d80d506ba242c55a89171d9e032c2ca84210b96363c2888259143e1f643b78a7b119229a4490891f057e2d0c5ac840500de39a46f08d51118235946b687a1183e36d45628bf91ce6106475d82731b5e36ac0e782c7117e2ba45c88edb1de2002c27f861907ae3a34310863d0c7e3d1c16d80d106f208145a885431f0215f42688d9f17c22e343ea82f901ae09945a68a07163a2d2c73f8895073e0b8431c86811df206d429983191d25035e065890b0b961f647a38419122e3b3c75d82590842165450f8e691aa223041398d8f0a2229ec4648d651ada2d0c3d08c1f1b5e248448f8a69057e10140378dab039e2d646da8ac5058e22fc6f08bf91ce62ba45c88edb1de22f845c687d505f225a41ae8ab9156e2ad43b78b41001613fc30c83d71d1a188431e863f05b603441bc820509a215f42b78b511696165421082ab01ae17946a540d78556078c5a185430b2a10842e58d8f0a22096450f87d914f63e0473484191d763b3c62780d711022a6c36b848b0bce000c3a8839f0c721a041a4819d0122031c0da8a4b06520ed440640d79e8e3dbc32a8e7f0bea17dc2fc82d91e9e3da47bc8607085e0b0460786051eea3d8c7ad40d5848e30e426b8ef90e86289453d8e6912163aec48b8ecf169a22a45588e7f1b3e14ca068cde10b2a10842e58d8f0a222d4412c8a1f0fb229ec7c08e691e8e05344fe8f5b11022f847b78b8d0ca61f5417c89691ece3de4303842f0582303c3028f751ec63d3c4f68ef918722d2c3a489048197032c06f8b4c8197248448f8b411216165421085cb1b1e2a3c06b80d501a2032c55a8ab91b2a0de441b87e31a5235142248757112a1d4403f85c51b0e1e0439c432186422b5a6d3cf670ff9046e75d84190235369641b84491335368e5a1868116e534764fa81fd061a0a361468638977b34745de888c8cfb19f42d44d9d9192367201bc0ad006e00425b9cb43036e2dcc0dc4d9d8efa29a26cdcd9b119e29c26cdc4db14dd36665a0869113a221a4363854697371e5c5cd81ca93cb1f044f24d9789a216326cac91f12420de426d864e9b27174c67143e987d22d326c8c1e10b6b2d146cf85b49b1f09542d84d8d83ce2df257ccb0315f20ffa6c5cb451b3e2da26c4c991126d361e3a68b4496d336d427f8b688a970d642a54d85969e13441fd4c0d95a630326c1c0050cd936063638b4091672d1433c88b29aff14c42724d7d946a1d326bdc1fd089e2df20cfcaf70b0504860de8121033d35de4d58cbe97ef2d442a18cdc8da71d5c53e86d294872bd45218bf70aed35d613289ce9ae31dec3704d4f96a21bb43408b4297bf031c067839696b3078412988a48e232cfc356871094cb2cbc1dd841110d20df232ec6710f79173e6a788ec86ef0ddc3d38b4486ef0ddc1ac835d16c62d121bbc77d16862d442868d2f1ae20d2452e8a650f0a1e0c1288d7310e2255c4a789b70842105c3ce889518422f7c0c981970cba12240e18d7513220de45a78b4b19ce175403383770b9e2d62673c5a119cd35d64398b409ae712742cb81d0894316cc2504d718efa2d0c5a8801b04a134be09081bd16d91a0e33786830a89345e01c88fe9a2704140818723168113be2cc876110d213ba659c5db08fd2e4e12d884704810ad615a8d7704e623046a88b931af11e8e5a181c50f45248e1ae8922855f2cfc02182ae97172e2c5a14c618892318252fccb316890aee16b82ba90031f0452f42df8ee6200216bc2d705bd00460088d129a07242c6814ceb85ae34ba5c0c0f917011d56083875485df242c17747cb922e1f2a375c0dd0dd533766758b4286770cec5a54013801e004a199c3331681336e1698cdc9947336c5a54c9f8842328a436c86d193d32164348c8487ff2d3c1ff8580981b2d3c2c18c0d0a9533ce1b981e9015201da3ecc2590fb11f1649087c498bb0dc468b42e787ea33ca0b1c2e702c52b3e5678c5c9487290c5a74019803a) (q (ReplayFast.packedGroup 6 0x1b24211894b088e248415f80d6814302841ae85268143006c05080c70dda06f4438846f08ea0652050c3db069234bc23784710ea102765a286c9167e211c4da809d088e2002015c5210055027659f8847124219c46848d630a5d02662cb8359073d00ae34a8681069200fc376400980560ff40048b4a807719e43de400981962d04004883307ea00ac469823d047608dc11686c9044212d444e803b136a110c22382be80772cfc3be87850f062d0c1bc8b451ae6006c4a5803b0056234c3648783046e08f40c484b50f0a0de44a5877d044208ec5a1801b10662d346b9889d04ca026418f812d10e1026624b809d014202645328bdf1a9d00ee5be8b73092e06f4050887080132d041ba8b45046e08f415c84b500560024364831f0076211463e403b85c6125c45780cf00750dd659f8c8516890c7e3da835d06b215dc34d42b98056002417180cb0052234c11e823b046e1b2444e84f506ea2424486835d168a1e9c2c08869190a1b945818b3f0152125c6bd8209115e09941368043177a1c0c15c40098056234c11e8237096a0c7c01588d3046e08f425a8b4d14ce150c5a186c9113a0c8c5348a7f14ee2a3406589cb13a608ec1168221168a1f643da8c7d10822ffc5ad835d065600246c980cf082e2f7218fcb3f076a2d12065cb4d005600a4469823d047608dc36482210a5e266c117835d136e26d44d389b3167e02a45a080cb0a5e0c8c18f86bd072a1dec4f2831e81972d143d384b508b6247c01d82bf0012210463e403b815200a411d823704420b8c527850d1af622bc58380c700760f52004ca690dde2a340048b4316b6032c19544b598e62d3a1cac84516890c8e5418d9c831308f411b8b41130e06245a7431f969e0d641fd418f86f224c20c4c359063d046e45f811a810b0b1c60e402b80562d02023c8c90d5500ae11e823700562d3c2cb858880572d2c023823b046e08b43648221031e2cfc05680b1015223245a68b450f6a25cc0fe80850d922df425f86a9169a2bdc434826504121ed400488c90d92205440d802b0f0a0ddc1bc8a6d0dde12d449e402b90d21ed45a68af704ca205440d88210d4a04745d282970412002446489e510921f5c665886106b20de439c81891686150c549801b025a00ac5ad834913963442042c323018e01f45be86a915ee22bc3768aa70f9202145a185430f3a068c68182a51a8e0cb2191c18f167e02a40568047016225cc0fe88c9169a2d143da86c9072a0c8c06784231296111c49082bf0d5222bc06b4323872e0c8c2cb8cca897f2d245a144b59396139a1cac35d176a252c34e8394831f2d140c7448f839a2e2a04bc59706b2025a178c50b0a6a14020c7c4e9091e1a6c5a1823704762d3442386c905e202c43de867116922004353886916fa099410488c70cf212fc3da89b50dea12d464685210406063c44f85bc89d323241da44bf908e0bc45468a83180a0ed425ac0b104761b2411083dd136a217c2d6811d17050ed642386ab1242247c40040978b661632041c09301062dca048c09701222dca178cb450d360bc438a8717047608dc36487b5108e2d0c1da84bf10be0a3c3da84b50c7112fe5be8b4904ca21a44f28a5503110ed63da88f7136a1bfc1da8ae4896b0dc4554405f968607046aa4045808a06541a4802503fa017c02d8950891f0f7442f42f185e2123c5a14491990a2d12247c23d0e4a232453442f1968a2d0c419883105e21c5438d8717047608dc1ee885f16922df41328b4d15ee062440a8a9515261dac567448b853213a21eec28f05c10bc611e86c905e10ed63c2878306f20f742eb86f90e7e2752178c9b51192111c22182bf16861c9453442df8ce2241a023c047168105460de86ec808f0ed4178823d047608dc3648221091602dc0238151168a2d0c5a4885f167e2d0c5a48aa1197617a424782e11695054611e8047091608dc59d4047891608f411b804718aa2d32023c2f1167e09ec43482f1167e08f42458b450f4e211c33f81510e8608ec11b86c904420b7c08e8b7d04ca097402342df85e22cfc11e848b168a1e9c423867f046e1b24110885f00021c4435b8a6b03fe19cc4898589093a0d4c5a185e70922064a023cb3f0cfe211c4de87110d6e2094463804703fe080c44382df030e1e3c59e44a7885a2d2a245c2f10d922d14202cb3f135e211c13b8c7d0cea04343c18b22876b2d3c4858a3b16890c861558486855b219415642f1816208f411b86c9155e30d45a7890f0b2e1522164c8d105710536319863b04062e8c62341118a8625da05fc59710e1012648589171d9e2ad455b8ab9123e24841ae825102de01245a180bf01962d2c5a18b4d08ca3d6c7a38d9f0c2a354446082731b5a185c6b28d6d0f42307c6878da9168a269416382eb02de09442ed84191d760afc52e8de11a7610144548bf909ca336c0378b4114360b8c1728e6917c2311477c8e73171a135c7468ae9184a1f543a186210c7a3b6c32089ed1a7a2ac44f88f4f144a194c7b189691eea3d9c7bc84cf085e0b0460784bf0bfe17f42fc85f71cfe17d207fc07d1a9503f6100866d007624e2065c59701fe1e9465c40bf956a2adc48f8921057e0c82024cd9f0c2a354446082731b5a185c2898e690a0e14340a6811119ca042c5448d0f0c3e3d1c48584191d76245c767891f12422d0c6b2806f192a) (ReplayFast.packedGroup 6 0x19d416f8a44880b0a0409a82be87cf1274209422791921f22052caf7014906260fb871f184505ae6778b40824b1b242b640a591920aec0b580a5045a1b242dc8125057605ac05285b904ca232451a8a37045a1b245a081f10311049659f80ad016202a44cb845b123e0afc5338b4b092a04920c4ca7b0f9229cc27b86c310620622092c227123e248415f8a7314ce27a427a81250b050e4e4648b88844f0e4c2bb40a59696150c11d822d00be1b240528b3f080a247c49082bf152a105c1f3822700f2150c3e080cb168a1d7465e8a450d35032e5a5823b045a1b2405a842d0f16032c47d4405926a2d12052c6c9016210141138079092e026c052822d04762a542a18539009e06bc1a4894f0abe356c5a24539968221a43648b41027a14e46118b450d6e1e0c3c28379150a2d3235bc84918f91016568890b0809089e5a58a950a862d0c15c823d047608b436483b5036e0a1c5a086b70a6e15b44348ce1027a10446118227159a24f41ae81cd12a10496417883307261f1c09e853906f21a7c09282c88d6f15ac6ad8b4482d705ac57b85bc8c470d2414982cc880b0e4c563416b8576188c0b583e886df29ec5df416b84ca0ae411d822d0d92150c5498a9514320ed45a58b410ada0dbc434853d08221d8434587f7148a265c4cd8a6d06ba1e144a889e5079210140b5436f8d922d045a5822d047606dc5a182b901622cfc1b788690a7a104434089508adb2d04434853886df15ec1b7856c8c470aec581856b1ab62d122b6cb410ada15dc585882f0a710aee15d8b428657223c56e85f2810b367c64a808485770ae420c86bd1236183c139800b1df22d2c76780091e8e08f411b86c90f420cac6da82bb0d7a1b24297892106561f0400484e31696232447b82bf16aa2cfc05680a916822d344348af70c462bdc4648a7b112a2d1456987430c9a3272311c4eb03fa2d141048d670e86193453642bb9f5e16241ff849d16062d347ad8b451b3e11943d384ff1b5a18646e08dd7119223dc2ff822f19a2196475d8d6512b62d046728da910d21d0c3548723134a2ac46a882bb09920b1c73a82eb14362ba4311863d172218fc76d89f11de2194c512896918da3d9c7c087fd19b627b47348b8d0fa919465a280498f822bdc2c18869124219643728c5b00921ce2195c6bd169608f411b871109c60cac5698b4486572d1411b823d0e221ed435b8175046e08f43888b4d0f6a1b2429789210656356c57888c9071e0afc5c489a713662a4c5a08b5b055b21041564175847a0ae436482370e2219442c685910b2a08b443e85b70a5e248411d88c911ee0afc5aa8b3f015a02a4099805f02ea304c1a484e5174e10ac1db867714522a64044849705122e2a388cb4f061e2ee41ff46bd801202c411e82370d7a16245a6849d168235bc5a247018d3e080c4478b1c8d7b1b240588b3f168221a44028009136a1af45a246ff8bfe2d32108cb0304ca084412e46bd95a620943938b4c89232d040588b3f0d9223244d789a3121a242415f84908d2f0aac34b46b7960616cc2c14133826606f45b946ab8bce064a353c84d168a2c643ab86710ae906160db8185022d19de09b8677030a06da34ecd610e2a00ea34dc8630e02266a326c7390e4d19165218b4e8077211c01d41a98352173a31cc1ff1112173a302cb3f168219141014533909a19ca15ccb410d362d343268237047a0ae457c86050a6608ec11686c910d21a444e888130d3a16fc45086388d3b253413286c9076a0cca34dcb4d0c9a08dc11e82b915f2181429986c9146a2d044348691102618e65a0869110d218e2326c6050c9a2d344938b448ce71df45bd4659820a0404393464d846e08f415c8b4f0b660ffa322c9b5104918e66cc89d1029231d2302c7a716890556434869102a9180660385488a6714cc5a045ff8ebe17a65a68a370b7914ce11b823d057214cc348886915f205543d38b448bcb21a43f24533969a14cc57a8917126a2d12299cb4f057208f411b85b307fd0a1614482848a1707fc2248d8889eb013c13289ce89d313b45b244bf80f20a1a016c543005911d62a1864488df0afc1ba444f84ca2dca20bca79109e26e4566858685730ae45a24405959216ea1eacb410e3627342a342b98f4e0ae21dac04f0a860a1a1cac9ff17d627ea18fc99b18162662171c7570f290ae615c8b3f016202b405482e3063e0dd64648a7b14d10c7e5a087830f0a264467642e3892a2b9c5a642df8f061d7215ccb41169a32145a082df0f061e144ea82bf132224da0caca8d015d062602785388197013c6af40c18e2a1c5c4058ad90e4d02666068b4e80af2d6c56c80ae801300243d38b448013015c04c87850f0602dc00480b513ea2d3c5a683790a4d028e2168c14813b2d2c1688c908133015c5a080b109222cfa02bcb41001202745a7845108a6125c3648057080a2d1202bc009013a2d3c2288453092e2cfc5a6844b06462f0c11b823d0d9223241ac849f0b6616ac2d08b03168623dc4e589d3136a1bbc11d822100ae21a424b8b3f0d9218ec5a2884706fe16b437c88131a7e1f6c53f88ba80af1bb4065868108e22a3428f8099073229c454c80570a86030405080a313e9032e23e81948147009c4bb409d813a2d32050c0a3005207f204ec221047600245a2809d015a02a44fa844f19e20c8c5a180a11192))) (q (q (ReplayFast.packedGroup 6 0x196462d82b31052130c3458925124502563548b44808b2c0c1ff402f968600bc5a58535012a2d3c5a68053001208f411d82370d92011405b80b501620ff424a8a2f0a021274546812b030617ca022c053014e2d2c0c3818300122d3451a8b45168202540178b4f16860ae411e823b046e1b2411089b5008a04f42a980b8827b1624230845f092e35bc5f589fb14b6266a022ca35020a04045a78581093e118422f849d032a27e44a085e7033606f402240b99192336c2e78a7a814f2d144238b43005e2d2c29a8b41012a2d3c5a6823d047608dc11686c910d21e9c09580ad0152031406980cd092a22f41878b030dea316c0f88499000620a40278113023e13d420881af102a208c09e8349073a029c44a82010172234c53d89b511dd04f64d7867f0de504ae5a287a7168221a4423812b0fea127424f841316061bd2095cb4110d220141018d38819718043d38b44812b0d645a7402f969e0d64017854311921f22017c095005e1b2447b4095847a0c3c11b8589093a3ebc3648b450f4e180404a8491025502560048b45108e22cc5a682df0d922d0443480951aca0ad40058db5168a13fc30c8d9f1b5a37046eb82b908323aec672810b12b636a44d282c705d639fc5a58b4110d222ac4238f8116863b3c004823d0d92141433986251aa201bc20687a11b1618fc50d8e8b1d422e4476d8ba9112e132466780b111ed025653d87270cb220a424c868b0c86047c4638638805f0ae45a5842d168221a45a68053053e1b241fe832d005e3384208868b07760d2410980cb113e0afc6428b44811b0254046412b84f604f2065c6c9168221a411d822d03e21264065804f097d014e0298b4c824b211c400811b8ce21f12063cb0318b502960f8803a80a72d045a1814700a628d40958221045a08ec11e8009057602945a78147024a014c08d8869146a001436485530ace16ac2de85bf168609943b08543005a0ed40db856d0a7a1a2c3ff8a45133608bc4db80c714aa0afc44289ff13f62fac5a240c7907e13a436e85b1167e073407f839b0402031c30988fe823728d42df8869001228d45a782b9047a08ec11b822d0d9208842a183b5036e2d2c29e8d9308221a2c1ac849f03ea127452a811b057d07d65a58b4f12a207d452282df168907d64cd84e9136e2bcc0e6413d845e26bc468826d133904ae13285bc823722144ff40538d9208b40528b4f00a6046c12e886503ea06240fb8a37028e0aec11d816b0a8e1a1c345869f0772190c08c83b5154a2c142e188cf19a5046e36482b9014a2d3c029822d0476051c2df8b43076a15b46728543036e049448d860f04e6002c4ad8daf0c2e359477c8faf0012119415d8ecf1e8e21a429e813d0d16129c2a985670b663d6c2de85ff1b6a1d843fb8723077207c41018dc1148a372c7c08b3f19a204ac3c8822f16ee2dac6bc8d5116f21a042f782c70e8e17c41758e690235129e116823b1686014c0528b4f028e16fc1da86c910d214f4208854305722d2c0db83590715097615d80a5024a014c12e8a37169e089c1dcc23b045a1b2427b846108be0a1c24b804f167e07c447d425d8d922a541dc4053824a051c05282bb0d9209942de85b90bd22a5402983b9169e01e42d98869152a062413286e3040607dc36484a704ca2d3c2d9825d0002117c15f8374894f125c59f816b108604642e1881b1689014e0a382bb04ca16e42a182b9045a02945a78b4b152a16f403c812504761b2402981250d9223da029cb3f015a02a418680a1094e07dc43281890a8e05ac208804f12a20d140d7897700a60d22253ca950d920ee646486d113350e2e3408950824b051c15d823b045a02d40588b3f0716150c5a5842d0772129c13280790bd202840f88d5f009e0492253c3b9071608b40a380b1167e08ec1da81250bfe07c21dcc869045a0e2c2a1823b0d920ae40528b4f028e28d42de8265036e2d0c1da8b4b06d60ee429e84110d0225421dcc38b0a8608b40528b4f1696364c36480090576051c0588b3f06d608ec2d085ff10d220141dc8a350b7a099401681b702022d0c2018b450809116e2208a98880b29ec15343b990d2150c0588b3f047608b436481f10932032c03c83b487171b2411682bb014a2d3c0a380b5016e02c459f8b43092a0dac11d85bf0b7228dc51a826503e20ee42a985a10b560e2c4348405142a23ec3458b4b02262dcc22d8681080629141cd8cd314b10ee60588b3f028e02945a785bf146e28d40f885b904ca1b24116823705722d0c1b5823b141e15b402781b9050e14e420884a707722d2c2a084ae8a7302c459f8a37146a07c450a44af8b2a073222dcb3f03e217845228cd2880b20141f4c69f07d1051e0528b4f0572051c1b58b03057608ec11683f1080a10441d983b9013e217c03c8da316951016364886901622cfc40283f107fa0aec11d822d0a7a20a4027869f07d2150c6af41478d92051c59f88f6828f2c0c0528b4f0576002411e82370d9202b4054849517da21a45768afd028e2c0c57e8a9314062d3c464852f06ea266c1ac8833105a269c4d9849f093a2d1458e876b111210120a3c3e9146a116c5388a6719a627ac4f48833095e051c3fc882888b7233c46887bf08b6291461589eb0b25116e51a8a3710d21a2c2a388290312080c09d87210c5e22d41ae8a6f093e20b424e883a882f) (ReplayFast.packedGroup 6 0x1c8c51284c912d217d47b385f705ba1ff204acb410d920252012cb3f00122d3409c8b41015200bc1fa823b044208b415c823d0d9223245a1853500be02e429882091ace21a40c18af7127a0094490891f06f2067c15f8739168a196462d40b98d922cfc058817f136e111c5a088c910e6248415f800f047a08ec004813914f62d3411b832b1686139429a822d10d2061459f80b111922d040bf89b71a0e1b2422380090272003c53d82ab08ee22541bd812b0171061624b8209030a07fc1328739168a19dc540417f847a2d3459f8009168604e400784e5119200bc5a083f505721b240bf8139169a2cfc0048b430a6a23245a0800f047608dc11686c90412359c33b893d168a247c024837882ff125c000817f168a2b4c55582df00923492095cb4d168200bc1fa82b914ca281c3b0839302562d120bfc357055614442838261165d04e60078237047a05fc461860f04e6002c59f895b1b5e185c0588f811df2002415c8ecf047a1b2409c8b4f1f5e16cc6da8dc10f220f9c5a086c90d522d121f3c06f16f20b1c17583b31b16009a0bfc3ff02732d3406b87850f0634945a2400f801e2d0a013cebb1cfe286c2638e8b081a226c7a380268107020c4e2400f968a003c5a7813908be118424b8b4110d200245a68237047a1b243d38b4f06b235bc1f3840482732d3400486c914f604e41d980b1167e2d044da8b450776211c24c87090c0904e60bf8505169a002473f8f810272354446082730016003c5a7802f07ea0ae4767823b046e08b411e86c91d7610641ac891b10fa2a24037837500be36bc6d588311066067c30b81cf16822de416382eb0c4a103431f8435168a101653d83bb1ade34e424e840518b510d620c8ebb1f5e3d1c0588ef913e231b45128ef11db62e447508e8b1b16286a202cb03093d05fe464817f16890ece61a890d121211ba0bfce6902723544460827300162d340048a7b14e209d46d78617045a08ec15c8ce5021601bc6d581cf0c3e2d042a1805f1f02003c7d78b4f08ca3d6c7a3802f07ea3b3c11e84ff05be05fc0588ef906ea1e145928ebb0832067c6da8084833f04cc029417f845a08ec5a68b410a86017c734800f167e0ecc5e98b3f108e1e9c53d86c910d2067c65e89b506ce05fc1be43b3827235444608273169a09d46d78ccf118601bc6d581cf09fe2cfc6b287a1045a08ec15c80091832374c16388bf0016185c30f884714f60eec5a0854300be3e040078faf169e11947ad8f47005e0fd4767823d0d923234384820317b2084c75d819f07a6014c77c8d8b09e10df633882be833f2d3c1ac80090d920fac36c8d39080904e65a086c90d522d12029c5b300a501a62a08ce280a70d64609402982662d0a013cebb083231ba007c00f0a8613dc3b7400f801e2d340548b4115ee2cfc5a28935123e0492012c183033d003e014809f053e01a40128b4d00d20824007812b1689003e5a28ad3001e0824029402584760884116885f03fa125c0128027167e138c46489b5050e110c4e08265057e10d42c984e9161904ae5a680dd1a49014e57b84b710c2125448f805280d31ed45a2402980522c0c2b58d5b168900a63648b4d168200a403489e51a46149a034c02f07ea2d045a682b9047608b42bd83b3077a1044434812b027100a61be882d04760884017822d0572159c1fa83bd00d20ecc0148b4d092a15b44c48a85168915b65bb84e91b4604ac03c8b070119159e5a68af7096e2d121bec35d0af62d8c5a2413986fa09946d14029805204e229cc8a31651148e12985cb0a462bca27ac675135e2c8a263c6211cfe3a2a0f7cce502162a2403781ee8987367c68744bf8e9a1a8a257c9cb1a7d0fce44a829307d90a2614483f2861b07f41868bf0894f230c2634499908e19fc5718754892312042448b6c8847272c3b543f38046007443c43bb911e28d41ca43b99bc236445fc43b79202271a196cd6d183d0aee5a086bf196e07fa159c2c71b2107be5a28d9f192a2da40f041ed84d6253a0ddc1ef037607b45ad409d96960084011809c84f7008c00e862284bb0a945a541f783c222920fac5d119f1061e59f81f107e5060e3d787c1048d05d631b8a3e829326d453d88890c661c2c47741479b82375a023c6b1008e302c47b413d91920c7a09cc027065902e656e89fe80b7218c41f4053857e231c5aa402f805e014c5698b4480a72d040178b4d15ee1f04563802f00a605f402d8b3f024a2d1202dc02f00b62d3400480530d9202c45a080b916e21f0457b8ac702fa24841bc8139057e29145aa413995ee1f0456388c9133626dc32840b9969a0b7c5a240a78f3e2e6a02dcb4300a60a7c15c823b045a2d2c09980a70b6602e409c8c6506b20d241db805b0b66014c364852f02fa23dc0ba8b3f015a125209cc053014e02e4364852f00a600bc0be8921057e035a095cb43169604cc1a4805f10f902e65a18b4b057208b411d8133053e10b41b58b2f069221f402f40a7969a00bc0298b4516c6356c0be8a1712420e4a04ec42d0139011634e8b3e805f00bc15c8b3f016202a40568009169a014c11e823b046e08b43648b4b008a2d3c5a18375119214bc43e8831106620b43c1878506b2266c0be805f03fe108c09c8135168a20a42a3828102921012022cb4f092a011438888c90b1212745a088690a5e08bc0be8b450f4e)) (q (ReplayFast.packedGroup 6 0xbc622582f08c7b0d6465946398a1a34bc05f40a5814a2cfa319c11311d108fe26b8869047d18be5cf851481a30bb47b380d08c47165c6cb45c9968227443638869061515fe5458adf136621622baca950afd0e0e59f85c90aea0e0c3de41b1902606c4408462195862d2a2bbc6130aed18562d886139cfe3a1a307c03703f9181622487e103fd06065a785b31a8100ce0c080328c031abc4da899a8bff07840cc45f787ea10b44d045f58bb6112c28045f3877e2d02275c4eb171e359425345eb8bd62d122f8c5e705ee064a2f6cc171aca322a2f5c4ff162517a624e8ad3093d1786101869f17810f0e1e18b428bbf0d241cd45839682339445584ca891f1e8460f40e585da03921e1c3c70786123a273cc4d167d0fbe27383ef0b05170e3d08c168b7f07040de80a287a30d5443840939a92024c49d43cb8cda0f2c1e88a9880db01fc03644f989f233822dec893135623b22dccb450cfe2b8c5dd405d852a0b3202cc05d00b1042e0858b8f1aca322a059c61501650a7600584f70c2e051c14e419f833e2d0a2dac8cd0c9908d61f482348b633a8c5c845939d4630922bbcea30c7915b67508c2485470a8c5ca44c79436131a2b3ca1b1d19148e45f84c684e709cc6d644f784e636ba005c27300150cfe19f85ea89e70cfc2f644f1867e36aa275c8c309e5138e461860e8217042c27944c59a9a2cfa07ec16101f912de3be8d4e8933005468c42f185a60bc2243c3651a390b5e16b8a5e82ff0b940bf447792162f52017c02f16850076360801c83eb15040fa446f9ab62d3a01dc03b167d0a36167828c888f1aec47b444395be259216ac4531b1900de16a80368873135c208853e8293052459f403f807e2d3a20dc41b0a4509ee152827a87cf039c375439d9206324a009c173002501be21c88c30c1e09cc544839d00de0f9c64a8cb088731bc45a0443593a226444d14425932233b2202c8c5122a24da1c7c9a7071d063e464818e8167185c059429d985e0a72059c0b305390ffe54188c914d10fa6085860e87cf36bc6d581ce828f36d427f814687b30aac43f439d801636bc30b41218a4204821abc3570d2d06e65228a7282bf057c09b81b887271314661437d99ee1cb467a437b936a1aec18f41b19686135c13281b086571b1c5a0432194f61b6a177c3c312ad0b7647488e7112a24ba163cd31181d0ad642885c2851721542e1427796821afc5f4418983120fda0aec2ef1699055e0ab815d102d09861ac887884bb3b3c3ea4259975e2d3a11ecad31ac2080c5fe89be80b71e9c420805a84771e9c43486a48333176c4c2408396da020c0cc4237969e0dac507422d884a096450f4221883a0a2a01cc1fd00723452104cb0112b10756518821683a322240ff4185801e33620c1c2d302f20bc20bfc5df1209052640c81d482730c845a54133952629dc539412d8692080412e83bc81a715e42ae895c819b39fc5a584c70c4a2f2c45f40cb9ece342a062cf5b0ca6369a05cc497002307f42988035002102ce6878c2e812b2d0c0b08132810b29ec444843881070f6459f404987d22d3201fc49f178e0db2017c16512cd00964da8442803b2484341400f968a359415a800b1236256c6d78617168600940078009169a11947ad8f47005e0fd415c8ecf047608dc116823d108e04ac0248f8101062d3416f8025108e007469280dd01ce20045a0401d9aca0ad4005891b12b636bc30b823d005e0ae40048b4d001e009411b812b00920b7c01f806f1b56073c116823b07ea332c00e80031686067c5bc82c705d6362c50d84c7119210642828f81108e3b3c3648e7f1d163a8431e863f136a0dd43198785010a1b244b580b104ed021621a8bb102920df2041ce69136a29ec1ba832310fa232432c80b910661e143c1806f00be025420c888903a2067c6d58ebb057e36d40e7867109fe349430f8faf010a1ad40588ef8807f2ddc46788d10d4e291200eca7b00122d3411e8237001e04ac3938049047a08dc007812b004a211c11d8221005e08b410681050cf200745a180b30105007618380cb1686012c00e820d0d92017c336803f0a86019453880c50e6625ec18e40cb841a0c1c0248b4d047a08dc15c800f02562d0c01783f5047608b410082a5090e234c534883110661e143c181d11682067c35240b38eae1fb2024c23d046e003c0958b4319b62d340078025047a08ec53d8b431192025411b89b5108e08b436480b9112a223c27580cb00122d340128a7b119226d4364812d001e00245a68025047629ec05c889509d622245a188c9136a14d411686c90162033406980b3092e110c5a08b57041207fc1e3868107862e2c024412d8e82358442388b281972d3c2c488b300d20d642ca80cb0406000c3a080cd01a6125c1ce8349039a04b45b9412b893a2b4c2c440b9969a00944648009136a211c3b88129004a2d3400488b30e01025611e8237001226d44238c99112606cc4fb87710e9e09b451688b3032100966688095046e08f415c800f004a162424e8faf02722cfc0588b411cfe339477c8009169a3b3c20c83ff0e222c0c5a287a710d21a9437a88c30c1e09cc0058a891b5e185c6cf8d0f0b6a0b1c1758b4509fe36d46a88b4d08ca3d6c7a38b431aca01bc3d08cdb1b1639a450d8e731562131c7438ae9185218f4612863f1db627c432c8ef10ca6) (ReplayFast.packedGroup 6 0x3ebc17580270bc633942f741858226047c0c284bf11ce22244bf81ff0d1609da260cb4d018a2d2c53d8b3f009e0c8c46483750ce6043c0b384c1018a2d341ba810f119229ec3398b4b167e184439989910d9a252c5a087b3040e29ec676868d0cbe058c1b08b5300fe1312260cb4110fa1b1c28b8269887a06f426082690b6d145e1ac8a7b018e34942cb84b504a211cc23d869500360982209cb010d1e1dac0d84217912626ac28b40c58a4e031410b80c518e22d0210bcb4b16821b1c0b28535009e104c3e3821688272d2c02784128a4f031444989ab0a2e03145a6896106b20fec5a0823b17b1145e08f811314f610ce46488ee8827104c2ca853506b2059421e8c65037a014c21584330b450e2e21e820b0715031659f8165018a2d2c10e40c58a5a046408980c515160b8a062c52d0a4e145c77c8d510a6603145a045339aa214b4089811f000605943d0852706b239fc5a585171df22cfc66d8a7b119204ac73488e7136e18e46cf8f470a662d021a8c7a119a2138c6b68c1f19ae36f41a88c1a818b112c7a384e309d613dc0a3811519ee1e8420c8ecf001613fc6da86191d762d3423286431aca129c60d8dbd19ae0bac066840d0c7e27c40628faf15a624f416f8378818b1e8466884eb094e306c6de8f4708323b3c73f8b4b1d7633942f785e3194e16c476d8ef1144a25a406289ed04ba225c6cf84c88a672d342328f5b08323b3c75d80f101f22ac427f84e309d613dc0a38db51b5236f466b8b21190e3b6c7788a2512d23d9c7bc800b0c32187c312840d0c7e27c432986431aca129c60b85e31ce63a1c614825d13da3d3c7b18f75099e21ec7d7893d05be0de2296c52d0de22d02296c52d1682112c1ac8b4d14f6031a296cb41025605945a58a7b19b60d643d38b4d167e08ec434852d127a358457b82510cee316c00d82df017e223c1bc89b702120fb2296c4b50e4d149e1ac8b410a4e112c5a685c914f6031a293c517169a1ccc5a0852706ba33b2293c7a7047631fc1fd8549093a1c9c3218424818f08ec3d38869018d145e59f8b4b02fd13060e080530856351c57d837908250b8e422877d05c512fe08f8632896f1fa42a344af9406281c40a438384da18121b3c26d15c108761318251001e07841254217913a232201dc6bb00762d3c3da8b4d0d6e211c293883f021e1e0c1bc4211809e09940da418f957e306a039c4370bd500be0278265005d00ee3d386bb00e600ec2ed417d93a612ba074c20318b61cb44df40c7815e0eec06385e8807703a45a58073136a1adc0b28b4d108e013c65e85330e02043c5318a5d02fa0eec2218b41047621b401d8b4b085a05fc5938c8d031d00ee22384af0e0600ec5188517042e1a8a01dc847170a1bf4381803b0d46352410842178536085a0c7c29f009105f61ac844d08960b94392818f05d23612074cb4b00e62d342d9816506b207842ff800f04c6092c5a085e904a235ba039c0730bba2d2c5a686b70dc6111c4da88c9197a05ec07483f51192013c29687c881d31f2422186ef152a12bc5a0407396962d3435b8847009e05f410386710d6603a41b389b500e629ec1dd8b410d162e0425f40e996961adc0be800f119203740748b4d088e063c4da821d0f92110c3778a95095e2d02108c7710e9901ce1ac88470d66003c10383dd11722d041c182d500e608443354383840e07f4006878b02c6288459f86710c7626d42d74367908e0d640f085b316820e0c216800f06b219ac251878b10721fc41b3438394f617a435083bb070508761ac81e10b662d043ca8665163612746b7417d8d762d345a588470d6e23243e48a93152a058453d879d0f7e10b41ac804f136a0c8c65e87010a5a110c08782bf11121d443c883ed0b9e0ac431d829b0c961a8c260841116821a1c38186f70d3e2a441ca817d0c362c0c62a8951043a12da30dcb4d05361a8c343869f14f61bfc62d81910f4623c430d8bd08f8f16cc2df843c8f83367c60b47bf8d6e26d465e8701021e1b945a047b180fe139a3cecb4b169a1adc02786e3088e26d44648cbd07ea05ec377822708862a542968b41095f1c0c257452d86b216cc1318bf70a5a304a3cac1e10825123e6b6848e814b0414052461186ea043c3084791823e28aa3b8c11f17c50ae60f082b90cc91d5607c8103015d168e57d8a990b46127a0c2c2d103091d462ee840706c20b440c243538ce20d4a39fc37915a624f2399c7b5124d1cb658185e889330d6400b84510931032e7ad8b4d1e8e119469289690ca63ebc06547018f621e0c65e42e585ca176452044e585ca1392379cc290b251a9e4498cde8b5b127405744c58d3e1c9c0e8c395093a357201dca7b0776211c35385ad00761974262810904060e5430e81d08dd726d4372c8c9086912f66148897166e12f2371c8c906f51b7656987ca8db7183c364c41d00f60e5a361cca70b61185673986148d7f306c21b44bd897a33021eec45107b918562b386148d7b367c60b46b790d22d0235acc8f186d1aa65718c9b04d91a9e08a8ccc8d3b26ec308469b8532165c1cf4441885611021cbc2990b2e0e5a34bc0f90206041c11e468392162b1a2d8cc87113216c21ccc39f129e0e6459f807f1386211c2d746778a1a34ba339c78314d11976423865c8ca316842c885848c9b051c6d08d0e8c2307fc4c888a30c21))))) (q (q (q (ReplayFast.packedGroup 6 0x39fc066840d0c7e329c6438edb1de2289417d807d112e339403741678f42367c60b40558056354446084eb09ee051c00584ff1b6a18643d08d65094e306c6de8cd705d608e45a78b41082e0d6420c8ebb0d8e2d2c007823b10d21e9c7c08ecf083e39a469c852307ca103431f80550bc639cc30a8edb1de239fc7438c290faa0be40b38ccf167e35945a088ab09fe36d43d08d5119ca367c26440559aa2129c3d087c0805708e45a084171eb62d3c2cb8359167e1b1c0b08b4b001e1e846a88faf0bba172c111842509320a64015839f0732257420a863b16c21bb401c81c3037e01541b344259df2230427584f7028e002c27f8db50c3235942538c1b1b7a335c175841708323aec363823b10d21e9c7c08ecf1cd234e42918e7f081a2c8431f83e5190e3b6c7788a2517de178c7398e8705f603946148b0e87cb04145588c4f18b60f941e38b0312c50f465a7859706b20584128801b02c60f7420584d107a212d45a9869508e2354a17ec47908e235a2136c9ab0cea21a43d38847190a1c0433f8b810f0a0afc13687e111ba0bf220fc42d05a22bba20bcb3f190a1e144348701108e1b1c3d386751a1a09b44d789d5057e1c5c4d187e10e9a1be4351438f8c060e3c76d43c19d9e106431f438f8c26164a1b3cce712a101a62e8806886a3085467342e39b6a225c61484bd1982040c171432391120afa17ecc5518b50ac60b08251031909c6138826a811302241e38950855f00dc20e8359090e0ab600980be852721f466e409d854a027212ece8718521f520d6cd3f035a14fa11ccb4d05be34943c2837484530d742a5421796ea311a090c2510082048206ac04101a9082625083cd079506c634c86ec820f1ed4156402393960e3a010c02300421882078c0f101f22ac2082c105020e2ac20bec059023e2d3209fc059169e2b4c6658b4c81332d3c3da8098823f2d3c57b846e822b0d642cb84930a12107c2d581ec821f2b040e541099cd2320c266859281c7098414981ca818b04fc39f40819d7610645984059818a07845a58b3f010205fc0408b4116962d3406287af00b22c044a68229005d016677c80591cd2334427180c509fe2d043788b4d04ea0abc0f78b3f16960b7c53d823b119202040718ebb0c2a0ca47398567001636d430c84f709860bac29185771aca1b1c0b08d5108ca1e84767835908323b6c3208ef1144a0bec73f8e8719ca0bf412e89ed05da195408486c705be2b4c69281e903ce08140878a4f0b6904260d885fd0bf20454363886904760f04191817d021104565e4806f19ee33d408a86fd01f6266c4db8639054d04264db899a81c72b8c10b8d77015e04241728b24810301641948e69018a2d0437881ef1ce6138c27f8b4d04ea0abc2b3800b1b6a186427b84c305d6148c2bb86c7169621f44648869047629ec16f87af1f02089c07186ef1cfe2a546928e87010223243778a7b01c61b1c43482df041205f41b340819d7618540408351023e1a4420b8434823f2cfc205836119a2138c27f8275055e07bc75d86151ce639fc7438567001636d430c84f709860bac29185771aca35443d08ecf08320c8c76d86411de230a412e8ce505f201bc0b3408190d208ec2128ecf08323b6c3208ef1010230a474a8b3704722ac408f8c5b04260f9458182b0882f269c69f416785f62f240b3435190d233dc1be86f71a7d0ca64d9844286473a5411c8c4f023e1e9415342fd912e30a403782e393c6313a158c411053d06c67a88f691f5e1f3a0b3cfaf1d763b3c20c8ca481033e040278ef9144a0bec03e8b010c22264436681b080fb3ebc12e89ed0f2501be6cf84c880b32cfc5a5840f167e01045a580c5009e0584128806f19b60b4c040845f083a01644b8406f89c603145a086f11aa213ac1578b3f169a2d2c0b3806f0b9201f2037c6f103de01bc2638ebb081a3e0412881611df20b7c76784190c7e39fc65385b11db63bc451282fb14f6038c065818d86b2107402085210d36006c5954167969a2cfc0c6816683631a3c4cb899903622724194413b82761712157c4f709860aca14fc35906922542134ca251f5e0bf2104c84914f226b20eaca9314ea07520c6cb4b0d8e190c02782df031a105c13689d9053e08245a5840e841308bc104853502a90826117815518a5063633a8cd482cf2d2c363804102c21bc420b825102ce08bc4e589d30e06087443487a715c608ec351869f0e9a208440d8891166622d43558a0082cf2d2c207415596960fd45d6887e8233003c332407d96020b7c3d38b3f008208ec37889d102aa1a7c1018005114201f454685130a42038c1ca8991031a082207ac86b1051038e087864e80fb2cfc20e816104a2065c336807d01c603d46cc4113932e19cc4c840c58226224c0628b4b14f6013c4d58323119221f411383750ce6043c13682170562192c26c82af197e10cc1a185f702220cbc168829f0d9e30d2089c0c50982046453d811305c6000c5a68b3f11920dd4339810f02ce0d441348b4086a3165c69284b504a211cc23d869504c109a606284c1023229ec08982e306ea059c0878d65119219cc5a5887d1aa235e408a8cf71f02013c3638269018a130453d8375021e23243398b4b167e0d84205818484d33be42128ecf04d209de66884e309d613dc2538c1b039e002c30b8b4d1b6a13fc6928dbd06a2) (q (ReplayFast.packedGroup 6 0x325c18381a512ed003e5a58b4f0012009c22580e906b212740248b411b022d3422f8461178e003c53d8795007234e40f480c681d32d040138009169e2d342258d6e80932d044348b4f169a01240748b4b0012009c2258ae306b22fac24e845f08c2125c1948d8102f22f1c0b3821d002208ec00681e90506325c2f48369082210e41d589d3035a308c4a78a8713c103a65a5804904a200240138b4f08be118424b844b168221a46c087a702f22f1c5a68167043a004411d820706e607a403b80c501d22104416875d153a11240ff888914f606e458e8129152a1b42074cb4d040e0ca443487a7107e298c15f886d11120a0c6558162818b1a7c0578a9b032a2ff40cd8d8301d101265a580c517d612745a08b3f1b0234e436c80270a6a00245a7844b169a1a7c1ac88690f4e2f1c0b3845f09fa29ec1f382df197a1e544fd80c714c6222426880490576013417340c58012009c5a7844b16821b645a68d81167e26d453d872711921d02004c0090de22d02052c3570c1d01164228d010ef60312004cb4d014a2d045a5811916c6247c490846f15e204fc1948ad3004e36040928009008a077c0ee8531020e24146b74119827e07845a58045827e36040928009023229ec69c8044827f36040048ad3127a247c490823b05be0afc2da873e814b049401380a519b62d2a052cb4f024a02941ac830e814b2d2c09f8d511182002c27f8db50c3239a4672810b09ee051c30f8faf169e2d043d080091e8e009c7678a7b031a26dc4da89ab19a23aec20c835902fe367c77c8da91b7a335c291840d0c7e27c47ad8e6908ca3d1c76780a51aca0b5c2648e731906159c02a817c831b009c00488c9169e2d0411d813f1aa2230400584ff1b6a18647348ce5021613dc0a3861f10d21e9c7d787a11e8e3b3c20c835902fe01f46cf8ef91b5239fc6de862519ae2c84663863f13e23d6c0858da91b7a39a42328f471d9e2eac75d8d65190e322c76d8c171de2178c5128e73031a2e82111ca7b03ce07a40088c5d112a04a434f8394827f2d0409280091b0234e45a7835914f621a43d38d6f077609b2092cb4d004e088a083cb4f057e041a004cb4d16960c8c56982390012009c69b832b0f4e08a44b082f9119211340bc8125027e1434128827505be34941bb862309a2325c6b882c90b4216ac241825f003618e4021887710950c8e0138b4f05f212d40f381e90a1a35fc5a5412596960be41918ad3024a24f2191c027089a08e40048b4f096a079c0f4801085f3009c2ed811f169908e6013850d02f208e417c85010a6a2d2a17ccb4d05f22b4c49e8125167d0be60138239169e12d40f381e90a622d2a092c91f024a2d0211cc027167e176c5a78b63123e04945a04107820e08e2149c5090b3a10846c7427780f60f6a13ac1790a6a0ba42fa426d8966316a12bc1bf04ae311a12ecceb1ce508e63da88c9057e008c09983ee82fb28943ea817c8447176c08f418f8a9a21cc438418d84ba27b20c2c895154505f64f68ba082e3144464f4167807605f20b1c4110359043e6688cc082070d542168c650052304a07dcae3173a1a7c36a4027804e1bc45a040f19506189c68240e5806e121a065c7970f3e043a055c25106b2165c17787b6804f009c11c8b4f169605845a086c704c6025443483590b6621f4149838b033e0a7c02786e680af1cac02b40a599ee33d4689872901f60a9a02bccf719ea344c1be872900ad01be4e589a71335016e59f86ad0206029202acecf071d00ae1fa842d045d009e5a6805b16821b1c037802b05be058411d8d511182002c27f8db50c321e845a582391f5e2d3c7c08ecf119229ec3e483750dde0eec54a8d6504ea1e1427b814700aa0bac0138a7b11922f641d988931356103c0944027804e0d643c2832914f6232436382df02c221a4207840b120a1d2428b8185035a1a2c15f8889072a04a44bf816a804f3be4055802703de145c13b80f90e45016e11c8b4f0bba3be401582df1e8e2d2c5a0823b10d23544460800b09fe36d430c87a70f423e04767805b06ea3aec73f8d6504ea1e1420c835900fa13dc0a384a7183636f466b82eb019a103431f89f1019628947788edb190e329c35e85e281572a541948a7b119221a43d384471262272c3b58d3f0d160afc0b884af072901be5a08b3f005608ec43487a7197a2cfc3568d6f119229ec3e489b5104a0ca45f586ef152a1a7c06089fb0cba0c8a02ac7a11aa2335c0c78dbc8057015477c8161005609445a58b41047621a46a888c1001613fc6da86190f4e1e8411c8faf169e3e04767806f1d76063420c83591cd23d6c6b2827509ee051c30f8ce500fa322c60d8dbd19ae148c206863f1cfe2c846438edb1de2289417d80e513da1f546148e871ce6178c6cf8c1680fb03c41f2406f80aa2d0402dc6750d8e21a43d388c9135630d4117890913a6272c15f8d0100b629a44248a770ed62b6c5ad8aed102a1d84591873918b610ec4b7405580562d2c0078b4104722d3c2ee816307a223244d5826d02c62d3c1b5825102c2165c20583dd09a208dc2c48b5308a633cc03d83e301560eac02183a107e60bf2015c4ff1b6a1e846a88ccf09d62cfc6b284a7183636f45a58b41082e00ac11c8faf169e0d647ad8055084a059c2f185051df2230427b81470016186466b82eb08323aec4558f811d9e) (ReplayFast.packedGroup 6 0xe7a20ac86f13a615d21cfc39f0d45104e2bf88c914fa2a545018a0703c61a7c31a82cf0d162044205c81b05361b4447343e987721f0a1e8cf5b0aaa2c0c75d800f06e609cc0a38db509fe002c6f08c2f05d639a4291840d169a29f41dd857f1192079c0f483671df21ebc3ab84651e8e037c1ac841916822a545498e7f1aca2c840b0831907a2190436580ad044a125c4f880010ca60c247678769144a2cd47bc826d0c0e3e0455183f300de22544fd81eb140e0bcc40a43d1969a359473f8f5b0aaa003c0f381e906ce3be473487af08ca0d6420c8ebb06e62d041e887af07dd0f461e88b031192037c348840501d609bc41b87810c910f46767863f13e2194c3b48a25166a3de413684cf1eea3d8c13a8f4f07720fa44f78e7300fa300a184cb031192037c34880eb01bb03743c083088633185464383b90042029c196431788323aec7c081690596058c3038f79166a28943b486150772359419642ed940e078a11ac4ad09c221d43d241159d76003c1b98d9f04e6051c6da84ff0016378461782eb169612d40728e690a4610340f381e906ce3be47ad859707be0d6420c8b4d08ca39fc08a80ad044a08c424b8a4f12e60a3c7c0894f075a0f1c767863f1aca123c1dc86151ce61da47438a2505f6194c0b482cb02c6181c7bc8c4313de3b5c7618c291d26188418b8318822b003c5a584b503ce07a408a800f169612d40728e691bc20dcc6cf8273028e30bc73f8b210afe2d3475d8db509fe002c1758523081a232454181e703d20d9c1ef85ab16061ebc06f8b410a862a54549830f0e1a0fbc1f983d11f02003c5a6830f1aca11940f381e906ce3be40728e690f5e3d6c20c8ebb06e62d0411a86f50d462ac43488c8705d904561d9870d044e14c429a811486330c640d740eb8d220eb4075850a87e70a6c3b5806f134e20dc444877285db3b3c3208769144a09d417d83b90ca639cc0b48e87059630a417642358f5e165c1ac84d717b6292c408825504ca279c5b9804d039a08d426843ef96820e821a8c20103920d421f4cb4104a2292a1f2c00f0f5e2d04343881f14c211721e8c531022b14042818114876705e45ae43a18d4a0e7e1288a4a8733339402b438f8b96165424f438b9b3e36a21bec1cd1aaa0d221bbc2670a6d0b6648088ea81cb07a40f380e481d71b04075899118ce057c4aa41df9d9e077a07fc69113760b62071c359083a03fc00c801f01c50dce67283e882af1c0c3838816827704ec0ab8c7486d31a1c25b43678f16241209dc81f02750d767c08606859f037c52284db059d0d5e3af826f0f5e2ef21aac45f01710cfe7bc84ce86671b2c41b8a4b0ec22232195c2450a9202b405489f48653177461c432793a223241ba840511061de436083238a5e0aec3c08990861f05e40bd8a6886133184167804f0e9a20441328d75076a312a17ec6af11ed0be64e886c1123214ba179c86710de2d6a176cc8102c50b9e267826c85bb14c439242d98d82057c415883485af3d3c7bc8f6314a209b60b3826c85ab35946454239966a119411c42cf906e33a2164c17303ce260215dca83119229a215cc9330cf908766538e7307823a1c4f88c290ca6015410e422982d227bc1144297948a1d8a0e8c2cb13de07440b14293944a27bc1798c430473194c11c4229988608a20eec0c503b90a0e00683090db507e60fc87e9064d09d63d0832c84db058c1654269883a0e5a02bc7a100ad092e31f89f10ed2194c5128be6847718fc3b489f104d108e60b482299ef208a41654235851e253a0e8c1d10c0d08760b48a25043a0b2a114c60702c507760b4876903ba0b0210ec75b02c5077e3b481dd963e058a0e8cf79032b3d3c0ca41b99dda0b620dac2ed0ca906b61768f68833725a432a419592d23da20c6cedd1de505f676d86468017002c30c41718016185a0b4cfaf0cb5059e7d7860c82c73ebc305415f80fe15120a6c637029902961b280a481e31e040784011894a00420aec6af0dd504fe29c81fe809310f4024412182c20482097c15f168504963d686dc823f0d64328411986ba2472089c5cd0525041e2e38170813b02745a5403385d200ca074c099067d00763dd801c818f0b3c1ab403782d20b52006c00d006d03163618b4a813313ac278409385520ad202cc29705f9015e11a8c1e804f29ec67b8cf51a26015c3948adf0e4d003e0048b41004e02642ee8009013201644e8800e80ef1cf4413405980760162013c009168233b448a8919004e0afc1ba402780122d040138987169e176c15c4027801222b45a089d10d8e1a44434800f09f2009c2ed8b4d119229ec3d38329044e0dd4202854315262a543c28aad057e104c4e48112809306d41a2826509ae2232022ccd10725009e01d8058802307444fe400f96821b1c19940098012003c5a68045168100265a6811f0012009c007857b0abe05e4024825102ba004428980d48023003c3da8009004e117c23084970afa176c3328b4d168221a42258ad3127a248411d8af702f2094412581670af6157c6c083291696004403b828300f613bc1b480c5082210e439f844913a6272c3148d3f025e2a1c16e4049967e211c0078ad3169a24f4490891f10022d02007c00f0de22d02007cb4f0092003c5a5802702f2094404980411a92002422f8461092e2f1c29a82d30c1e28841b981e900ee))) (q (q (ReplayFast.packedGroup 6 0x13401980310e1a140c0888379007900b63f58669130216ac26b802d01e2247c41e8ac70bae316c56589a7055211645ad876b056903c65a687ad15ee1bd454188c9061e0ce45a0841501be20dc011876b0d46205434581ff18c203c41088703136e07344cb8119156a09fa075cb4d01be00645418d951509032e53987811a4901963ab8a7d1a86349436288d10f02189c53982ed131900f60c7804303da084c0d7889509ae23a43528484803f116415a4003969a0c3c3d68af706b22d0407282690d920abc00f807f000619a431e87c50ba6172c6ca8883007a20f4024cbdb18b5006600c85db044e2d34549800f1696019453e80190bb635942328f470bba3be47c085cb0ba62e645a0841506e636d427f800b01be0d6420c8ebb1bc2232415d83bb064e15fc18787811d9e01243ab849d0eee27f441b8bc503fe28cc5038a0300de1a2c179880c80930db47ad8b030092141473f84191d76003c1b98de101c63d6c19684f7053a051c3128c2f081a18fc4f8865302d20b040b186071ef22cd45128769018a323c6cf8da8809339a41f983d7009215fc4648b4d152629f43ab8b41082a1a1c0658bc5111226c44fd81eb0fa2281c3f4880f0b52219c17981bb03ae1dca065cb410d0e0d640f18a6104ca281c5b980cb0729012667d832d09ee051c6178523081a18fc4f8865302d20b040b186071ef22cd451280490ed1032e0e6895e81870e9c19a4065818600642ed8226809339a430a8c8f1b3e36a201ec59706b20abc20e829900960d0401e869b039a0124032852b01ee07b2016c54306b2165c1778b41041a1a1c40f81e30d4a298413289e716e600b402681cd0402253c00981c9038e0a3c0fe887504ed030e00780190bb62d345a582bb0f02232454183731b6a13fc0058de107be150c00f8e6907ae359473f8a931eb6177477c8f810b96174c5cc8b41082a047c06f84191d7611943ab83270afe3b3c1f980cb16822d3406f800f169600642ee88c907be150c00f8a93082a15fc1f985db064e3b3c3ab846505761e04541830f06e636d427f800b1bc239a41eb8d651cfe0d642cb82ef16063d6c77c8f810b96174c08f84191d76083434381cb065a13dc0a38c2f019a103431f80eb178a22240618a01140e203c43386d10f1a0212075cb410d0e08342a183590b2e0bbc58181e307de298413280ad015206dc01681cd0402253c009877e819703ac5e2888904ea13dc0a38c2f019a103431f80c3140228cc34f8c230c6a04a447489a70da204c406540eb8a860f7c5818b4d168203ac503899481d73b3c3ab8b4d08ca003c18783731b6a13fc0058de11cd20f5c6b283df1eb63e041ac84191d762d040758bdb00fa189420682750c7e13dc0a38c2f1642321c3b48a2505f6194c0b482c102c6181c7bc8c4313de3b5c7618c291d0e39cc6478d9f1b5103ae1ac859705de2c0c5a0800f14c21a8c40889e704ca012c0268b73039a253c44a828f0936280408b8ad903fa125c1798cf30e1a0d42065c2f30569030e56c8d9f1b52323c30a8e730ed23a1c51282fb0ca605a416081630c0e3de462189ef1dae3b0c47c8c28803f0d6436482af083a1a6c025834107460e9c1974019801e2d2c1ac8b4d1682045400c85890b0204ac58180c3022a00641ac8b4b169a29f43ab812b13fa281c2c08b030b122d0406f8777106e032c5a6812b1362225406f8b41001e318c00f81ff09b616d41288687048a2ef40b984968197104c3d58bc509b616d434381611779030e1d989810177135c1d98a7d0eae27f45198a310da6105406f857f0eee20dc05d84d70d161eac09d842314c102ee0ff84db18c229bc2da804f0a6a1a1c1b48049139607e41fb401f840e1a2c45c8bbc8033045453e8757169a2d045a5841501be0d643d781e703d204d475d800f06e6367c13981471b6a13fc0058de1185e0bac0f48b4b03ce02947348523081a2d3408a8a7d077623241b38ef90f5e11947a3835908322d042aa8f5b07a20ecc00c80ad044a125c672800105120c2428e80a71d9e18fc4f88653062e2a8c44a801f136a1c4a00fccd107320ee430a8e730ed2289459a8f7905ce3dd47b18f4f13de3b5c7618c8306b6305c6b284ca8033003c5a58115169a367c0f481e7014a0f441d98f5b0aaa16ac5818ebb06e609cc0a38db509fe002c6f08c2f05d639a4291840d14fa0eec1b38ef90f5e1d5c2328f47023e037c1ac841916821c3400c85310a6a140400f88c9075e0ec420280eb106e1e0405d401f9d9e18fc4f88653003e003c386835916821a1c40f86a503c62984525826504b609545b98281039a030c03f88750735007e6b28f5b03ce07a41b38ef91cd211947a384191d76007c734835903a639a41e380cb189e0cb461483b91ce639fc74341d3929e22544fd87530d3e2ac43cf8c29065a39fc1f4401f9d863b5c4f78f4f1ec63dd41738f79166a28943b483191cfe2c8200ccf5b0aaa16ac4648ef90f5e2d3423280df06b210640078373168212ac3c080eb1d9e18fc4f88653062e35e400c801f0f3e074c3c483490e9a21d469a8280826b02941b38585093a1ddc15e88c90afe2a6c41b8895146228cc20983b3082e02b455184ab09b61a2c210869f0c6a102c351827f10ce0bcc09a86d11396267a210c81f0cde09fa20bc57f119229f420a83a10d3e18d4167840b0d16) (ReplayFast.packedGroup 6 0xd6424f80931d9e101441b80cb0152125c45c82c909ae00c2065c00f04a20912049c35900323d6c24f85a10b562d3401e800f1aca3e041b984ff1b6a002c6f0801f1cd20f5c2328f471cfe106475d803301623be424784f7028e30bc066840d0c7e27c432981690596058c3038f79166a28943b480c5191e367c6d4408785e6203a019c00f06e613fc6da800b1bc20f5c5a6846508323aec1228d9f04aa093c139834b028e1894617840d164218fc643876905b6194c0b482cb02c6181c7bc8b35195e3b5c7618c291d0e39cc64782751b51007e0078b4b169a00f42328f471cfe000c20c8ebb06e62d046f0840f01c63be400f845f1b3e3e041398d65028e0cb4617829d1b520334647840d018a19044f883271d9e00ca00fc0191696000c1ac808708c2007c01f4087801e2d2c2078ef901c6141401e8b4d08ca3d1c73f8b4108323aec1b98de11f023594196832709ee0a7476781470c4a30bc206863f13e200ca03dc49f05960eb40ef403388323aec6cf8f5b1b52194c64781dc80632c0c1dd89d10d220eb42a383571052253c10188950e3e1c840f58ca0803f107424b860f07c601ec1d5839a8033003c5a58b4d007a000c7a38e7f06e613fc6da800b06b2106475d8b411bc21ebc5cc81e703d20d9c6cf8ef904e6051c61782eb019a10340438e69003202b41128231092e12540008031119229f41dd80df0d222c0406e801e80633b3c31f89f1012500665a58e7f007a3d1c0078de106e6367c1398147185e3aec27f8db500160bac066840d010e000c1ac80190136117c4a78f5b078e35947c08e7f001e37841b98d9f04e6051c6178e6916423aec27f8db500160bac066840d1732079c5a581e906ce3be401e8b4d08ca3d1c20c8031091e19041dc89f11ce6194c74381690596058c3038f79166a28943b48c411d9e3b0c5808c2907ca313a00cce7f001e37841b98d9f04e6051c6178b4b007a3d1c75d84ff1b6a002c17580cd081a021c7348b211732079c0f483671df21ebc5a68a7d00060eec232835908322d0426888b9040a013400f8ecf0c7e27c404984fd0a6a00cc7ad8a230ca600643528cfb00fa35941968c8707721da47398a251d0e2cd46148f791d862c44173409388ca3e046f08d9f04e6051c6178b211aca00c45cc84190ed228940cd81690596058c3038f79166a3d6a00fc57f119229f41dd8757082a037c4e88691160210144c8850b04de20dc342899d02be080c41589a7002218d45188a3318460fdc20582f3003d021e0078b9903ce07a41b38ef90f5e29f45a6846500060d6420c8ebb06e62d04006841d0c1e038c1b2849500020aac11084bb1eb63e0403f808701be20dc46483a5131e282426d86e108ea29ba043cecf0c7e27c432981690596058c3038f79166a28943b480c507723594196403d8006003c5a5845308a20a0c4648d6506e613fc6da800b1bc239a41eb8a83092e0d642cb82ef08963e047ad8e7f16822d3420c8ebb08ca11ec4a783c7078a072c19684f7028e30bc0668b21081a00f42ee85d30b960c9c1878ef91d9e1c3431f834b190e1da451282fb0ca605a416081630c0e3de462189ef1dae3b0c6148e871ce60e2c647403d801e0d642cb803d04a20caa039ce7f0c4a03340828c2f014e051c19684f680cb0aec3c088c913a20c8c360813e807b000c0078b4b08a61144141837309fe36d40058de11cd20f5c73f8b4d1d762d040f488b91b3e09cc0a38c2f019a10346f08d9f04e6051c6178b9908a607a41b38ef908a213443d788c91aca125c1ac859705de112c7c08f5b01be106475d847b129e0f1c0e5832d0772031473986411d0e00f41d08c4e807b11941028c291d86310451282fb0ca605a416581630c0e3de462189ef1dae3b3c4e8899101fe142a018c319020a321a00cc35909ae292c0d780db01c2177a003cad905e5000e007800303c22b5c3b78007169a006453e800f0006078456b875715a628346a18a0315a629f41ff88890f021de43dc802d9b2a2b1a003c00f0006078456b8227169a0064001800f03c21c4456b83590b660db47ad811f06e62d046f08a95093a1b4c53e875713fa28dc39185dd1cfe28cc5188d9f04e6359477c85d303c20d642d9838f08ca3d1c7c084191d7623242bf82bb064e1ddc3bc84db1d9e20dc0378ce508ae0fdc192848f000e02cc6878da9069630bc312840d0c7e27c432981690582058c3038f79166a28943b480c500e6132c1a98cd08033003c00181e115ae006400185b307be078404b85dd0b96174c5a68543001e078456b8b4b06b2165c177826316822a0c46483ff061e1e043bc83c306f221cc2eb87a507b6269c5c5807f0ef21e041bc833911922a4c54a87ad15561dac3e28bff1596136c428886703f21e6c41e84fb0126080a00cca971191000e5a68b4101be006457b87ad00ca00645a680df150623240658b4d150600645a588c9061e0ce45a084150f5a2bdc06f83590a862a4c00185db0bba174c2e58565057636543c08ac70bae2b2c4d3876b05e61a8c40a84110d161a4450e895103fe17041e781cd11ae236c62d82110552021a001cb4d01be00645a5800f150623242a1800315260c3c19c8b41082a165c3d68af706b203ac0bf811314c600b40078113089a150c464830f0b2e1eb457b83591682079c0f4856f09a2125c2988377040a)) (q (ReplayFast.packedGroup 6 0x13fc6da8f5b1bc211940928ecf1aca39fc3b48c8b1d0e289460b8c2905f60d6c7618653179201cc68f40939d76003c6f0837300063544672810b09ee09440fb8147185e0a7412281ef098e103420c81e91696079c0528e690c2a190473983671df22d345a087af02c2292c3528d9f08ba099c3868f5b06b21e8408f80a708ca29ec0498b4d014e11947ad8ebb001e37841b980031aa2339408584f704a207dc0a38c2f053a09140f784c7081a10640f48b4b03ce029473486150c820d9c77c8f4713e2194c7398b410f5e058452586a51b3e1e8458186f5156239fc74380ca8127175424e85950e4e0d2c73f80931f0202e462e8001055622541c08291097e216c43588370a79032e6148ec3188201cc05dca2513de2cd416b40a7801e047c75d8de106e6000c6a88ce5021613dc12881f7028e30bc14e824503de131c206841903d22d2c0f380a51cd218543208e7306ce3be45a68b410f5e058452586a51b3e1174133870d1eb60d643d082dd0fb208d47c0834b1cfe024e7438c291d8631040398292810f02b41ac825102c2006c2cb84b509a20a3c03dcbdf02a2098203ac3491a220a24100407389fe36d42fd8bc90bda0d6a034c2fd021d019600d849104c1014624b84d2807b0d640b0825101aa146c020841b0e1a117413381ed04d622543a38c4680670d64128816108360354181851b03d900c67348f811aca322c60b835b19063b0c6208a25166a195c0b482cb02c6181c7bd8f631e9e27bc2fd8e7f179100561998828800f2cd47bc86070c8227bc4f88f4f036a3d8c1fc4003801e001c5a680df00062d0433a8a4503c22b5c018400780062d3400a8477000d00560018a9e800f000c5a5803302f2176c22582f111922a0c4d580070002221c4728043007a134425a4007969600cc5a08b4d0006176c0bc82f1002a112c00384b4807b02b41748a2280672d3406f8003168219d452280318eae2b8c53e87631116280454b8909140a1702016c9d1061500663488b0106ad00564d58a8301be19d4522873b059d001e4d58a8303d21ebc06f8675148a136c5048c61040a13740c584d113ea22543a682e1000e080c3af8157119624a4495827e800f1a1c35287dd0df60ae2001cb4d001e0d64001800704c607842d98ad700ea00542b9898102f605dc45c84a300022dc43ab8a7d076627f43278a0714061ee42c5802c802b003c00c85dd000615642e98b4d06b2001c03a81e115ae2d0400a8a7d0eae098c2d98b4b071e0aec4648227064e15fc43e8233152a0f0c4a78951112a026c20889fb006604dc1da80310d9601bc1fb818910ce14fa019cb4b03fa0134105403184c6117200cc00f000e07841318161130100561ac82630b66078456b807516960e3c2cb845308a21d6458d82ef13ea22e424b85d3009a1c3412482bb11921de454b854307860d1414381af129e2254234847100ca02244a88455040207ec3b680510b361dd443a8440800f001c3d680030ae615f45a680df1682003c54188c9061e260426b86a5002a2d3400380031506037c2258d95150900561dd823d1a4a190c36288fc800f003c00180070aba156400a845f08c2125c1288244802b2d2c5a08b4d001e105401e857f000e16442ca8a7d00061d5c24e89fd146615642a9801f11f23aec1b98d9f04e6051c27f8db50016378461782eb019a10342328f471cfe10647c08019006235947348015002e2c841b38f5b190e3be432089f10ca605a403982ca806300f453e80030eae001c24e89fd0ab215740078b4b169a2d040198ecf0d222c0401880a9092e22e41648bbd140e02ea019c0191cd22d3401e800f169635947c08003000e15642a9801f1d760dcc6cf8273028e13fc6da800b1bc230bc17580cd081a29f43ab849d13fa28cc5188b4101be1ddc41b85950b2215fc2328f471cfe105403d85910ab215747a380b11eb600cc133806880f73be403d84970592123c7ad84d704be36a41a58c8f043a274434883691846151a03dc00f0006001c2ac855d04a20912039c163091e181c6d48f79191e2cd47398a251d0e30046204031801e0944122401f8a820dda00ccb4d007a003c5a58d651f023aec1b980071b3e09cc0a384ff1b6a002c6f08c2f05d603342068a7d00061d5c24e89fd14720af43bb8559077611947a38e7f08322d04207866711b209ec77c80a7065a36a464780c50c8227c400c8a331462037c41b857f119210544e886911602319c4c889430f0216d4255881f0fd2281c2d2808680333b3c3b48a25033605a416581630c0e3de459a8f5a800f003c5a5803d0afe23245a68a7d00060eec3ab8f471cfe2d0420a837309fe36d400580df06b23aec6f08019003e39a41eb8031002a000400b809b08be0a2441b8f5b1f02029c6b2832d00e6103403d85dd152e1bbc1f9876300de1a2c3d584130d46001c4fe407b801e37841b984f7028e30bc1ac894f169a119420c8ebb093e0d9c1d68ef91d9e18fc4f8865302d201ec0628c8f1b3e36a2018c00f0032000c01881790bb6118461d4031803e39a401e8b4d08ca2d047c08d65006217741938ecf1eb63be400783731bc2024c617814704ea13da049c00f06e613fc6da800b1bc20f5c7a38e7f08323aec066840d04963aec00783731bc20314647848f1b3e36a2018c019001e00f42bf8a7d0eae2d045a6841501be) (ReplayFast.packedGroup 6 0x179c09b86de800f005c00785dd1682011401886cb12fa3b3c00185db169a004c75d83731aa2339408584f70f4235946458c1b039e05c46f08c2f05d603342068e7f08ca3d1c77c8f811eb610646da8c8f09fe03143b48a25000e3b5c761889706b6367c60b40319d76003c1b980031aa2339408584f70f42005c2ed8b4d008a17740098d651916306c0e781711bc230bc17580cd081a39fc53d8ad308ca1a5c7a3855b1df23d6c20c8b4108ba1eb401e84d704c61a944938e69191e2ac476780c500f5004e00b80450aca156c00785dd0b96174c1ac800304a205845a0801b05622d2c018806501b20f140f6828f00d21b2c24b897d0026047405580bf00ce033c2cd8481032501a600780170ba6172c001816104a2176c2ee80450ab60ac45a683591696019401880d903da22541e286ef0aca2d0422e87ad09ae098c20a8af700d21b043628087125a0d8a043c95108220ccc530891f103621846b585d680d322541e28359000609445a0806f12fa25442088a6110461dac2cd8a7f136612042448c210325011600780170bba3be42ed8f811eb62d341ac84191d760dcc0018d5119ca042c27b87a116823784022800f023e005c2ee8ef90bb63e047ad8b4d08323aec1b980031aa2339408584f70f422d046f085510b6636d414e8147082a30bc5a580311e8e11943e48a931aca39fc06680271916103460d8c8f018a19044f8865302d20b040b186071ef22cd4512876918823b3c76189d100d2225a022c3df0b0a3d1c24e8d9f08ca29ec3aa8d0f1b5202cc1dd8d650e4630bc73f80cd1916103421b85eb018a19044f8865302d20b040b186071ef22cd4512876918823b3c76189d1112e0bf4022403186b209440b0801b05620194043870d037e00c4376828f019e0ab424b408786b20bbc0b082510036172c2e981ed10ea09ac14781b1017e0f6c01a80131a41019600d83590a5614640e18d2f00ca1bb405f82610a9e010c4db889513ae238a00bc017001e000c049808701722d342328f471696007c12881f701623be46f083731aa2339408584f7028e30bc27f829d1b6a3d6c1ac84191d7605843d081251d9e0294126858d0b2216541a58d9f1cfe03346d4840d191e18fc06289f10ed2194c5128b351ef235946458c1706b6225c7618ed713de001c7a78f811ec6336c7ba8e69099e2f2421785f91a660b2a052c00f0006024c04380b904a207dc00b8b4b024a3b3c53d8b4d150a02c45a086cb004610540b08ad30cb2119434b8f470f5a2bdc77c80a9015a37841b98d5119ca042c27b8147185e0a747ad835908323aec3d081e703de08942688561014a131c1448e69081a029c30a8ab1047a39fc03d8aa3112a0e5465584bf025228cc4d9897905e605aa05cc0ad06b209440b085970c460a3c018408796822d34007800304a207dc00b8af70f5a05842b7898109ae1bd40498557006e11947a38ebb1bc20dcc6a88ce502160a7427b8147185e16ac12680331cd2148c20686a5156202c477c86cb09fe36d47ad84190f4225f4767863f13e2194c73f8b21190e1da45128b351ef235946458c1b191e39cc7438c291d863b5c4f78f4f1ec63dd4267842f05960b1c2fe85f917920d6c6cf8c1680f71da4512810b1f02001c6b28ed719163b0c60d86b4806f0d641288161003600c41478497002600dc05f81a1019e1bb2018c01b06b201ea00bc00f012602c477c8b4b015202b46f0837300063544672810b09ee09440fb8147185e13fc14e8db51eb62d341ac84191d7605843d08b41010e367c7a38da908ca323c263840d002e16ac75d800f1bc20dcc0018d5119ca042c27b825103ee051c617829d1b3e36a464784c7081a2d34049808708ca3d1c08f80b11df22d2c36584ff1b6a3d6c20c81610f422d0453d83bb1cfe031432089f10ca602ec5a6800f0006024c04384651eb63d1c0588ef91d7637841b98d5119ca042c27b825103ee051c617829d1b3e36a464784c7081a106473f80c50c8227c43298a7b16822d2c20a8b03015202b41ac81610f421ebc0f3822509a2155405282891cd2029c7398e87018e042c6d48c8f1cd239cc1dd8f4709fe36d44338bdb06ae2ac410180311546225405c8394818f1bd455880ca8177260412685890256135c2ca875506961c8c06a8ecf13a21a446b28547191607c460b8cd106b62f3444b8ec50bf6310405d40178baa09642c0849d018e1ebc1128e6914f639cc30a87550c8227c43298e7f002e3b0c641835b05aa305a00bc0170f4231045128b351ef20b9c1368f750c0e3d8c7c08f4f0a6227bc1428ed700e63b3c5588b01014d035632089f10ca6042c6d48c8f0f4208ec3b48f81144a336c59a8e691ef239cc1738e871eea30a47b18ec31e9e01cc4f740b98da204a2053c20d03c619b42274093801e2d2c6f0837300063544672810b09ee09440fb8147185e0a745a6835908323aec0b087a116821c3422e82451496099c3d781e703d207bc6cf86a5014a0d9c2638e691df2103473986150c82024c2b787e7156202e45a68b41001e000c12882450f5e07dc0b08a4b0d4a024c3f38ab116963aec6f083731aa2339408584f7028e30bc14e81ef098e103420c81e903ce029473486150c8239cc1b38ef91b3e1e8416e80a681732b4c54280a70e4e041c05c8d7f04460aac283898312f209ac07a40a79f02)))) (q (q (q (ReplayFast.packedGroup 6 0x342b8856308ba069c0d2801917ca1b1400b401980820944117802b02aa0a94336806300d61074077400d95c6010410b889280032d2c0078003006200cc009803700021b2c5a0800715c605840e081bd169a01041288bfb18f600d416c8a390bce064c1818301060a2edc4bb81a506b209ec4c08c450cda15742b4809f186100060078de106e6000c6a88ce502160a7427b8147185e05840188033169600342828013169a00dc01e80cd1cfe3e040e081bd07a607140e181bf16821054003847708ca3be47a384ff1b6a09443d0845d003213542698267034e06946cf87af03d207bc2ae857904f2000404f8d6507b225dc653822d1eb6322c1a18307067a331c60b81d5079a08641ad886b112e0e7c2b6881b04760c6c767890116020ccc4cf403d88be11840284037800e000c0b08ae30082094410b8892806b17c463d4033881e2d2a018c00f00060584009845308a22d7c2358b4b092e1174133825102c20104376852102420034307805119e6172c07e83cb054a017200cc5690ac6091200ac1c1037a070c0df82088027232400a85dd0bb6001c5a08013003226ac53d889306ea175c51e8027821a1aa200dcb0113a21a441ce8333045d00660018041002a176c009800715c617745cc825102c22d044d58c7b044e224c2eb85e70e9e150c10b8909121a064c6d28b4b05ee0c041fa833b066204e433681a319e61b7c3074013802a17745cc8007168226ac2eb890b08ce001c00989ab0032010c68d40198026001c00a85dd0bb62d0400185b3160605841288b4d0dda07144d585d712122b8c53d859f147a1cd41ba810d164a2f143b0874f03c61782009cb4b001e000c0b08251002a172c2e981210a42309c0068013015233cc22e87b7060e0f2c0d381a5054a0a5416684df153210ac197401798d2224c53d86a8802b2324003801508ee2d3200ac359002a000c128800702c22d045a5801915c6224c53d8017016226ac3658c2105b22d345d589f7041a311c2f3866d03260a9400d8b4b0032001c0078015002e26ac5a68bab041a000c571825102c2224c53d8c21188e19b415285bd037a0d1c4fb85e7032635dc05681f716822c0c2d585a1004e2b8c5fd867514f61ebc26881e30002281c353810d06dd009e4c08589034e06940648cc9065d006e2ea801f01920f2c01583bc802f001c007825103ee05845a084d514961ebc4d58017169900662cb8b4b002a0064056858f0b12175426885ab0006094400389ab02c2006c571889314f616f46108c4704ae070c0de87d9051e1a0443a834f15322cb42158cb48033165c007858f02c213545a08251149611745a680150baa2c0c007800304a207dc3d78b410d4a1bd400389ab0cea099c0b08ae3112629ec39a8a3d0bc2308462d8c470bce1d3c002866d03260e0c28f862d01e62a6200bc6a5175500565a58359001e0034003800304a2058402080170152004c571889314f627dc62485e703260c0c6318c45092e134400a4017801e00340018041000e09440b084d509a60394631889506062b8c53d81930bce27da00ac1a1022d004e5b38486800f23245a684191d76003c1b980031aa2339408584f704a205843d08b411bc2001c00985730afa157c0fb898106521354126829d028e3d6c26b8267006e3be405680a900661eb461787e71e8e125473486a51562119456985230f9610347678e7f191201ea009c007169a0d6420c8ebb001e0dcc0018d5119ca042c27b817102c21e845a08de1169600542ed85dd0ba6172c2ac86ef1f023be400980ad015208ac4fa8f471eb6119453d87c910fa2a546b2805f1cfe009c6458c1b039e30bc17580cd081a005c01483c304c2225404d8395092e28dc03c873716e61d1c7348b21190e19044f8865302d20b040b186071ef22cd4512876918823b3c7618047003230a2009c00f002a177477c85db1f02001c2ac85cb0ba62d2c5a684191d760dcc0018d5119ca042c27b825102c21e845a08de10e1a117401984d704c639a414e8147185e148c206803106b209440b0806503da0164238801280633d1c23283751aca322c60d8c8f0c2a19044f8803113a21014580869105f20ccc63b40319d9e1da4512819b02d20b040b186071ef22cd47ad401999a2097474340178216322c60d8e7f1df236d464780c50c8227c432981690582058c3038f79166a28943b48c411d9e3b0c023810f112d00565a68007001e005405480ad13ea11947a38f5b092a3e046f0837300063544672810b09ee09440fb8147185e0a7475d87a1019a103473f80b11df213fc6da84191d76042c6b28c8b1836323c062864113e2194c0b482cb02c6181c7bc8b35144a3104761889706b6367c60b4015801e37841b980031aa2339408584f704a207dc0a38c2f053a2d2c0038b4d06b2106475d81610f422d04386845d048a292c13387af03ce07a40f7855d1b3e1a941b384c700663be42068e691ce61854320801506b21f6403289f503da00d42388479032500567a3846514f627c41dd80171f0239fc74380151d9e01f43b48c29144a3b0c0cd807302d2074200ac9d10029005e0f481e706a9005600c840516021a4400a8202802711e4679816d13e9001e1ac81611682005c2ed85dd173201142ad80130ede150c5a580310d9608ac4be805f000e00a4029826107ea225403a8321092e) (ReplayFast.packedGroup 6 0xbe5a08b45167e00343578d391686017435787ad05ca2b4c53d8b4d0d2e2bdc1dd88611ac207c43a6898b0d0e078c530802f11f501760068b4516862d04025c16506c217645a68b3914f60eec59f89b5009626d435d8c8505be00243c286e480971abc69c84150e9a012c230845f10be2e4c11f87090e4e080c2f48ad915be167c0a98b0303b601ec40a404b86c217645a68b3907762cfc0b2824d0d5e34e43a689b5023e16040958b030b5602bc03587090d0e085412d885310ba22dc1fb8a610f9a27f201acb3f0c6e215c53d8a5700fa1fec47384a9026629cc33c870b02922a543938adf018100b615f8c8480432cfc3388386801b01cc5a18161005a0d647678de11f022d1459f8079004201cc5a18161005a1774216824d001a16cc0fa82630052028c2df8aff114a012c66e812f04a614ac42f82ab186500360398de1199e138c5a18d6504ea13dc3d080371836073c6178ce516822d1403c8ad3169a3d6c53d802d08323b3c7c08ebb1cd22cfc6da8c8f09fe1eb457b8aab1ce6185402e86b1136a23240068d391cfe354474382e3006a135c3a18c5b0d3e223c0d988ed140234940a588f2806b378466784e31686359413a84f702e20f5c3d08161006e306c0e78c2f0a46103431f8b3f168222ac67288b704b6367c6ac8515004e2ac401a405d9cd2378466784e31686359413a84f70f42058401b8c1b039e30bc5a28c8f0c2a39cc3d684ff1b6a05c41eb8523081a18fc59f8b41115633942ee8ad31f0226d44648b9316aa367c6ac851500fa39fc5588086804301743b780d71aa200842d98263005202245fb85f30259008620c8ebb1cd2138c5a18d6504ea13dc0b883d70f42129c60d81cf185e148c206863f169a3be42328f5b02c2323c3d68af70c2a1da451282fb0ca62d0477c84191d7639a466784e304ea13dc3d084a71836073c6178c8f0c2a1da45128e7f1ce63a1c6da8f5b169a2cfc17e86af1a72339466282e3161e310c0ad85fd0bf22f24010810518b6135c38280a704de2ac203ccb4d1eb601cc0168de11f022d140498b4d00e62d0c0b08359168a17745a0809b03022bfc452825b00f1026e01684191d9e3aec0398de11cd2333c2718b431aca09d427b817107ae1e840b080371836073c6178523081a18fc59f8b41115633942ee824d1eb629ec1ac8f81168a36d464784ff1ce6185404d8f471636005c2d085ab136a23241208a6904a6367c03e834b1cfe021a04dc7691cd239cc31f8f81199e2cfc16d8033195e26d41ba8ed71cfe01f47618e871aa20b8a049c37516822d0c43e8b3f136a3be40b08ecf077e01f46a8809304c633740cf409388323aec73484e31686359413a84f702e20f5c3d084a71836073c6178523081a18fc2328db5191e39cc30a8769144a0bec32981690582058c3038f7918862c3c6628b8c810f35447438027054600d2042c2030cf20dfa016cb45024a29ec01688c914d100b65a18b3f010a01cc0bd8b41005a177455d8b45169a005c1b08263116e096c03c4085808e2d0203ccb3f0d6229ec4da88c907d634e411387090dde1c9c34f8a9517d62b6456f87b1002100b65a08073168a2cfc0bd80470bba2d34580869114f601e45a68b01167e096c5c988b709ae22343af802c80f301e43588017077626d44648d39082a1c24377872704062b6456f807b04dd01f659f86370ff6021433884da80f71f442734079967e2d145a68b010d2226d411f888d0ec21d7c3578b4d14f62cfc38488250406223c0d9869c80e72d140398009168501d60048b4280e72cfc5a28073167e1e0c3c2815d168101ce6428b4080e31064620406988321902032ca6916862d442df8d2c809f1da46578064806b3b0c76b818d195e0bec2fc81b9006900b65a086910d6229ec4da88c907fa0fc44e8802d162a01a41c482030a86013c447833111ea23b2035c48d09c901a65a089d10d11019e512864105f6194c114406585b600ca031cb4d1eb611943ef405d8c6e26d41ff88c9010a009426d4059806e170a029ca831b3501460b082d1009a02dc3f7400d950600341ff404793a20bf2022c5db0896060a021c27302e1010659f89bd0cf61c545cb403d8bf632ba013cccf167e2d046728026806f333c2c18b3e806b09f40684033969a3d6c11c403188ca3dd2013c8ab056d006e7a881ac80331c543de4017816a02dc5a940138cae056a000c001169e2d345698d36801f2b543d68af70d0500363bc8d94800f215c28a4003969e245c32240019192004c003800f04a205845a080010006098c0f08ad70d420d3405680a91356175c4fa8a7b112628f40138374800700040098007000609445a089ab001a2f3c5718a7b11261cc451e85e70e9e01dc610819309da005c534810d1649005e007825102c22d04058832914961ebc3528b4c801b001c4d580030026094453d8893184211f423981928003004c003800f000609440b08b410082000413181e10b662b5c35081f7069a174c2e5857101521b2c11783f513a22d2c00a8197033a1494274807114e22fdc30780a10052027c05e81388003000c0b08013000e09445a0803115c600cc5a580010ba6172c2b185590ae22d3400d800d002e1b2c117802b038606fc20e86811a562fec3368a3900ce018c4584017801e000c5a08161000e004c0188033169600045a682510036)) (q (ReplayFast.packedGroup 6 0xfb43f989f3100e080a012cb4300263b3c75d8e6900e600142718d6504ea0ee47398b4503c213fc6f08db51b3e01641ad8c831d863b5c20c804307ae09cc0a38c2f0a46103430a8069007e3e04012401d80f23aec7618ecf1dae10644ee8f5b00cd004e5a1803f168a2cfc0398005119237840f08ccf09c6367c1398147185e39a475d8d6504ea0ee430a807900860f5c291840d00d239cc27f8db500b20d6c6418ec300160bec7678ed7168222ac672841903ce3e044da86af169a3d6c015803b1aa2317c2fc81b91886004c03a8ef90e9200741ee84d110be2bac0a481f114f61fca00ecb41082a2bdc3778b45167e1abc69c8acf000a1ebc02580c114f6035c542801d0d0e078c02d891f029e14ea025ca7b15a63564025406396822d147348b3f06b6009c0318d5110ae0062003cd9f168a13fc00287af1cd22cfc0138063000e3542039cb4500d62d32031ce6915620b0a01fc07b000a079c0f48b99007e112c16e8b42807f01ec01f8a7b16822cfc00281e903ce01f45a281e113761abc69c8691169a2c0428583bb00931d3463c403f80f600fc00281e903ce2e6422582dd168500fe03d803f000a2cfc4da81e703d229ec03e8b4d08ca018c0248d5080c72d14002807b03c2138c6cf8273028e2d0c6b28275056639a475d80090772185403c8f4708323b3c021861f0a46103431f82db1eb6194c7398de117321e8427f8db5094e305c1ad8c831d86002c76b8b351ef20b9c0318f4f0372009c2fc4049968a2cfc31b885700e60084504403f968a2b4c5a68af7150a196448f8921000a07845a287af167e2d043578d39009200fa03ec205030a06ca03dcb4500d62d3203ccecf08321da203bcccf167e2d0467288ab09e501666b28059168501d67678080800b00145a240739516222425c4005800a01ac5a6403b967e1abc69c89b5119200ea02dc9cb13a634e434b8b3f136a2b4c1dd80af03e2006400e814910a6217431683f71536016c1ca406b969e2b4c69b401980322cfa032c6790e2a1d2a02ec7a7103a1d7c2f2405b91121d92027c74309ae18ba00cc6790031012e36b8203111e06a2020c26719c500fe59f86af1a7226d453d88c907761d3463c81ff0c5a052447387150e3607c4057859f02a62b6456f81e505e6223201dcb3f0c6e215c0ba8084806b29ec4da8a3d112618b4354402f969a2c044478a1103661d8434e40239202008a002c005169500ae3d68af718ae1f9a012cf47009d00366cf8d0e80173b3c20c87d2800b00140058b3f088a2d02002c00b168a0014006890b167e16cc4de867f144e0d641e489511682022c012863d14f62acc2ee84a318a62324032402592162cfc52689bd0cfe0d6451383c9169a16cc4a884111682252434b8893167e26f433f8a7b0f1e0c845b783bb09522e1c0f8862d08120f843534023937a2b8c4498a7b0e6a24fc03b400b801600145a28b3f17660092005c8c9001a16cc59f8005137a2d1411b85dd03020dac24e858116821abc69c8893001629ec63d807702de13b42f38040801b0014006890b168a2b545558b4c801b00145a28023001a2cfc012c89315c626f433f8a7b11921cd40d9896b0e9e1ea45a68a011afa1712011cb3f0d5e2d02006cb43168a002c0258b4080172cfc00289bd168a19fc46487350016003448083b7144e0c4c4a389450dfd003659f8b45000a002c53d88c90b7a224c0d98c6b15c619fc0118b3f168a001400588c900ea00ac44989bd0e2629ec2de8735036631ac571867f0bba2d0c0b0824d168219d453881d9169a2a5414d800d18a2005c59e8c550b4216ac5c9824508e611f418e82a109ce094c041871d0b7625d41a7840308b5008e117896b03561d3c3d48a7103b207cc3b585c4801b232453d88930d521a9c1ca8a0513b1002e3578b40800b0034012800b005e2d142ed8b3f1686001435886bb0ecd00165a185db167e26d4002805b16850016453825b00460d640cc85b31682022469c8709169a08f4002866d19f900960058b3f005e00345a180351192009201acb4300162cfc4da800d168a00241ac81990b6600fc2ed849d114e2ecc5a08b4d04b634e43848726804b26d41bd831f0d62176c3b3402395a6245c4a9400b80162d14006803b168605e42ed8b3f005e29ec464802506b200d423f8b03169a2d043d68ad3158e247c4648a7b167e26d43578d390046105402e8b3f159e29ec3d6825b17ae214c1238a4709ae1bd43528c5b111e20240c889de80bb1c2434f806b17b609bc02e8202806b2d14005800d00762d0c0bc802f006a2d02035ca7b0dea316c02ecd57111e316201ac7ad0bb62cfc4da86af1a72175c55b8b4d1ac20eec62d8abd0e11002e006802f00762d0c3d08b41168a176c59f8b4300ba0d641fd8b4d08ca3d6c7a38ef91d9e3aec6da84e309fe002c7348de107ae359413a84f70c9a30bc291840d083218fc4f88653119226d403580df006901ae6a884a71836323c73986150ed2289459a8f7905ce018c7a78b0f198a2e3202ec0471681016e371800880772d1459f802f16861b8c004402f968200ec5a1802f001a2cfc22285b304c605e4081403b96822cfc00685d9005e2d0c0358b3906c22d345a28a7b077626d469c805d00b6002401d820307ce18740ae406b8d621ab43b3405d969a1d9c45380b5016e096c51787090b59) (ReplayFast.packedGroup 6 0x37845a5800d16823d6c5a18d65000e2cfc4558ce5199e138c01384f71aa2012c61787a119d6165c61f8db5198a019c76780050a0a05c417584c70832015400a8ef9169a119473f8c090de601e451282fb0ca6018c160816300e2310c4f78ed70086367c009400796861e840b08d65169600347ad8005083635442cb84ff1bc22d3423b80070ade16cc2d585a1049a36d419e8cc51d7600142828b3f168222ac6728ccf09c6009c27b8d51009630bc3d08ceb00ce321c03c817105d6131c20c8ecf19fe2d3473f8c0918023b5c00582fb002e3be44f78c430062367c0114007800a2d2c0068b43000e3be459f8b411156339466784e3004e13dc6a8804b02e2378461782eb0f42359467584c708323b3c5a684771d7633fc7ad850509fe39fc062807900422d0c0b0852103c2025c014847d0cc500a65a1816105320d640f082630052022404b819f069211b45d38bf4804336d46628c0918023b5c00582fb13de310c0188d9f0045005e168842d0186122a003c2d100a2001c034401585a2107c05a80b7000e2d4a006cccf09c6339459f8b411156009c27b8085001a05c46f08c2f05d62d345a584191d9e105435784ff002e215c53e87570066020c75d8f5b1cfe033467f8d9f1aca00dc5a187a11e8e00142828ccf19ca2cfc5a088ab004e37845a686bf1626329c2d8807905b60174512800b1df230040288c09002a00841ad40118eae2cfc42b86af169a03e408086310e2e061c18889a9136e01fc0088a3114660fdc179876b08b20a2a00bcccf09c6339459f8b411156009c27b8085001a05c46f08c2f05d600145a5850508323b3c6a88e7f019a3d6c5a187a11aca33ac65380551b3e2cfc5a088ab19ca333c6f087a119d63d1c5a6839318121bcc03c82db00ba28940058ef90086005c009408596862d040b0805a80db037c14b405b95a62d3459f86af000a29ec1dd8697119226d402d807d0c0207c40a4825b013a237c0a64019969a2cfc3d68ad30962263200bc161167e1abc69c81e1136a098c5a68005080e0d842ee88b7084e096c00b801900fa29ec34f8beb072a004446f806c81072d3459f89af0dd2129203ecb3f136a2d3469c833680f716cc59f822706ea2fdc04a819f01460efa034c07b06b2177420f866b10bd01767a3846503362cd4031807102c60b02018c41913de01d4034803100b901ee2288371051901be59f86af15c62d344d7867f119231ac5fd806f148d01961ad807c802b2d0c0fb8253085a2d0c13181610bba0dac2d9838503ea02d400a8b73041e04dc186405d8cae01ec02e403395be00ca02ec06500ba0b0203ec067190e1da451282fb1812300476b89ef1886195c031807d05950206621865700c60b0403ec16300e2277203dcf7b06b901ce7bc816680e33de41ae40699ea23d8a033ce750acd01967c08c1080c73e040b4405d9f02182202bc40d02f90156663863e809702640e740499836073a021cc291d8900fe5e68b4a807b0df45a1403b9602017200bcb7f002d00d62e18b42806726e453c8586805f26d409e402b80562cfa011cb3f1156333c011402b8c561c3a013c0571685009673f80c4804739fc5a340219b6a016200ecb3f10ae18dc4da8020802736d427f8b46800b00145a5400f8d0e0192002c005001e004c6388b40801f2d1400280091685001e1ac81e909a227d41558692800b001c00281e100262d143d7835e800f003c59f8013000e29245a040078046003c4648ef91bc22d0c2718d6504ea13dc3268c2f000a0ee47348e730ace05c41eb85230aee2e646da801d1f021e845a68f5b00262d1423b8ecf1b3e13fc6f08b3f0cfe26f400287af13ba2b8c2dc86b90e6a354423184a7182e0d6c641810900aa019c76b80071d89003e0098023001e00145a18b3f137a224c1f683dd0e92079c42f8aeb09a1008e0098b45000a1ebc1af400f967e00145a28013003a003c7348b4309c6359413a850f077239cc27f8de11b3e36d43d085b91aa2129c60b835b190613dc3268c2f0ace05c41eb85230aee2e647a38f8100463b3c1e0805505b6009c6548032801f003c5a6401d968614d40b08013000a1ebc00e81e903ce14c40158b3f168a004c53d8911004900ae28685f4804b2d140098005169a2cfc4498ae3195629ec5ce867f137a1ebc4648735006a2eac0ac8a2d1682214c20a852880472324011401d969e242c3304013802600145cc8b4500d62d32009c013167e2d145a18009119226d45a089bb005a03b44dd86bb005a039c21a401380262d0459f8047168200740098073000a07845058b45167e1abc69c89bb136a1a445a181e70f5e29ec0128b4d04de1014017874d00562c045a28b3f0d5e34e43488048805729841218d56804b0f7442f401d968a004c002807303c200fc5a187a1003a37842718d9f04e6051c6178e691d76359413a83b90c2a39cc27f8db500b20d6c6418ec300e2010c1eb8523081a01a47c08f4705b62d145a08b3f0d5e34e434884ff1b6a00143d78b4d00662c04137843f00c600f200ecb410026111459f4013807e3e0475d8de11cd2138c00280731b3e010c1eb8b4503c209cc0a38c2f0a4610345a18d6504ea0ee430a8e7309fe36d402c835b1906004c00e8ef916862d145a08b3f0d5e34e446489b5000a01cc0f387af0e9200941ee84d110be2bac0a4871514f6))) (q (q (ReplayFast.packedGroup 5 0x10641ac8b41169a01142328f5b1e8e007c282851302f23b3c12680131d7633fc4f88653002a39fc0628079144a2cd403982cb02c60cfc7ba879913de3b5c6008c091aca003200acb451682001c0bc805a80272cfc3578005000e0b4c5a689af0cfe11dc24f859107220e3419e831514f61cbc31d8a5301f5001e0038b4480173b3c20c8b4b0a0a0152003c0070016003e59f89bb169a0b7c5228b411b3200ec01681f1122a276a005c00700122d0a003c007024a2d34001800b000a2cfc5a08b4b008e177400a400d9aa22cfc5a088ab19ca37846678d9f0725002e0038b3f1682011c0028b4b167e2d040038b43169a000c1ac89d10d5e101c16882270a86328c4648d3914f62c241538943001d001e5a6806b1682001c2ee8013002e00340058b4b0b2e2e642e585d306b22cfc357800516862a0c46489b512da1fec00e8053028a0c3c38e807f0a860e5c4ae830505fe0bd40e68ca312ee0cd41a4804d074e0ea43c385990456087c5b98091011e153c1384017969a037c59f86af135e00ac27a400b969a004c59f8b410236002a009cb3f168222ac67284ff1bc2333c6a880131626367c0744013967e2d044558ce5199e138c01384f71aa2012c0b88de1185e0bac26380051696141400d8f5b000e177477c84191d9e39fc65380551aca005c60486f300f2289417d808113de3b5c0218b41167e39fc5a187a1000a2d2c2828d51115633946f08ccf0042367c009401b9aa22cfc5a088ab19ca37846678b431aca1e846758b41167e001c2ee8de11156339466784e3004e13dc6a8804b185e2d3423b8ebb004a01e4767817105d6131c02b8ef9144a0bec5a5801716861e846b280050a0a106427f8e7f1812300476b89ef004236d46cf803f00ea006c0188f5a80430584131807a802f2d0c3d08d651aa22cfc5a088ab19ca333c6cf8392801b2d045a68415001a2cfc42b8033169a1abc464896d0dde0302006c00d1e8e001c2ee8ef908323b3c66784e319ca2cfc5a088ab004e13dc0b884ff1bc235440258c2f05d62d2c73f80cd002e2d0400385dd169a105403740179d7633fc4f880171626367c0744017800a141459f8b411156339466784e3004e13dc6a8804b185e2d342328f470bba3be420c8ecf018a01e4512819b00c60b040b18071032a27bc76b8c0118120d6c6cf8c3c801b2d045a1816100b5001e5a187a1199e339459f8b411156009c27184f71aca00dc02481711bc230bc17584ff001a165c00b8c3f1b6a2fcc58984c7000a2d2c00a8ef91eb6001c28284191d9e39fc6538055167e367c2dc80351d76019200bcb41169a001c59f811b00172a1448f806c800f) (ReplayFast.packedGroup 4 0x145a18009008a2d2a004c0051686106c005800702f2176c006800903c207a40f38b4b0a6a336c020845f0ad2125401c804d044a273c0d7803d00be0a7c0698061011900265a284ff168600240058b41001a3aec6f08ccf09c6367c1398ce5167e22ac0138d0f185e02cc003800508320d643ab8b4d08ca3d1c42b85db1d9e3d6c0098db50e8a2c4c2638cff1696141466d8a7d08be11840198415162e004477c801913e2194c73f80c500f2289459a80730596058c19f8f750f3227bc76b8c01181201641ad4013800e176c5a08b450b6617a459f86af10ae01f2006c5b9167d002e0038b43000a002c0228b4a801710645a684651e8e2d145a180091bc2138c6cf82731aa213ac0598d0f185e00342d984ff1b6a1d1458984c71eb62c0c003800502f2176c7678b3f168201dc357835b00ce002c5a5850519b6117c230856b0ad22c5c77c89f10ca639fc60486f300f2289459a80730596058c19f8f750f3227bc76b8c011d762b8c5e78d3900fa2f643e6804e801b001c0028513168605e42ed8b4b008a336c22f8461001a07840f484d100720134112821b1a2e23840918127028605044e7400d800e00145a28b430012176c5a58cdb08c2117c58b8ef91bc2333c2718d9f04e6354427580b31a1e30bc3d08b3f058a1afc2f584c70836)) (q (ReplayFast.packedGroup 2 0x1420a8b3f0016106c007817900121a4435789d11602118422f82d3080e0d84028885f09a2100411f84290862169c4468b150a8e0f541088a930e32284a007cb45001a001c5a18b3f168205e4357800908c2117c0078cad001200bc59f400d800a001c5a58cdb1685002e42e803280132d145a6806b000e) (ReplayFast.packedGroup 1 0x2d1400180011685000e0048007169a2d1400285db000500165a68005168a000c0044005967e2d0400486af005e2d345a0800716962d140068b430a6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800600000804000000000000000004000a000000810200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800600000804000000000000000004000a000000810200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800600000804000000000000000004000a000000810200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 59, 85, 87, 102, 174, 183, 205, 206, 219, 226, 229, 235, 250] 0x40008240800600000804000000000000000004000a000000810200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
