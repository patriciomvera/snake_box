import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc21742d855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a626c49883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61d439863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb214424809) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d21a433829) (leaf 0x128820))) (.fork (.fork (leaf 0x102139) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce39471863)) (.fork (leaf 0xf61cc3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c31823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1121ef)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6985b)) (.fork (leaf 0xfa1d42a835) (leaf 0x133836))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c457831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635469893)) (.fork (leaf 0x10a16d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x19623c45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x104159) (leaf 0xb9d6c236)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2d84f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61ac3182b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x20220430841) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb1d5c2b6)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31847) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e634c59873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x106a0b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5602c)) (.fork (leaf 0x1d22a452889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c728c9)) (.fork (leaf 0x14224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfa1742d81d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2644b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61dc39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2c45782f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x14e29451883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x17e2844f88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c456831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e460881)) (.fork (leaf 0x1111a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce31c53867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x11d88a)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842f859) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x112a23)) (.fork (leaf 0x1ca2b452825) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021e43a859) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12f82e))) (.fork (.fork (leaf 0x109147) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2c45682d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1f23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc658523e)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfa1742d855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be35c698c7)) (.fork (leaf 0xee1cc31833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19a3144684d)) (.fork (leaf 0x10a169) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844f821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d639471863)) (.fork (leaf 0x10817b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1c61cc33863) (leaf 0x12589a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c4d88f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc3384f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbcd722e2)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c631c61883)) (.fork (leaf 0x1be17c2d84f) (leaf 0x123816))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11a804)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e43b875) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235462895)) (.fork (leaf 0x1021c436851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x6a054)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16224446889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x2023045f8bd)) (.fork (leaf 0xba1542681d) (leaf 0x122814))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61ec39853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc5382f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c62cc51883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e639c718a3)) (.fork (leaf 0x2022043e861) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1de3ac738e3)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a232463889)) (.fork (leaf 0xde1a433863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc35863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x103145) (leaf 0x85)) (.fork (leaf 0x1722a453889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xc0d7a2f2)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca354628c3)) (.fork (leaf 0x10218428821) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de3ac738af)) (.fork (leaf 0x17627c4d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1922a444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb7d68236)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x109151) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f45688d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16625449883) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc21742d81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61dc39833) (leaf 0x130830))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a32c4684d)) (.fork (leaf 0x102169) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x102a03) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da394668c5)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ca35462845)) (.fork (leaf 0xe619c31843) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be36c4d85b)) (.fork (leaf 0x102175) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xba15426845)) (.fork (leaf 0x1622bc48831) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239c53867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbbd702de)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19631c61883)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644b889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12a824))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb2d5e2ba)) (leaf 0x1ee2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4b88f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x10a177) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x108a0f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5b036)) (.fork (leaf 0x1d22c454889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c72869)) (.fork (leaf 0x1a224447889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc357f2fc)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742a81d) (leaf 0xced96242))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61ec39863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5388f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c629451883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d639c71863)) (.fork (leaf 0x2022043f861) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac728e3)) (leaf 0x17a2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1181c7)) (.fork (leaf 0x107163) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x20238440861)) (.fork (leaf 0x1622b448831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x20238460881)) (.fork (leaf 0x15229c52889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xbfd782ee)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842c851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0x12b826))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15226444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x17e2dc578a7)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1d439853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b45288d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239454869)) (.fork (leaf 0x12e25449883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc758723e)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfa1742d84d) (leaf 0x121892))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc5382f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61b435863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc3d877) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1b235c6a8d3)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae31c61847)) (.fork (leaf 0xe61ac31823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4b88f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc39867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b454831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023f478881)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c63867)) (.fork (leaf 0x19a2344580d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xbdd742e6)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3946686d)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1a233448851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb4d62234)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021e43b839) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021c434831) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x79072)) (.fork (leaf 0x1622b45288d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11f80e)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe618c29833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043c861) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1d232463889)) (.fork (leaf 0xde1a433827) (leaf 0x12689c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e638c69873)) (.fork (leaf 0x1be27c4d88f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d459893) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x109145) (leaf 0x87)) (.fork (leaf 0x1622a452889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x13c848))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11e80c)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17627c4d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469893)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13623445883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb8d6a236)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da344668cb)) (.fork (leaf 0x1d21e434867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2ec5a8b3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec3a873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12620c09803)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16625c49883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x120810)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc21742d84d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12222408809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3346584d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba354668c5)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ca33462845)) (.fork (leaf 0x1c61ac33863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be36c6585b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457891) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c698c3)) (.fork (leaf 0x10c16d) (leaf 0x12c828))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c63867)) (.fork (leaf 0x19626c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x109159) (leaf 0xba56d236)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19631461883)) (.fork (leaf 0xc217c2d81f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13225c4a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec35863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d2394718a5)) (.fork (leaf 0x12622c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be27c4d81f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x108177) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3345688d)) (.fork (leaf 0x1762d459893) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x5702e)) (.fork (leaf 0x1722c454889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x16224447889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc357f23c)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ba1742d81d) (leaf 0xce595242))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16629451883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d639c718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13783e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x10d1c7)) (.fork (leaf 0x101163) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be2844f88f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e22c456891) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023c460881)) (.fork (leaf 0x1171a7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xbf57723a)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842f821) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22844c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d439855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc56891) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb6565234)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3945a8a5)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61dc3a873) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2c45688d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1d239464869)) (.fork (leaf 0x340580a012223846010) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc6d8623e)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5789f)) (.fork (leaf 0xba16c2a81d) (leaf 0x121812))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa25449815) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61dc39863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844f821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1e6394718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac668cb)) (leaf 0x1722d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4748b1)) (.fork (leaf 0x14227c4d81f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21dc33837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f47c881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c638a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbd5732e4)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xfe17c2d81f) (leaf 0x123896))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7e0dc17827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x18624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4561234)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be27c4781f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43b859) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62d459893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c434851) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x73066)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b9)) (.fork (leaf 0xfa1742a81d) (leaf 0x122894))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61ec39833) (leaf 0x131832))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043e841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ee3cc738e3)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b232463889)) (.fork (leaf 0xd219c31847) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e638c698b3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1aa34c62895)) (.fork (leaf 0xde19c2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x105145) (leaf 0x7)) (.fork (leaf 0x1d22a453889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e23c4580f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc157b2f4)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x124898))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc2a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3a473867)) (.fork (leaf 0x11e23445883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba344668cb)) (.fork (leaf 0xf21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc5a8b3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61d439833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11620c05803)) (.fork (leaf 0x17a2b44682d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a625449883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc8589310)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xba16c2a84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc31853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x15222414809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3446688d)) (.fork (leaf 0x104169) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d6394718a3)) (.fork (leaf 0x104a07) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3946a8c5)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ae324638c3)) (.fork (leaf 0xe619c31823) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4d897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc39867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c457831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2bc53827) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c718c7)) (.fork (leaf 0x15a2444688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xbc5712e0)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a631c61883)) (.fork (leaf 0xbe16c2781f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7a0d416825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb355f2bc)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10c177) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762d459833) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c436869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x6704e)) (.fork (leaf 0x1d22e454889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14224446889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x118a2f)) (.fork (leaf 0xc21742681d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf61cc29833) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x15e29c4782f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1ac3182b) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043f841) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3cc728e3)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19231c62889)) (.fork (leaf 0x10a163) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1be2844f81f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c456831) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba35469895)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x102145) (leaf 0x5)) (.fork (leaf 0x1622a453889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc05792f0)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842c821) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1d439855) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac2682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19226444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3985b) (leaf 0x114621440))) (.fork (.fork (leaf 0x104151) (leaf 0x1de39c578a7)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2b45282d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3b47586b)) (.fork (leaf 0x13625449883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc758730c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee35c63897)) (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da3344684d)) (.fork (leaf 0xda1ac3182b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10e1a1) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x101153) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c63847)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17e2844f897) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1822c456891) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c69853)) (.fork (leaf 0xde1ac3384f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023e478881)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11d80a)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c634c61883)) (.fork (leaf 0x10aa13) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc568a9) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13224444809) (leaf 0x139842))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb5563234)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021e43a869) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762dc59893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c428831) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x104147) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b45282d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a228448889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1742681d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x20220438861) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1b232462889)) (.fork (leaf 0xee1a433847) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e638c59873)) (.fork (leaf 0x13e26c4781f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3546685d)) (.fork (leaf 0x104177) (leaf 0x110619430))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea35469855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10c145) (leaf 0x4e01c)) (.fork (leaf 0x1722a452889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12223c46889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x11e88c)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619c31843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21d42a835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c457891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x10616d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee3a473867)) (.fork (leaf 0x19623445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb956b236)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21a433849) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec5b8b3)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b235c69897)) (.fork (leaf 0xea1cc31853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a625c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x120890)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaae4ef89dd15f10a8e2978b3d0a490a7e33a8b650ced0a76081819e85372b9c267835285332b9c26a8352852f1d8434d410b9552042a0dccf3f03723d0214ac77b0ef2066a085c6c50f5d02a6085819e8033006405442938d7e066a146c107026e067a084c109033d0a1e37f8ae0850305bc0cf424d849a2ba213fcae704da2d1c1a8426d86aa2b9a135c77115d909a62138ae684cf14a457641659222059448b42658d86066a131cae30d821c82130c84b1221097e48c8b89122d09765578ae484af248412b425b881e0fd412cc3870712065a126c24d11ee095e492819e84ab2b8c4fb872484a72b8c3958b770e4909462a987b4821f0434087819c849f22c445a819a849b2ba4479816911ed092e1ad8361033909267b08f7083b307646dd424783b236e2122c1d91b6d090e0ec8db4848307646d941bf837e333a11fc1bf199908f60df8cca847706fc6644239837e331a0e2c1c5198108de0e28cbe846b071465e4233838a32ea118c1c5197107260e48ca2845f0724650422d8392327a10fc1c9193908760e48c9a843307d4621421783ea3102109c1f5187d083e0fa8c3c841b073c61041df83be3042105c1df181d07860f08c0283ef078460041cb97e607dc0e58be4840f07dc5f0420395ba2142100cadd0d9d07ee56b82d0828b2b5c0a2405b95b6016a0fcc6bb0e51078e39786a90e09076e341868515f107666d780011b6107060e08ae2839b266c4ce819a8393325c0d28c98838b32d465b816382c61b1c572416395c6058a0e1cca51652329a0dfccc30362331207ac0f518d9002e0058c7d18da070c00581e703ea31f40df8c33188631540058c7f18ba319a0e1cc47164631220dfcc6d18522c6c615400b83f207140fa8c4503ce30dc0f18c2703be305c0ed81c3039207340ec81bf00163dbc7b68ba68017002c5da41bf837e2f0a0ecc1d9179907360e68bda839307245f541c383862fea0edc1db181107160fa81e7039e077c0f08c5918b631246218c33186a30ac6118c11180607ec0e581c517c62f945ef8bd3016e2f420fdcbf30cb22fba0fccc5d18d507de0fb8bcf03422f420fbc1c517a507d661c81a71875079e0e781e31849073e0f381f5039e072c0e28bf517ee2fbc5f18be517be2f4c05a8bd083eb078460241e783be304a0f1c1e303c2076c60341e383be30520f0cbfd00062ffa0efcc0b034630320edc1c3039e2fe20e1c1c903862fa20e4c1cd03922f620e6c1d9039a2f2a0ecc1d903b63db47b58ba483b7002c5d941d9837e2f020e7c1c303962f9a0e1c1c903862f5a0e4c1cd03922f220e6c1cd039e3dac7b48ba2839f002c5d841cd837e2efa0e5c1c3038a2f520e1c1c903862f1a0e4c1c903963da47b38ba08397002c5d741c9837e2ef20e2c1c3178a07140e48f651ec62e720e4c00b175507160df8bb88387070c0e28f671eca2e7a0e2c00b1759070e5dd81bf95b62eda005cad7175100260048b61001506f60048b5f001506e60048b5d001506d60048b5b001506ce0048b550015001e0048b43001500160028b09000d06c60028b07000d069e0028b05000d000e0028b03000d00060008b01000506960008aff0005068e0008afd000506860008afb0005067e56e8ad915e9067656d8ad715e5066e56c8add15e1065e56b8adb15dd06560058ad30011064e0058acf001106360058acd0011062e0058acb001105ee0058ac9001105e655c800a82ef2adc00541759496002a0b9ca45001505c6521800a82df219c003416d90c6001a0b5c861000d05a642f800682cf2174003416590b6001a0b0c859000d057e42b800682bb20a40014159904e000a0abc82500050556410800282a7206c005414f8dce001a0a5c6e5000d05263718006828f1b8400341378dbe001a09ac6dd000d04ce36d800682631b64003412f8dae001a096c6d5000d04ae34c800282531a5c00141278d26000a08fc6910005042e31a8006821318cc00341078c62001a082c62f000d040e3168006820318a400340ff8c4e001a07ec625000d03e6311800681ef17e400140f38bee000a070c5ef000d037e2f6800681bb17ac00340db8bd2001a062c5e7000d03062f28006817f178c00340bd8bc2001a05dc5df000d02e62e08002816f16f400140b58b76000a059c0070b720012058c0070b6e0012057c0070b6a0012056c0070b660012055c0070b620012053c0070b5e0012052c0030b5a0002051c0030b56000204fc0030b52000204ec0030b4e000204dc0030b4a000204cc0030b46000204ac0090b32002a049c0090b2e002a048c4eb0011023627480088117139c004408786060012041c2ff0009020617d800480ff0bd4002407d85e6001203dc2bf000101e615e800080ef0ae40004075855a0022039c179000901c60b9800480df05c4002406d82da0012035c16b000901a609b800080cf04d4000406582620002031c0c10009018605e8004809302ec002404781720012022c0b70009010e0598004808302bc002403b8102000201bc06d000900b603480048057019c002402980c60012013c02b000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x115c120838f1b0a0e946cb438f871e369222bcd6f08ab356c229cd4508a334bc227cd1f088734241c8ccf5047308746704231990e081a10ec381072208e41188ca9190a08721c8ccd119a50e06637837d9896317a0fbcbdf03ed09265ee81f68433092410c837d1ead086610c8f5e849309241c0837d1ea90e0610c8f5c85030a0478b83811e190a061408f2086f70dec78a83811e150dee1408f1e86db0db41c18eac86db0acc75c4247848e0e0c755424785663ada122c24507063a9a122c2b31d65090e121824506f2376a122c38d1bd1090e1c28df6847b08f412183791bb1090e1c68de6847b0e146fa423b847608f41bc8dd6847b0e346f2423b870a37ca11ac23504760de46ea423b871a378a11ac3851be107660ec8235074a367a11ac38f1b5908ce1238233074a3672119c38f1b55087e122821f074a366a10fc38f1b51083e121820f074a3662107c38f1b4d082e105823d019632b411a420b99a2335a103c207047608cc10f8caa840f334466a41f7841e0db41bd820b03ee081c1c8443b807e2b7a21cc1a30c0e181221bc1a30c1618121accae30e5e0d62042c1a30112021221ac80b07390aee0d282ba83c7078c57044338e7a07a46418c810d020e9c08d8ade88632bb42968b530a51030e0d380c2885b1c94571442b8e562b8a214c52d15d9108e2928aec883b14bc576441b8f6e2b9220cc7b315c9105e3da8ae4882b1ec4572440b8e522b8a204c70715c1101e0008830836b06d452641bd837a162a201c0ed15bd10060d3863687e323e457443ef91ea2ba2100c163040102863108adb01410b0600082c087db23dc57443eb800617ca09cc1a5027106ce0d9843a81cf039c56f40f181e22b7a074c0e915bd03ae0758ade81df03bc56f402f834200ba0e3c1c715c506de0db8ae0835b06b457043e7834a1a6a15ac00705690d3e1a78ae687c31c0c57043df8e0a2b821edc6ff15c10f5e0de8ac086af0d5c573434d869a2b9a1eaca6b15d900260048ac687a7298c57643cb94d22bb21e4ca6515d90ee62938aec845b068c302421388e611e457b41e194560c3c4d4403f807e174457040cb845a032c6458c8d1906320462e8adf022a31b46388c6103c2311c0688c488197084c63683b915be317463081e1188e032c62441af835e2b8218cc3190642065a069c0d501a6065a1e3c41312a60fda1e1cd050e6e341a0fccae30e5e07e21e0cae304a604bc399819e877f28e41deca0b1716280a1c8c39117e1084e1098c7486ff0dfc79a43bb86fe3cca1dcc21318ed0dee1bd8c1c86db0db461643b795d221044af88f2876b3c3c78884dc87672b9c17584db05fd0ec65748413108223ea1b1ce2106c6388a1d7cd570f8a35621d6ce73124e39d21d5cd570f9635621d4cae31016175c39543a78e8a07b40cf800503390e966ca88111b250e8e3d78ae487430fcc58f83fc873f202c3f1439d8c821f8a1cdc4d715cd0e660ad8ae5100a2b8a1cbc923123e2be21cacadf01e22c34076439389aa0604256435390e60a8e2e58892842f109c214820d8c3e19ba0fac2a315d9079e57186c505c1073e0a182ec839303140708890838b17740e1c35315cd06fe0d085c48287050c3588ae081eb22f445c819a81af38841b98e228017070c1c981bf038a077c65981c9042e083400581cf03ce07d46498c81192a311c62e80f5188e320460c80d715bd03d66108c3501ea31246418647185503d66218c311882315c63380f518f108361068c5118ba319210bcc5d042e319c63d800b19290e4e6688cda838733bc676839319ba070c66f439383be32bc11b823f045f334466c41df845e0e4c1098c7b03be085c63443939922084c63a8c6d191e320c5928c808427077c62e8c6483c3072c62641df8396083462941cb84260e4c1ca81df03c20e440e5439586f6307a1c9c36d185d0e46573839117de17745f6439195c62fbc02c8bec871f36840038da2871b37740028dde870b2b9c6f5831f1bd90e0e751896d1d490e067838a2d1e090dfe798830f1e5d0df67a881bd1ea508667ac80091eb5085e1068c5704320db40f38c32841b085c1be837b04190df61b68c3086f7306456f809718350de65738dd11b9e0baa13ecd5704fa35621b6cc290c4230aa1acc6bb0e4d0d564ae895b15f1098e131819a86a33ba423b8eea869726b45c389ae869323c457441ef83de2bda097cae305c204bc392434795c6204c35f82e0868b14ac5764343901619ba19fc985130e066a199c70115c10c8e029834c862b00144f98482861f2a0429e8aec860b12bc2598af6860711342258196860312c425a8af685ff2b9c4b6835685fb228c456819e85f72ba447b8b8711f103f633980fd0cdd01ae035807308d50be64798ae88203246c080891085ef1fac33087e485eb0a443f242f39dd2279477542f1927224ec0cf42ef943221b450242ed844a2c4c11442e18e422b8a16bc46f165a11a216ac7510eae2be2018c03115bd0b4e3e687c715f10b463948b650e4d0b364c9899103350b2e1a88ae68593342c69042c790960b1648d8b6912290afe47d8ae881ef03dc093819a857b246c5b5891885771a9434d42819e3206d478d410182020a0215cc19f107623ea15bce451cb50ace75781b31d610ab679d82ac85631ee457242af95ce13541a841b983723d12156c1b91e85)) (q (ReplayFast.packedGroup 6 0xfb20e0c4d102b607022f5cae108122dc419945e995be103c01a80e88627355c13d8d58861b0c3418981968bcf2bb43b88aa107a5179630b89148bc71dc440387e28203067c42381008bc33bc477982f31db23b722efcee90b623baa2eac1f70b8208e41648391078633ca2e8c35d06be2bda075cadf01d62c4c07745c78ba6171c0df45cd9c1a2b9c7178e310b930d8c70a8df91c0116fe0dc83bb055a16fa2dec41516f60e8a22ec8391351002e2e0845d0b9233c42e285bd00151726105800a8b8b075c66e45c39d76112475e45c1994a050c65343b5876a2b9a0fbc1f715bd16fe7a782188b7b077c06545158a2a2ba22ddc4cf095916e617e827e8b6f0f0c66f404b899e1192018c04b006200ba2dac16902be24622d9ce0d1c2916c64fa89f3033d16be6418115190116b60b68161122514f629e8ae28a4b149457245ab80a616a220ecaa1155e10722d4c033005d169e456827e8b4b02fc06f8670816f02dc05a866e8b4719d405e866e82df059c0b745a189a212b2143cae114561abc143459f85ce0b022cec16d02c224522cdc67f0cfa2be22cccae30e5e1ae4215459786d206720f1cae10e5e1aa40f18b6308111656397819e83cb34140f28d068b27355c3e78d588b230f0c67982408493394c7338e7a839731740e541f7849200fc0fb458f9c0238522c6cd050e9a341a2c5cee913ea3baa016c403005a03a20ebcd0503ae341a2c3c257058a097c42485868b13095c16245878c2a067a2c2c9250c2a245a2c1cecb1db9155e2ab8ae28af708bc11f455595c6079c36285548af334143a28d068ae725ac4b28af88ae334b469a456f95c62b9435c840b02920ac22b6cae315ca1ae420d8149081515ae6ab87d31ab10bc673982f11ce915a608e819c8263105c09883a285f30afc08282f88acf260c2b2c8411432051a2b1c31d062e065a2b0cd050e7a341a2afcdbd108636fa2aec001032d156e74b84c11d31156642089b28aaf1b1451c81e70aab02fc205454f8f7a153a092cae50f7e04922a9cc831902046c090819c8aa30f9c0cd454f8f862be22a5ce6b1cfd152673f8e8e8a8b015426f42e985d20b022a1c0c5017619c22a0c257122d14fe1ed80db07bd14f651c81e68a77109c1d0453788b20e0c0dc83bb045e0ab411f45338182038433845318f82067a297c16308c90fe61fc8b4907e914b669a8d4a8a57173c50f8529912a2e0c44b416f82de2462084c61f122e059408486748a4f172c0cd45258f82185c20b41479352051c4d845238b9206fa290cae50d721efc20d451f829e04cc20d451b8cf22da4339451994320ae642080dd9126037444d424d95d2093412b860d0571145612b819f10760fc2288c61b0459143e57286c50c3e2aa41d144e989d22b92285cae9151e0eda284c7f50fd9141e06680cf032d140e06680cf09a514060df819a824b1af420d4123824a048c57b44fd8306065a155caf90556288c4d644fb8dda1bcc4d444f98b9606fa224c99f15da112227bc13f09e3056c09c44ef827e13b60be813881ff03fc083867482d726bc0b589a889d725f44bf819a89d3184c3e084e785622de420b44e593c2278c0cf44e38c2210e2270ca1b141d131e18880cf098d137e01980cf02fe00ba26bc80715c9134e2238445032d13360d68b31035d132e5768a7d13060f22263c035031200ba262c639045913064af8ae88973262c4c6819a89571fd43f544a984f60882253cec91db5091675f8e9b0489121e73b8e88890b393c73144579c4e38f2107c20f1c2111566fe8e10871f37f470b4385871e0e12229cd5d1ae110be2178d4688a334c46a343a59a6235321c8c3911a41087610e8cfc871b338c67e4379843a33da120cce319ed08d611a83a51c5108d6107838d1c25083e1bc820f046a09046e2437986f237fa107c451041e115c6c44451889e11546b9444f8886114c6af4443885e11446a4442f885e113c699442f8722110c691439184720e446864239843a08e467c421d8462087467243a78e7a07a41d34381901618f43f1429792fe069436086a7052d0dfe40b86d285532af4347414d8552053216ec42f05b9017e272805e85b7158416d437d8b0e121a1bbc58706ed081e2c2848483e716140f941cb839631c41038381191108c60e5823106fa31ca140c28106fd116622c837e894b3b9c77b44a39dca3bda250cee71de9127e7728ef4893b3b1476a449b9d8a3b4a24cce9306d9125e7388e84892b39bc74244939ce23a0a248ce6f1d05123e7228e5c891b3874719448b9c3e38d2239c2431c1107666be81d888e335fc0ec44699aa635a2230cd551ad5117e6948d3c8017002c68c445d8016345a0e5c45d0396313a22ecc4b18c508667a48218847f3d1c10c42379e923d32117cf471e99032e0658d008417032c67f400b8196002c68141df8416339a065c45d045e08fc11b80cb03be32c222ec20b19d5116e1058ce884333d2c10c41b99e7a06e21bfcf2b06fd0eee79383ba85033c0c14044599e020a021bdceff06f50e0e77e837a86db3a841b642479d3e091a159ce9d05660e0c75442b385663ad21d2ce0f071b0de46fd42439b9a090a11ecdcb047908ee6e3823a870b370c11a437984820e141c68dc106f2374a1c6c38d1bc10e161c28dee83b336440ec42339b1e08ca10fcd8b043d0e3e6c3820e8483) (q (ReplayFast.packedGroup 6 0xc3c42089b08def210437b47259e6e19a479c462795d238dc45b8e388bf73544313427b8bf62b9a0e4c1c901c22e2c44c427784f609dc0ce47239a363474390c77315c91c7e71088a31c451c764b683a088e33b7473d84708e37103c38547158c263b8227ec18509f91c4e22a871188a60e12387cc8319021a2c3448af88e1b109c06483f68e17109c06483fa8e0f0e2c1f9470595ce135418d834c846308c4381cc4701a23122380c6911c311bfe436887303351bf650c89b08df3092c13885d08def2ba44a982be8de7025c1f746ef84ae240c48385a28207040c17d46ed830e062412c46e9884210141fb46e7830a060c12c46e58d560d2a287cae51026143a2afc21f1ac235d2238c2b31d95087e2af821e870b157c1c242338abe08ca11ac55f08e107662af81d8841f157c10740d58abe08d2028c0d500a200ba371c6c302c61afc3058ae28b9b386c2e646e1930e19822b8cd650c4e0ebc2b84105820a23a4472816c8dbf11fc240819c8adf28b41a5456d95ca15bc5b5856c8dbb2b94402864703361afc15846db9a0a1d5468346d99d8e3b2a2fcc4810bf118fe29f863f07bd06f629c81bc8daf249407c89168dab204c36287ba8da7388471180d70b2d12ae53e84aa873710ac205804307360d32204c40916c60f7a368c7f30ff62be2367c005033d17e623f85f88d9b012c267806d80da11ba34cc2570d32185c12f46958bb21a52365cae704960a62364c1630c151b1e5738357161e070a360ce2105fa388a35ecae709b6015c1a646bb95be0434328455f9b060a446c040cb8abe032c35b8cfa8197032c68946b79a0a341c6798b3919e11ace3578841134e2e4c4d446818d021a1c0cf41b795c200fc14481b685c7187c10942c185c60b0229bcae10fea14da2d5c1850b551ac631c863d033507565738057084e0d320e8c1d503a22bda024c911171a244a020c0450092010406146a999be0e345708d0f1a22075c67882408d472b8439786ab07bd1a7e4b4869d92da0fda34dc2eb06991a6612b819f1092246a2edc5db06991a5e2ed82ca8d2b2b8c40981e68c9f3b7432745f19aae09dc6ac449d900e1f8a230c4611a9e35020bbc9a902ee26b20e6c6390c7a073224dce211156388a24cc49909390db61b6849c84770db424d421f843e08ea105c20b1a25157e0658d14893b17c424e42438be23b4211ec23d0abe090c7054693847a381a348c23d1c09091e74882468cd32abc57244dd89ba2b9a148c29115bd196619f8668890f028c24345fd814619620a8c8b30bf904ee09d81508b57031c2d541c1830e0702311c7630c12131227bc17d09ed0d467748eeb06a2188a301c4410c0517b62f68ae883f7210c0fd42cf90862b5c167438d88b60e322dec5bd15c91a3e43b88750335130e0a684c28d0b210450c88928d072a0c1e5467f95420f2a33eca7d15d919ce74782468cd3066c35f875b0cc1199e4598aa1122d19964598aec8cc31a9c1f34659813a22c4425848687af2a341eb45fd95061d7c2fe43ff884e0ffa068c0d115bd195e19f8a048cab126424d45dd84720e4416481d719e101661d68ae8808701642ee8ae28083010402182268ca32b7c04783948c9f3bb41bd83ba8be739ec159c5f31d160aca326c6470fc5018e4f58eea809301240318226808b011403082268b2b1ccc2ca46478ede1db40cd463f8296067a31dc0230042154c56f46378fce2dfc3f245499cd615241234487867e20e4203437186e22b9a122c487048918d640287ea8c67105c5ba841881df03bc56f46318d5e286c4d4431f863e2b9a023c223008e08a2317cae51a820ebc6a58d6084632b7c62e82308c5b2b7c01e828901cd18ae35589a88c532b8c39786b908150eae5198a3d072d084e57285a302620422085c10b15c9044e6ab8d5907561f5457c41118222044c109810e8c4f359c6a08d4a8c4b164c2b5819e8c4711f457b40a98262105c05489148c433a3c77082470c2717c4767461195c2060c0d7460f8fee289c1eb460b89a21192302c4d108d9180e0c384f08c03050c4d345ff8ee217f65508a6e8747201c1d145fb80ae0aba04bc09715bd06be57084b7035d17e62d88003033917de4d58b71136106be01e81ae8beb212c20345c39096170a2f0c13f0512088a2e1c84d08c90dbe1b78af68b830a4411145af80720672255c97b153a29ba0f6c805095505460a88183027105b644d80dd02da067a0f4cd051a0e07a40f6819c80df088c03782268ab704f40a881388a6f2b843578a1b07b5016602c8ae685d70bac5734231839608c42d78c6c876b0ed477184a50bc214da0efc5c119e62b8c5708cdf03ae077c67d8d0e8933156c24c42458b86156c12242b38ab60aca22dc5c108b50e162af83848477157c11d423d8abe08f2239c55f08e5082e2e0820a843b17040ef41f783ee170410e40cb8b82032a107c1f70b82157c107442f8b8207dc21744438b8207dc221423583ee17042af82351c790de60fb85c106f1113e0fb85c1089e35c21c8c5c103ee0e4211cc5c103ee08e2118c5c103ee08c20e5c5c103ee072a22fc00b08bd11661da845885030ed4140437b876a0dea1c1c3b5070512762e1849c8937170c24d42478ab6091a1b6c55b1d2a0db22f9c5c31d8117c62e18ec28bdf0e04405819b0c721f8a077c0ef1616100a2f6c3ef1706) (ReplayFast.packedGroup 6 0x2aa41a0488393c6220609b834a90f708c443d44e789ce2b9243fce2f091d21f638883af107510be41d842f075e1c4243dc38d0fb51a5634a8ae290f3210444941af95c20a240d748778ad60c4c1d347bd8f7a03c243ac09701e121ae306834890d31b4c0d386c0831f063c07847b3846209023a1cd2d1a822b94393852d0f65189630f89168b3f095c3a18396862f0c5c2cf44338c4a000c381421998da10ca0dcc1b904311d8e32088208a432b9440287590a41181e5478606867312dc01e83388c0f18343b142f985f205b415f45ed924a181c2f642479cf6091a433ca2113ba26c21ffc0c907fd206e571880b103521963498e18902f205c360452195ca1ae43df852083cf2b8c40285d903cd218e5b582b090c325f42fa48519c2a1c4470147998f32214211fc30f14fa0ee2117c22f047d217e3ac88050fd914861588b6b0a4121760a589a68e7710dc074468199061a0464047398e721cec57c485b8bb20cfa42ccb570771215e0e582408faf38bc3aa47b38c5e1ecc6b082c9000a1f5a1dac3b51ca5214657284dd0fb20ef44c386ff130a1dbc24e484f807a103c07447739906048c64046b58a8e1dca350c9870eda1a8435a83e6909b3b1c25345b38b661f52422caa7001107ae68281eb1a0d20fe1c7875d107b383422a4347893a197c1a3483b9a5a35041c2475b96ce0fc23a8c92512311be62a38535086109be37c826f0ba11cae6ab8d5904fa1caa1d3c3a71a0911c62388eec8bf33ba42fc8eea8af734142bd8d068e97175c216459f870e167a11ec0d10e421d2a11ac235047907660ec823c88e708d4239423783b211ca0dcc1b9046d08be0dc822e891f1d4424747578ea239623aac7511cad082e10587568197032c3ab42339af608ca393cd110ea903b614880ec8cc328b43934487813a121a25dc97f0cc1103625d840c8c9f1d6c32741c9818a072209dc441027507060e08ae28d871db44bf86c3057505160a1814484070bac10142cd859a207a41bc8050a7920ce37f8a0682172b943b7861d100a042a1a0c6c307450cee19d8341074120c635388228f27320c64087930aa520be0a18822905b0c3c1db482b900e1fa21d1cae50c3e0e8a414ce7f1cbe39aa227c8070b4505f60bf817d032d0e1622783848e370c24207871b104f2d4c3864825900a1d643f144ab9cbe399a14ac2950955208e50c8841135120864b4860885d30ba4024481f8dfe17d40cd481d85920e9240dc5d905c1200e2eb867083bf077c3aa46a98d521d523aece2d0eb90ed670088028673103c19c42499cfe38543398e2b06da09241da4433859210cc68347cb990632043e5855290331d6424ec6b10939188e30c8622902f06c4369443399be10cc570445388a60e123c9c0050d0109263ae824905650fb63c8879307d90e76403839c8487090c77044538f6e114a330c75b0cc120561848ae6901b337c5708ae319e6075c3e248039c2a1f52400c8070ffb03443f147f981a21f8a219c2c90bba10cc68247e19af208ca3eecee90dbe3baa206c577081a0a2a3edcd0f0ea91f665038b9514051f5e2bc8624874f0e9c68347d59c561d723e6c08f04951f2e0d886808f8b090416447c383fa07fc0cb47bd807e00f44494225844a2c9c11347b9859234da3dbc2c908a11ed67108e230936229c57c47b38c5e3584164831303d11c4e38984568f63380c70a47af9cce1eb6715875d1ca51eae38180050c491d066828d0703d2069c2bd462f9a6e18ba10fc21f1a6e35d4317cd410c5e352c3a047a99cce17ca3d3cd75043d1e8601080250be207a46b0879d859234dc6a5405b8086016a145c28b03791e6e774812b1dd51e662678ae68cc31b0c3304569822e15a23b5c84114321daa3cbc61504bd107e147841f03791e563b484848c13254c437894c8a1709641f94105881e2864547850b0762182437f81048f131ac43be42b5850a0ad23c2c19b0f07186c311477f8d621bfc2fa477d90160e7c5be87e68eef210450c8a8f1351083e10780d508ae1dd61b18df88ee714d4214476b8d5a26ca3b4c45508ad17d641a85f48ecf172c1ed40fd81fa067a3b1c9250bd91d7e41f89b2878325b44b483a083f307e4571819f0bae0f0239ec84905891c9642083488bcb24942f2472392f213822dbccf10b6e2b8a327c6bf0dc116de1bc85b6895722cc25545b7859216dc2ee400992d600222bdc73d0e8a067a156cef11ca60a0473381b91cf615ec15982ad1d96193a381cd5704ee356206fc13f027102f605e80df08591b660d3819e8c4f187c554804887770eec15643b58e4a090c36c83b48bbb1c8c38185dc8bab1c8c38185d488af189c22b448f8c4e123a15bc627056d07de38181f6841f1c0c391820e885f1c0c391842e88871c0c391844286f31c0c1bc444f8e061c8c22743918e061c8c1c842398e0608e20e5c70303950b2639182c888bf1c8c22f400b8e46002c6948d3e83731c940dc42ad8e4a0ab23aec6271c811d5e3918d268eab1c8c69247518c4e390a3a7c3f516420ff2298c7bf0a611d3606983f281ab1c8c31387031c1a03522dfc725050216fa3a5c4d70fc504ae36f81a70b61049e093812b13511d260038af68e8f050c4d58b950c011d066b18d2d08a11cfe50d8a048e631c8c3818379059217141c8472b84e62bda291c5d30a451ca60a186028e4f)))) (q (q (ReplayFast.packedGroup 6 0x12b430582d702b6022c12c85450979115e21e84290c0a14e404584bc886f245449182030b9e14fc1f087530da1080e48a89210152095c3b7820286eb0bf41ba43b7870e09642838055005e137c21d82a886e310a43058605061e0bac30082bd124a16c216fc5430b4a0f82156c985051f191c24e42218b96191a109c30f03c218ac35282570dde14cc295886d0d6103fe21e861f0092245c07f861f100e1db43b7832d04ae1aac10140ff828a03fa101c8bd069622940a6c353067d051630f89170092201c1288213026218e431e8257067e173c299832d11220294471816680fb22fc06b8387059e0b6c25f82df029a37e426a8079087a160418d86ed095a39241c58a1b1db22b9430f88071d8e0eb472f8e87112a3c944218721167a07f42868d6d04b2141c6a080550062137c0178cdd0876087429b80cb1a5a002c69c84611a9e08dc07f8aa7152e0514175807d057a1c0c492891f05523594213833d0fc231b41108ee91dd6177c4f585a5040508867108e0d0d22072c2468e190b220adc7178d3509221d546a586551cd6358424f8e7f0f4e19cc7008613051a3b8415641458d9a182c16b814502c6020c04582b104ee067425e808f051e0882154c3f7078e104444884bd06e20b2a146c33d1c4216ca101c6d1066503fe02483a305d61b2206bc43d117e0c6c2c08ae50c3e201c44a84d503ea0e8412e896d00920bac06b840f07f2034433783290385035e45f831b0b02225421e81f504ba2b9430f83a112da01242138a1b100e210c1548df9117e160418d83a1084e31b40e5845b0196002c44a8079087a07d412e8ae50c3e25b402482eb1a8210842a684d514363b644038ec7075a397c7438f2510860edc39083a3026209446b6816308d6020c10086a502521afc4d689a919e611dc2408a8f11aa33ec2a98d2d1c9234e42308d4f046e03fc06883f918ba104439883790e5611443938d650e2218bc3f087a70d2238042e68e1b107e1d542458e531cd60adc73384971cfe39ec32a86730566184c7658ee11dba12947798281045e0eec1bd8eef094e091424280d70b9e0a3206bc12b01ae080a1dbc8bf06361604458889500f210f40fa825d15ca187c1d0896d0092108421385470a9a286c42183b9047e14e404683b70c7a1ac4323812907450ede30f804905d6135450d88071086168c10686750cde03940e142a9922e0aa4390876d047e0cb412b837f8d5622f44d3432d8b9e14cc2d1852902ae1ac2154c917042604c4068825707f2173c299841311210a362998890840720f422b40ff8b4603fc2d842019162187c403824f0d62172c106866f01fe02e40e182fd0a51059e4d485f70d4a059c35885a30dc9039645a88b10c3e01244c38a0113fa0cfc00485cb0bb20d4c294895b12ba16b41b888ab0406048c57b885310aa001c154837f15f21a3405787d104021052046c8b10c3e201c0f085f70c561a940b3824f0d62168c1068675040617641468855082a0dfc100407995ca22fc18d8581112a210c26a8079098e230450d808d07161bb412c84ad03fa25e419386b305fe118c30184290286230a046ca1b0e36103c55486c30c3e201c42183a107f225b406880490b4608341db8849049e02e40468721117102364bc823f0bee26dc270407995ca22fc18d858115521b0c30f8807108628ac03c88c5117e2b9403c8a2b0636160426a838707161bb416784ad05b625e425f86b312da02340fe850704b20fdc02a84df08220cb4157408d908622fc18d858115ca01e41c382cf09aa28ac1c589790d6625b44b2896b05b612fc16f814d0d86201c463831b0b021354515838b12f21acc4b589650dda12b43618a8501ca023421b81430c0510de0688979100e0aac3f987e6811b2a3c1878a2b12f21acc4b68aa90d86187c1fb83c708220d4c16686390ede10dc28888ad11d612f4162808d07650396187838b070e141c0728258918f26a42fb862b10ce277c36880f701a21f9a462c3a112da109c024884b0d6208341db824f0b9602e444988d51086270c4bc85f691870c3c4d448b98262105c372c0ff033d0ede30f85a31552161408484e50d56269c11f872104250cb604684bc81ef28ac42183f7078e0edc196835310da03dc35887ee8d672aa4361861f100e012413082eb0d620754372407994560c6c2c08aa90d86187c4038843089201e42268507059e0b7c0a686b307421d341fc896d0826012442586b1041a1b9412785cb0172224a372c61f0b462aa42c286e48d6711342248a2b0636160455486c30c3e201c28e84ff07161bb412c80e50d6618ac071870d07ee25b413086990d62168a072c1a11552187c54780e307ee25b412f826111d6066c35886470a21038e02a84df005e038c07288b88083023c02048c18b0201e4445c44d111522fe45787628dcb1394372810885570aac51482ab151226a245ec133029e105245dc69709f122e60378145044522b614481ab044519be02180570cdd22a617581c2914b238c12b86ab134d135e39084d70fc5020603e808105fd12ce25b8392883f12cc20f4591871a1f6c2c88726841b201c106474d884e1d3244ec187032d131e02a84c69133180c12c432d90860cb417c489591662b9453e888f930617fa445c50704b51c8e37f87228fcb1f945b687ea910f1f3c3678276910b047c4d4434195ca) (ReplayFast.packedGroup 6 0x28ac42084d50062109c04580c90e1a0f1c1c586ed140207540a6887905720bac3b7861d015210ec0288259100e180c3f1814301e6080c4168669085100c621e8019062e003c02a80310356201c30f8a2b140227f44c28987108a0b5c358808d145621040c386ed0a0e0fe411f841908260dfa046c0e307120394403843d1456210426a815b0ab6180c0a18145100e187c21e8a2b1082135412e84f501fe25b44b2843705d60ecc382846b0086013c04384f9033a191c04782f5011a09420a2c43108da0c3c3a389f513d627c417c83550fe61fbc11083da81cb065c0d086470fc5038e21e8a2b108211f2046c277044d01563e184d7034218e419f4031900e187c007843d1456210426a838b171a22c40fa83a104ba151c2a6896d0842244c17580310e421db41dc86b1065a14e4106866f0cea039414d4031900e187c0988200801f003c53e88b30bfe2b92007c43d09aa2b940078057084e022c06483c707161bb425681d5065e0bac054884114560d4c376838b15ca10f401881430d4a180c12c8051087621e4436828e80632b94403861f145621040f0842904ba01244b58965086d003e04681ab028a10f4515884109aa05cc0c48055019e00c4256802f0876003c218830f0cc218ac071896d07ee0f1c1d888910b4e095a071c84103c21a94403861f087a28ac07f8213057a0bac19680e282e702340d58145087a21040b9866903ea10c412c872903c105ce403861f087a28ac42084d501fe25b44b58965074209640ad860302860d2c0bb843705d61c14235804f02e502a626a81d505d6109c02b8ae5003210f418b8a2b10821c843e18051087621e444889ff0b4e09ec45388ab1146187c40382f7108a02a2071c12b08dd003e0c480cf00aa00bc21d853709aa10f4256800f1456210412e80ff12da0e841fb82a909ea130c0714173825627ac368853e828b201c30f8019087a0c5c42084d50e4207fc3e1823d0fca1f8c138805500621fec3f98639005e10ec0b9872114562104286825d0e3a05120b9c173150a2a5c2fb8179082d05ce515884102e625b44b58965078e0abc57c88ab112105ce403861f087a28ac42080ff154e05cc37f86a505be0d2c1f0817502560e5c241846e82e728ac42084e110f2225c0b9835489070bac15e41ab803210f418b8a2b10820e4c0d585450f86180c12c847d83ea0e8412e896d01fd0236403861f003210f418b8a2b09aa0e2c45881f5074209744b6804905d6023439081ff0f8608f41d1849d04e201540188163023e137c235847d06950236515823f0772187c420808d009111f616f812a85631fd435783de85571aac4f1834a84df0aac54282b0842b0854137447785d60bfa231c7030e21115e3ff8396883309740fa43cb99061a24640437f86fe0be21dbcaa90bc90df612b873d033d0dde18d84c704b50cd6572864707450206207837515ca21041958335010225b41d982cb090e010c27c8646866b20ac57240818c3e201c35985a30102180c0ad83350b090dd60d280d10d620fdc24385fd12da0bac301815b0286170c235856f0a7e09742c285b086e30bac23740a981522a5c368433584ba0dc2197c38709be06ac3e1889885330cd419583fd12da0124337829885d30e8412d896d05d2141a0e0c63f135d01d60ad81c100ea071a100c61f100e105c1d1812904010c9e33b8b6d0ce10c1657687710cfd07760ee819c85bb11f423b8af685330bac14c42db95da1d9434142d985661ebc73d42a390e20a8a16bc7f50d5e1d9c13c401995ca006457688b315420064576877114fa0f2a167c2eb0b110ac62fb89df0555093612682570eb50ab60b183a284f3093c3c242758eb2201c3f642718312227210ac27904ea06720fdc43d0d6906ce0fe84f682df16442e287da81ef1ffc3f540d791562be2061c41508322dfc572406380c63ba2042c1ff010902862a685470609025604780f081170c6c29d40838d56278c4d64081810217dc1a5830f0d5610c40cf866902c902060b7819f0d5618fa03ec68f1299006600c8ade80f310941fb4019917e0c6c2c088951086135457288070c3e01e421e80d707120e1c1c586ed095a01f44b68965010225ac0fd82d905b600641bb837d097e020c20784c70e360c9c19783f704b20ecc13f80d103fa180c2ad8043009e19e40ce811b011e022c49381b3012a10f437c821104e210c42a68304812b030c050408b858a0974214821501cd020e4b684d5087a160418d86ed095a0e2c50d83b703fa056c27b86030ab61be40a1808312da0bac1d9846b069a024402784bd0906067404a89f5034e0dd2041c45704ba10da03ec4d500f210f445f85810636035c37684ad07160e1c50d8ae50c3e201c44a884300fa131c38d84b3095e09640fe815b0c06156c37c814305be0dc412e8049122e0bac12b846b117a020c24181fb05ba122203ec07901ae0e1c572889510860b3c16d84bf00fa022c03e88bf0b0210f418d80d70716135450d8ae50c3e201c44a8843084e015c06483c706a6075417582bd0092249412e842901ee261c15640f7861e0f1c42181e10c561a9407b85b90dea2242045c581087a0e2c50d861f100e03fc12e8aa7152e10a4187853901160bac15e891f0426261c4c286b10dde1aac4d389e90296053c09986d105620884384408b89aa10f42c0831b0dda)) (q (ReplayFast.packedGroup 6 0xb9c35e451f82c60e8a050c8070c3e0282098cae5100e187c0984511844e08ac187882e8a032b9c70686d3091913ee357870880132a944078a37001112a62548aec89f319a4550842889d702c405680b315520df2257c43d095d0a1e57087f5050d138e573819d029e0b9417f44e185d601b21edc6af07b5137e118880c86171b7c37e42a5900a1932150c023004a2b9c185824b05ca133c36340938542024c40882a48543204415044d7817a200a0b8c5cb02e1133657185d70e66094a1fac99107e9131e30f8969100e190433a44c38b1a1b640ee44bf861201e225ec3f712da189a259cae50d7e201429883b28953260c25441af95c206040d744af896e0c2c2dd44a994fe0f220bac31102e904a6094888482d71abc50d816a892f0fbc04b80e88913003c21d8ae0868b2bb442c8344890f20143f642d784620b5a241c5d50bba2b8223ec0b1015e1a0223bc56b15c90e460cd85d90a01082e1058d050196087466f8cdd166e341a0f8cae315c21cdc0f8423d881e08f2082c10515d109361268ae885eb0bd456f429587220a520a6cb9502991196457882088830344415443f951e1daa071c13301c507ee0fd8aec88770c2c2594437909e2b7a19cc3110671107e35a8aec883717b457444198c0e2ba2209c6f915d90fd645885f487ab1bdc57443c995da0f545c883c887c318cc57243d394da2bb21d9cae510c6106a063c96d018d0e1618e854486ff1f4c4434321864216aa18bc445062d0b7645a878282df0b740b74377803e006c0ee4021804a00840ee4375807e03a21b9c35700560d321b7c4cd15c10dae390830f14aa0ee2100c20115d90d965428a8915f10b5e2db82d684db2b9c1368b1106ad06d645081b48687176431e834286a7060457041d595ce0c6c26a81d4865f010c0e3432d80860d32182c8af0ec50bde3f38b7d0fc50aa61548a0685eb141c2f4819685d3260c39f416f82de1aa216fca1914090b763ed83c30d510b5e6788ae315c233741e187c480db01b4232425d922e11dc48a416784ba2a842114111821e04440b342c185860b0214ac2950f4d0b3618981dc84e70a14139822685072b9440385bc84530a0c11442a9973228120b7c45b15c633cc67d816e853334d45728d510ae10a56118845b19f61f6c317427d888210fc28342719436281211ec95f05f10886271819e842b35b411b42139a860e12101c449104507a62098ade83cb25a431241dd9a0a341c0f48ae107862b8c0f281dc84031dc41e941e184ba2b9430f810083571bfc243819a8313213477741878b9e17aa0bcc5f10f2505d627e84b7095905ce0988540801f0c6c0074171945621e20b3c2e508dd035e45380d682b31cac1b280e481171604045414f86e6165a0a2c24f05990426165807f0699031e175834c805f031c01740ff811e12a2079c2590e9902a641c84fa814325a4080408d95be0a24427400f801e2bb453e88b3060a2b92041c2b70921003e0078ade81031f440cf40758aea107a028ca350da100c61ad836104290066403808c801f10f4079800f098e103c2c0801909aa00c402881a30132028c30d82950152020413884ad066e01d45724081802e0e1c174825d03e901d630d814e80a302a401884d50b0203cc00784c700ea020402880a1001e03cc018805109aa131c2c0807501020e1c1d0896d010502860a281a5030e12b404182cd0dfe0cac4b688ba810728ac4208979010626a42fb86a5059a1bfc39185c7136a161a028c58101a218f41bb84eb034a0142040c581145621041878a7d047e10c4376825904ba12b40d286ff12f20b34195808300a2172c0df85c704ae010c45482c480eb16040fe823d06ed00c62c0800f09aa03cc20f84c7081e006418b87c30062051403a81870c3612b419b814f15c901d600c831709aa1604515884100ea1c6c2c084b309aa28ac263840f061e29f45428a89047e10a4376825904ba12b40d286030dfe050c0408ae50c3e201c0d280d10c7a1ac41fb833f12da0dd42b7858505be1f7c07f408181420cfc04087f3021101d603a858101a20ddc0d286030d62050c4c2882280eb05140d2818702b6180c25681430c021bfc1958823067e172c0df80a10086176434b860500ea108421282dc829f18e4403876f05ea1ff439d41458b02141c1bb40a1865613542e581bf0086176434b807508420282084cae50c3e201c270856f02e222f42b981018b46042207fc51f020103ce00784c7081e16041c588b3115e0fd4066830303ea0974263840f0b0222bc1c583f5019a0c0c068801909aa0c5c1388ae5095a201c30f8298801f2b7c0078aed14fa22cc1828ae4801f160400740e59aae356413e870304e60dac1b740e3829e218c28f400f801e02a64578762806322bc3b1400f801e2bb453e88b3060a2b92007c43d001e00c421380c90e0e2104515842701920f1c1a98ae512f21b0c4038051011a0b32018c03115c902363b787e280a318e43bf4031801e1b0c018897909aa02344208a2b01062aa4361838b0d6625b4028876f0dfe207c31e85c709f20df42ed82eb076d02364208a2b0106201c30f8aa9074208fc4b685f70c4e1acc4e0815902ce105202ac50707e90146403861f155220041e38353059a18e421c837d0b9e072444880c10cf100c6390849d116221b4430400f95ca003c4c1800f087a) (q (ReplayFast.packedGroup 6 0x1e5412245eb88b617aa30cc8b314dd183e5718733075117762ee8eca89671f5c2e484b28c1734b42f246078a9a151c57b418795c228ac3518595030e067a04acadf021a0252302c6410ef90e5656f839501e2100c01f887887d30fa474345b98b7234b414c4603884e0324386870703d20bea0f1cae10fea078a300c1e907ed0e3e701838e88cf119c5ab846a80ab160402a45ff801e0e1457045fd9dd227c47754445896e11122fbc6d315cd17d611882df19bd17b642b87b68a1733c428544c389861eda2f5c4b31c1a38521a7c1c316920d3a2f4cae3101607e200bc7e10e0100565738017002a158c0ea423184621f6c39386b7005d07b63ac81ec89cb067c272875e8bcb207420085168bbb0acc02c8e7a8bab1f6c2e281ca8b971edc2e283908b7b18543a84559945615621f7cae9151e0fba2cfc9230e72167a1edcae114560f6a158c2b115c10c8e3f0834686332b9c18c8323032d16ce01787b687b7172c1ed45179a821eda0e5c1cb0fb61c9c35b88568a17170467d872705be337c42b44df95c233741e1887a898b0e343dc8cdf0786142c66e42d788be0b5a0fbc5c103ed12ce7188754891f38c43ab44839c62123a03bc69300ed116e3498e1a88a31a4403b42339ac608ca200cd630f4d082e1058d3887ff082c69d400b8416002a065c0cb1a710fd60658d3a874f032c00543a589060e921c8c48308a10e362418d36846308c41c642f78462116a0e5c1cb0719098e571809b014a027c51c826285931d8425942418d620e4210dc51715d1060e18483fe81bf060c06f417f82b605fa10cca8b0c1d06be30c876f098905be43683f481c7038c572408d84822b943ac808d0fea1f92046cae50eb205bc26f83810432201c0d7821b05ee03440464219904a193c50c86390431090657087f515ca1d643f242198dfe195a0b7cc5d0462116c0658ae319e233ec0b785b31ada2b940ec87590fc207b42de8cdf04820b2410c8ae30eb207b45708ae905122094068864b0cb61aec20083a68b9b248442382bc849b173c4468889049913ee2ca84fa87b72b843fa83da89bf33cc10581df0b6635b40ec87e109be16f216bc46105ae07622e3cd410ab517060e5845a8b7b34ec69b85fa8b732b946a083af0ab516de30f8aa90da916ce0058d3b08c116b610b83f68b57082c696800b1a7211821a9c00f06a5084e22182128983320c3458c808813102457044038982100a2d3c31b0e19168e36b83f08b2725b44a2840f06220fda2c4c1fd0bc1084e43e82128aff0c4412d4579815e029c34c452b870a065a039c07305d9147e41c8ae88a3b050c04b87910b81113e358844e8a2f2a3c39242c791620b1a1e9caed11662a841e94079863615fc03c45138bb2202c28d44018c1a1f0449284008507187c14144e995ca1d6440384e886ef3ba477589f308fe3414683837709861e6c57087450a17075c5714505828e0be2245c8cf15d911563ae8e0d08a90ffe20783fe88af1c44226c3770db61eaa223cadf01120232222c3110b0212b206fc44d01bd0fce06887e287cf1f3c57242db95da22cc16d4399887a28121a3ce0d15ce01dc24687750d210c76335866d05c10abe20783090e19075657384270a5501fe57381d50636109c02b807f055d0b7e5718cf10786164216bc2990fc109a60f483f8843f2b941d9880908ad06ce3b683e6831f0b5c228417f82c60e64170411186e60672069c447036501de2458e0d1c31004666f801118da072c354821f15be034c572801118da072c354821f101a01dc390839e81a734b469a8d6d15ca35046a587a71ac2164c2f8879318ba120a03bcae7002231b40e58cdf0d52087c4068ae115be317410c824119e218e431e83850f86000432c40698d7e0cd2033cd651a82353a008c01115cd00be1188240802307fc017806701a6158c2138d6d0f4e004466f8ae115be032411886a9071a087c40680770a2e0e2c386806915d207a4678824105bd01de5708adf04d208c44068ae5100a03240ff80670ac6109c390870b07421044282857d0fc6197c08884dd09b601dc4c283bc822308c44068ae5100a019c570811102fe14ac0cb41118462203466f838d0d522b8456f82891a822b94678853d04820b243d087431a0a0444104818e85bf0b243a185610af2210412642698dce022a069cae50e420e7203bc721068e1f8a034c563070a142a017cae5005e077c10f8231101900be01780690f8601dc18b8ae680d300bc57384270f8614ac6788cdf043a33ec3e18001100a2b8439087e30fd6187c1188d6d070218e412087a70dba1e1c3a140538cd2147a017c02f00a62b9a017cae115be00cc017831d15cd004600881df043e08c44064011887a1114008800d0a3a144c034844907e61aa40e58c6d05be09a406943f3888a0fcc18e8ae687e701a42228011043e169c2d18011001a144c28e83f30462162456f45a78a0e2b7a2d1c721086911163e184448b2f34b469a8d6d15ca35046a587a70f563582069c0d307e6158c573459199f61f6a2c4cae700d2065c4068cdf15c20e142138cf10482317410c4587881e01522b9cd6d0fc1087e6b6821e892f2ba415f895f092d15c657488af057d159e40387e88ab7353c6b2454593d227bc57c4271867e09c216fc86f05bd150653e856689871b6c261453b84ae1e5c0cf452b95ce) (ReplayFast.packedGroup 6 0x19e6968cdd046234d4570823d0472157c1898d2d0bca157c23b8066892b1bfc15444938e420e8a06acd2d0ed202cc00e85f70e06035223dc7d7096602cc00e87030abd11ce678847315c5035631d80d487df34b42308d3519e22b8c5708cdf005e11a2179c5f305e63b2c1d38edd07de0e3400e861c88eb02cc05887408467145c11940c194fa0302239cae119ba0f0c2d9447187de0e9a1ebcd2d06ee177c3db84770e210bce77882f307ad11b61a484a305e63b62234cd411a962b942af88770bc9118617b85f488bf03ac32885ae878f0f1c11843839df20e0a22ec40f07f1116643487ac88830bac0b1846687e7261422e43a786f60e9a1f7c79b00b211c21f3cec70b050e9e13d83a687bf19cc10f854a87af3b647798edd0bb90f4e4e88048878f17142c843bb84a206e21d3c251045d0e9673380ab0f5907de0e585c503ed0c9e7658326873b33ec393438d894e3bba1a4c61309410c9e3098ee285fb39b474042ef9cd6125216dce6b1d010ade1d384688567117c234428d874e1182005c00b08c10a0e22f846085033c9422c427b9e4a0a02128cf25077508b604b822c8433086457442498fea13ea0cac91f0b3d03de3ac80f682f706540bd88a70f920b4c17e423d84360e9206fc1fd01bd087e3178ae6843708c41c642158fee28741eb41f783ee1f6a0eaca391415052e413870a80232b9457482dd151e052c19f80110dfe1a9c411401180222b9457482dd029618ca079c2b7092502d630f8326802300442c080b480232b943ac8ae9151e2b9c42080f3100e0c6c15981d51432092416e83050022085457287591001085610a87770d4e086437f8011060a2b94403861f151e1d6410a87770d4e094431e86b1049e101c11e884707ee067c4b680e10ce10866492860d0832086c45b8268842b201c4c289870d62085c2d68707020907561418011042903ce5728ae7084e0324574800f15c221042ff835306360acc547843d0b4212bc51683c70432075413d821f084e032418d886f1402169c38380f3028e0694082421f91360a34492860d043e180a146cae50eb20bf445386ad134e03dc14642b395da2a8416d428d95ca038c4048544850717fc18d84890896222a128cae915ca187c10b83a1116e159c3c08791082e1bbc1f740e181c2150c29442498d5a038c4d34203840611d42a9421592d20826320820c840b0d4408b85f88407154c23d877283b7018c2fe81db088105f6261871082b73ba4775858b09021e4a033c58d0db6019a0a8c98505dd052e04d809d103104e66a5838d063e1ee207bc7f101ed04966ac83e71aad02ce01280230bed02ae05380ab0d8102c605880b30d81007600d801d0bed030625c83d28023004405acaed0eca12a2033c6cf03b9004656f801115c214dc01f80b514361fd435783df0a7e04e43908ae5100e09245748a8f1082080c30f82dd02a20cfc2ac814b04ae082410280e9092e07a445b834903ea1e341284011802204e45748ae5100e13a425d89790e422a3c141861f024a28640b784e709ca1ac43c0856680232ba45728139100e1c841f98139073a0b74236884115ca0ebc56f8ae703ae0bdc26883f904d2019c4208a8f00220534318406780ce14bc11887db19be33ec0a68cf30c9e056a033c139073a11b44208adf15ce13441348a19017603047248ae502a23c941d6861f1bf2201c17b83a71a820ebc23484db1c1a3a1c76c87211c0217ac0338e15087a0c6c72f8ec7074239ac73f8673042a184c2288ee1056e3bc42498655094a16fc1bd8eed1dba3b2c1598e7b1cce394c3ea828d09e1019e1ce8ae709a209a423682dd10822a3c0338cdf0d5e053441140679df2134456f8ae7073a392409c8ae502a23c941d6846d1bf2201c17b83a71a820ebc23483851c1a3a1c390823107ea019c23981ff167a134c20e8e5f02621494360817c8a5f0fd4033857281832a3c2c585df04ae21aa05dc0c101762242278c71f0a620ecc128852e89a304e456f8ae7070a0e1c3e1446d873a2b9c56f8ae5100e0e1409c872107e62b7c18481fd04b511067748eeb00c6177c4f8859a873b2b9409c8721073910fe2eb8cf2863f00843c942cf89a210f422242bf863e0f1a141c5d30c4909263ac8440843f254c2b8413982722b920bece01091a0adc38084b3092239ac124415b881e21045478a190dfe1a1405a824f047a056c21f4151930605420adc13313de27a43df8841151e1d6407187ff10120d5415f8219043d04e65748adf05062b9c278844912f226144c384db071610641c3838910822a3c3ac880705ba09e435886ff0342148c1ed825902fa056c09c87470b6211b423380e30cd20b3a278c987130a0c1440382dd04f21bfc05a84f10eb21ff2278c3f904d2103c342428395be185c5748a8f1082208c0a186a70c622b84573838505060e241c3825909a605f4278428395ce0b7437f83051432281426d843d03020c6c325842302ce0a0c1d084b50a8e1534326842103a1185e4c1815115d111160c084448383185c12840a9867e02a20b5cae114361abc0b581c08bdb2b8466e858d0bd903d607a86088c9b010c0b18717038d115622a8e528bab33ec2ea412595ca2aa4092464b86360e4a31fce4b0fad123e3ea848e8c67286419f8a048c5f219425945eb9c0217aa315c7b91039189616e81448c3b))))) (q (q (q (ReplayFast.packedGroup 6 0x60c30f843b15c60d0c1fc80d1001a0cec0ba800105491686148845e8b3f1eb42bf459b802234b22accae515421dc42ac8ae8837b15dc0de4545943215122bfce5f075a1ea22b2c40f08bd0b8e1718ae48ab329f44c1861882f705ec24243218c820282176c8050fc50aae2ac8ade80270c8412c400d95be003400980cd0afd051e4bc82aa81432b9409880a0827b163c0a3406b899e10f4366813d00d613d4176453d8df6224a25acae3100a1ae445e80c3029204dc20589f7134d06160c280cf0b51014657180510bd10a2e25a828a8a4f10f40b344f1860a2ba224bc2570b46067a1ccc4490731114e57689830b35106e67887b28803187c12b86668697082c26182990fc217ac16b84511db2397c09a412b82560d2a16acd071a0a25944b582d4876300446968c6d098614b4282840103ae13c20a3cd2d028d0e9e4b485d70c3e19ea1bac4010abe05e41c8431f8a7a2b8a0e4cc6d063d02d60e480bb016903a630f86390ede08b407443718c3e113c3238172857f14a415f8890866f07bc04d82d0832b0eac0ca816885a31bfc1684335871622bc1fc406995ca029403442d18a4e0902111c91f12ca097a0f2c40f02f904d60418ec70a9608ec339813482fb205434f41618c3e079434e8916828f1eb40be838e826b1c5423682810372094425c838306ee056c2298582805b2b8c182838b10820c6c09682570de60ec424b802d07ee0dd419b896d026a0e9c500841b0c36225c0cf8161123104d64d889a90256050c11184f5026a187c572413584be0dc448c412d826a051c4fe82d1026604b44d3429395ca187c2b28343052509965728aa904ca0cd22b2cae50c3e0d0c19a4541947204ba214c5410aca0c3c2148ae50cd2187c35c88bd110210522a2c86f0a8914f6402853c8b372bb4550820082331f7408c835088d7014c2354367852218d2008c01115bd05661fe874f12da0402072c15906ce039229fc1cb15c633c41e1853e8b1b20143f142cd81960a642ad82cd0b2115ce0f484c189822ba22a2cae912a61302282cc6d1a5a13ec2af837902f304940bc44c190821412119cd2d0b82032c285829919e22b8c5708cdd0786215c11942b798ba20ea039c2310a5a1e746968073005d06de15b828d075e34b406541ad807e2b8414481ad036d0f2e1e584c10e1e15144f3868080e70044678407180e201ca0f6c01103da2b8a23ac8830185092638a8474815b02b451582488ab300443028ae2897700442ac44af9c1a087a241c4910b9212ba0d6cb33035911d625d858308e902f657185d7017a146a23ac4830ae50ac63ac8634802f337c0088cf1005e14942308ae115c635b410d801708e9091e1238e5f1ccd02a65708a8f0a6e286c05482b08ae709440dc41838b02060a2b8c11d0fb90e3e3d8838f0eea1eb21d3cae91082261c4c2833f0dfe1ac41208523074d158632080a08ab32b8c3278104874f00fc12b8496874b2b8c399874a85fb1954724821f0f621eb417e416995c6204c314816885e31e6c1d342db9c9217ac2c78e4915d2152c16d83a505e114fe42b84fa8493173c124421b8956086c010853e8223021c088453f8ac21e4a09cc1390ac21e72229c21308a50c7e1bc831e89e331b466e88570bda0c7a09ccc6d039604e218fcc6d0f6e0c7c0c7417d816602c4278817c889b157c22684fa80171494005452f8416002a1ffc3ff001514961e383fe8a2f130c1ff44fb8c56145c20044f18166007438144e995c628e434a44c599e220ea24dc6730935125650c849489370db426244559a8214b2168c2d115c50eee24782ef07761954725849f075a126a1c7c38f08a913961078484899338343d844538be60e3c22a8e6687cf2b9c264835f06ad0eee24787ad07ce114c1dd41ef867e07ba241ceed06f50f9e72f8482846718ac11941ef8c8e07ba117c45b0fae152c339836d0f621eb473385f30486128c14083e7045d0eee32a86730775134638a84b8898b090c251828103720f9e12883e70705126e2a582810ce6126c0dc44699a5a11a403343bb8e2a0d2425d84b90775126e38a84b904a10bf673382fd0ce61c542368281045e09441c1849b0b05020605580b101010f1e17b83c708c1130e28585c10ba909ee779827a87073bcc1c1437b9de60dea25dcef104f512e6778838289673b3476e445b9c06116a140cef905010bbe43f82ee8907120c177449190fe1242257c4830921086e10d85fa89571ee42fd437586ea2b7a107c20f15cd11a6255846885a712ac16940c181822bb20c7c5cb031d0d3e1a78ae6895707dc26244a983ee33cc1bc84c515c620742e2823c88e313f425741b3930e1afc0d9442d875610b21d3cef108e1062676c8ecd1dba3bcc0c483a6857710f424441ef8576066a0f5cd051a0e07ac0f7407d920601f20fbc1f708c1126e02c85f285a7182c0eb806685771afc15d417b8f361f7405583130e2502067108e23093605ec169808115f111d617b823107ea086c2fd87e10bd61f5c23a829482d31d2c12b415f82d2057c16244a7930e28120eac97903a9114e25582fc826b04d442e41d39a5a2bdc39581eb08a5071e57181d3009e071a252ccdd15c237e410787690042163443444579a5a33746a0839115ca2b8422b883a89430c6c2dd42c18582065a183cae50336191c35f83b283872b9c17383070385) (ReplayFast.packedGroup 6 0xd2a0e4c59f049105ee76c8e5f1c922ba41d68c6d0b82072c1fa828d046e0a643f084510106087c2a5867309321c542518cf10426110c1c783a50afe399c0c482f300070914001817a82bf3b647248ae91d8e1c5425182810372056425c83831dd23bac2c58583090211642bf40ab8fea09d200ecadf019e134c064880718da141c6b680d101a62b8c678850b0a2e04e400e87e1053234b43ac850918ba337c42b821a803b37e46b68c6d01a6142c67883ff046e2ba41d68e5f1c9201dc0418e0d1bf23b6457483ad1cbe2b7c724821f0b1e152c339849900f607240698ae315d200740558ec70f36057c50c813b10d2201c35c8429130a27f415284f7103507263d6857f0486128c0698ae319e235b476382491dd23bac0ad858b13e611fc4128d2d08661c446a08c5d039104e656f850701a62b8c67880c9100e31b46b680d103620ebc3ac85090abe317466f8857027235020d8c0c91ada34b46788ae318ba0fbc1e1850508a905de6788ae306f211a20afc7150183127c14084b9012705640dc407b8ce6126476c8ae9075a397c724838f0afe399c12184a3031209142428769003a02ac76382f080bf01741c38adf03fa141a02ec12308a5016e56f81b115be032463685c11ada0fa476c805b100e1c843f1405b80f62ba40f68cdd001e39243ac81cb15c633c41198e5f1a5a0fd416b83c310ae187c1d6853f00b638341a3821f0f3e020c2a58d591a823b1c32a86730f6e1c5438884a3071e0e942bf815b0312091462e84e480b72b7c26780c9019e201c1888ae9018207b408a800f071609643ac805f15c61ccc39a872f12d625940fd8257058a097417580c706c20d7c1ad806b0086016c0ce805d034e081c2ca815f01261f9c4fb86d10dd627f40bb409382fe0c54233405f95be030457480c900f607b43ac800f15c6033c12c838b04fa201c188805f05d624540b486370fe61fec1d5405f95be01d4267896d05fe0d341b983e700d60e6c1ae824b0086016c0b1851b00ba017c025811b03e60a9c2a6860703e2024c01882b483632b8403d416583fa0962091c38b0915045630f84cf04a22ba4188804905d6045406483d9065a083208acae90182187c02482eb0716059403d8ae1001e2b8c2c2859503f6133c1288075100a103c18881150362166435c81c507360d7c1258427084a023c14f812301da1f9a08ac0c10622187c1c5891715d201ec570800f15c605942c2859502d227dc02482eb099e09440f6875907120e1c402840f0202067c213870d05420e9c18c8115018a01ac2d0833284a303046b6807b19ba08745708ae9001e0b7c1fa81ed0eb234b414c87e105ae1db41d68e5f07162b8c1e18cf11c920d8c207831101a2164c32087df1d0e1c3437484bf18da187c358853f18ba173403b808303f20944570800f15c6201431489f70d450946340883b08b61f5c2a58673093210020fccaa904c107b6060838b00f62b84574800f15c62014207831104a203442c986410c3e18e431e81ed15521b1425e84eb0b6e13342bc82610d3204dc0fc89c70aa107b612880c10c3e03442c9838b07120e1c03d8ae115d2003c571843d0c6a0a4417a80c11cbe2ba41d68e491ada01ec570800f15c60f0c66e821d05be0fd46788311081e0944320870d18da215c25587e107fe08d40f68d2d09f601dc04180d1097e1ba474388050b3219247068c83043e152c339849908010bd6211892102ca17342da84f9093a0c3c0d286f305e9108e0608e5f15d20eb47248d6d00f62b840078ae30786337410e82df07ea33c4188840f0c821c34636885709561f841ff823503da34b427d80770106317406884bf0dd23a1c1b186811076116c3eb854b0ce61264200cc5d18da33c414a8ed9107601d4763871509460e947748eeb06a211fc240828508be045c2b843a5849215fc706838e84a32ba403d8ae1001e2b8c40287e2840315fc12440c195d201ec060826b15c2003c57180d10b19030657485af00f62b840078ae3100a179c4fe862903ca0e94200407b95d222dc060807b04020e2423842018892168c10040c188762b8c188840f09e21c3430f8ae904a2108c0d180cd001a07941a180c088470c4425b84fd0b75094645b83870b5216c20e6c1cd0401060e6798ae3002216aa0baccf315c60044696820a82b3156412840a18ab22bb421e8aed15ce060c0ba8ae10b020c442078ae9084608fc0078669078202841fc80d115c6187c1a1880700d2093c0ac83710a3e12d2200c40115d909262ac8248826b156409a434b8ab20d2a2d9caa115d90bf62ac82fc85e31564178449b8ab2126a13dc55904f508be2ac822e831315640c442818ab20a02179c55905e50ba61748aec8b63223c57643458ab20d120fdc55903f516be4598aec883f156420f45a994fa2bb2209c559082507360e68aec8b4f178c57641f58ab207d2218c5590861168e5508aec8a4f1dec57643fd93062bb21dcc5590771099e2ac826686771de457640a195da2b840078ae30b020f0430f8343084619a411f88070c8222bc0f080a1096a20e432342098cd20f0430f833b0412010c02482eb05350cee1e0861f100e0fe41fe804901a20bac10b8043053505d6576858115ce201c188840f09e200341fc83fd060603444b68ae90a4e187c10b804900860bac14d858109e20c4420783fd12da)) (q (ReplayFast.packedGroup 6 0xc4114822502821f320e3ca1903aa3b6470681511ada33c40c08e4919be087469680cb15d219a472f8ae51a820eb41828069093a1dbc3238e870d621bfc20d8523073a0fbc14c805d0fc2020c10f854b0ce6126c1b6857f02720f5c0608ec70e2906063be863d0c722ba40a88a8f067e20c43c4415d95ca187c1a1880500d20124127815d037504ae1198ae4823f39242cf405395c2060426d80d314320b3c066838509e2160418d8ae504b20e8404583b903ea10744b68421084a1c843e1854700a6124c403800105ce0c5c0e8864d1086085c06886390c7a1ac45748269067e0a4c08f827b016a071c095427b8e42136c1d0896d0c3e124c1e9803a83b7201c30f81da839b163c0e6427588061ef2005c01119e2002a137c49105de0eb431f4261885e2b9210accdd15c208c4017821484a70ba419d85270dfd08f6434805905b108ce4028306826b17ac09a422d80220ac45714223906e2b8a110cae9115e25a4304421b943e14f209fcae1051204fc308415b8c821f9a049c4b301263b1c1c6837a819b2b7c208815a810b2b7c0668084842b14b42264135826a2b7a108c2bf15bd02a604e80a3015104160828ade840b257410a40ad814e02b2049c09304f507f6049828083cf254c30041db8cd2105a0e6c559077506f62528ae683770dc457241b9892e2ba2074c8b501d106de2b28ade836b117c56f41b18a822b8a0d7c3c70a0906b6207857283270cd4332411982322b7a0c6c20515bd01a604d80688317120c573418585a605da0bdc0d10b25056e2ba828a82b30c940c24139871e2b9a083c15b15bd03662818ade811b06dc57240638716122a02fc6cd007613d4286807080bb0a6416b832280b716cc0e6403b88d611ba00ec01d070e09ac57481230995007602e800982462b7c00e861f15d2088c2758507034a017c068805b02462b7c00e861f15d2088c28381a500be0344004803b15be033c181812315ce2ba42758aa90c3e017c06883e307b2018c04c8ae7034a2b7c57483b705d613a400784d50e0a1bfc57085db037e13bc09f81bb0359018e0318099034a003c37f8ae11432148c2778979033e058c23a406395c628e40f340098012018c1db884b0c8e0232031c4eb15c628e4031405b82de016c0048099034a1252055c3b50afd016e571805b0d8a28e440d8646811b10e40cd4009834a00440b781450c8e00242b3406395c61b14554861f100e102c2aa819f02921052028c80715c21334571876f0c3e088c2758aa900c6099442581f9058e0edc4b5892304ae165402881370811018e57185d90a26094c083859480130a440048aa90c3e06bc1168063108228644bc808d061e13fc10888671362277c3688ae109da0ab2046c5e10a3a2b843f9826e80c725e4288405b900e2b8c2db86c51472079c205855703360524110401d87ca017c06883e9079a0f8c01d83d902460074573805b15be033c2698a191d8e034406485071db22b9c1b18c6d0b82201c57483ad1cbe35b47248e0d00c606945748043011a00443118ae30bb21e6434d81aa811b010c13f832b15be032476c8ae706b60d7c1b08e0d15d23b1c1b18c6d0b82187c1d68e5f1ada3924696841f0e06032c62e808d19ba034c2068cf10a1607f41bc829905ae06c43f0848d01060bf4388818f1a810236381841f1c1a3b6456f80c90c3e31b457483ad1cbe35b40468e5f1c922ba41d68e0d15be032463685c11a5a032c6b681cb05ae123404182990fc23b1c14480d918ba320411c806705fa1c446a0818e811b02340de81fc811b3b1c72485c11a5a032c0e582d7091a020c32a82990fc208f42af82fd043e152c339871509460a040dc815909720ddc3cd843f1075018e28d820d12d625940318ec706c63b6456f80c9100e31b457483ad1ada392406880110eb202345718cf10a16159c62e848d0a12145c3fb808315c2337c0ed8655027200bc060821b0e2a1f841ef40639a5a032c05580d315c2337403181cb05ae0a6424687e10106195406087150ce6152c10f818b02f6063416a84fb10ae33cc4038233031a1cd4519872d0d72317411c8681079606d20bdc6d10c6d02ae56f80c918da170469680cb1d8e3b6457483ad1ada3924068850b05ae0a6424687e101061954055806301821c54339854b043e04e410340ab9d8e392457483ad15be032463685c11a5a032c6b6850b05ae1234041865505321f846788cdf0362087c17e854b0ce61c54060837702b60ada00ecae71bf23b641f28adf019231b42e08ae9075a397c6b68e4900be03441f4803b1c1a00745708cdd03960fd41468237015634b414c87e10e021144041817b0a7e003c763865518ba019c31d81f282f70f9401d83e900be0074706817a8317062c0c981130abe14b46a042338da218da103ccdd0a7d018e2fe80630da218da0fecc830f96154c3b986531242153426c84e1123107ce23e815b03e3205c0e4c49f0fae0a042a581b90ce613440ac417b9cbe392457483ad1bf235b456f80c918da170466e81cb07ea0a3411b80d115c202ac69682990fc21144041821f0a9619cc24c858f1db231740f883c303e6003c7638715094605ec31d847d02b6205c0e441f39cbe2ba41d68e491ada2b7c0648c6d039617041fa8d2d05321f8410f854b0ce612640af41f195d20eb47248d6d1a5a2b7c5718cf3001e) (q (ReplayFast.packedGroup 6 0x3cc2c0810d15be00445748ae7001e337c03f8c6d039634b46a0852d15ca201c30f8d6d0b82032c14c87e100ba008c00f87dd1d8e03cc2c08e5f1c1a3a1c02c80b312da0254337863d0c7231741ba8e490106087c32a854b0ce60d2407f8ed9057609246fc80aa812b35b40088d2d00fe31b42e080cb15d22b9c0078cdf03960a643f0805d0046007c3ee8ae103ae21042c08a191d8e03cc72f8e0d1d0e0164059809512da003c66f8c6d039600446968d410a5a2b9430f8d6d0b82032c14c87e1068610f42108425001e2b840668ec70b02397c1a984d506363a1c6b68489095a37e425887010e5609bc2af86550b1e123c2a58673069203d4085816f04c90256679885709f621941378655022e25b403f8ae5100e187c57384d50636008c01280950c4e1dbc3b682eb109622a435886cb04ca0da410b80b9016e225a08bced90576127c6fc858f091e152407a410d8742096406940ff8c4e212c13240f59d0e3b64124811e81e7190411040f182a20a3a076cc6d0e2205e422b40e79a5a13ec09e40b58ce60802054c44b09aa003c2228ae0813f0a44243409595ca187c403862706822aa4273884b109204c4358844f0dc9011e186804680c30c14574404789a60b02019c3ad01e5006e574803315c2006c33e825307fa0f2200dce0d15ce00cc66e821d023234b406580471d0e006c6b6827d1bf20c4c76380591cbe08c414c805d0fc21c046a0852d0abe062c32a803e808f006c574884100662b8450d806112a621bc15184a712d203d200dcadf011e006c636840f021a2b9440380c901da056c38d8ae6803702540238d6d003502560198ae1034e2ba405487f507b62a3c0b5898704f1011e0198cdd043a072c1fa8d2d053235b43f0401b803609f476c401b808e006c04a8e8708ca2ba200dc3130036350204ace8700c300cc57086450c86252c138404795ca18ec019804718ba019a023c03315c22ba400880a907b61abc57181b304f1006e7248e5f00b2006c33984af0a95006e7638e5f00b200cc66e821d03960fd414681d900ee020c32a8ae10c76069c00d8ae90e2a0304236858b0f3607f436085cf070614dc2c18d2d0afe1eb462e83910e2238343d8403395d200cc33284cb04d62b92022c865039900ce08c8ae51a5a00cc56f8ae9060a011458f80c915ce31b42e080cb04fa39247638539011e0c4c6b68e871db2397c31d805918ba07dc16b82990fc2011c31d81f70a5a3502023c55f00ee020c32a8e0d10ca087c01f854b1bf2045c316404595d200cc4208a191c923b1c59e830f15be0a2404783131a5a2b941828d6d1d0e09f472f863b00b2317421b82f71bf2032c02381270ede1bfc13a810d00c2046c636851103ee261419f82990d62144c5738e0d00ba1f8425487010089011e57483051ada2b7c0478289086e37e46968c5d05ee032c1418237006639247638b3d06263a1c13e8e5f0c760164023810d00c231b428881f7130e261414c87e108a22b9c70680830e02195401f85ef0951011e69682f701962b7c0478ae9060a0a2421b8df9006628647248ec7167a0c3c1898ae51ada3a1c13e8e5f00b20e540788ae71c1a011c4368ae91082286456f8289011e201c011801b035208ac13b83b302521272023ccdf04620a6402e87e101061c0432a803f0a5a3502022c0830caa00fe7248e5f0abe11ec0ea4033812a286401980a3013a195a019ca19006602542538ae916a6210456f8289011e2b9430f88070046006c358809f01321f643f1839909ba1c840228227008e099c13a82770cd22c7c06180e702c600fc0cc8191037e0904197409f9432025425386b115ca201c32387e2812b2b94403886d10e6191c04a80d10fc5025657483051ada0c4c56f82891a8234b4572886d10e60bdc065855b0fc2383457382b3011e3a1c21b8df9046e0d1c04a819b0d62006204acd6d0626350469682f70196156c3f087011d8e09f472f8059034e1a8404f86c119e609bc1e386550a5a157c2c7848f0a9619cc0af403395d2210450c8ec7062634b456f82891a820acc047858915ca0c146b68e8704fa3b6472f863b00b2069c00d8e4915ce00cc1a281ff0ac60e841e0842718da1704065855b0fc208d41a380830caa02541a287210515025621b82691bf202d42ef80c10e2a19cc2a585eb0b2e31740fb403395be023c2c48ae504b2068401981510c8d00ce5728adf0512023c2c4825903422b9c1c28ae3013e00cc43685ee806705441898adf051235046968ae9060a2b9c047858904b20e14678820b0ab60acc6b687e1046a2b9400e81a100660d1c571809f0712158c72488410c3e201c743827d1db2397c02c801b05421ac44b681e50ace317404a81e71bf20f1c63685190436165c66f813481c7038c35c89ad026e0eca04fcadf013e02940d9812b028603fa150cae91082286456f8289011e1ac413a8095023619d214fc76102521b820eac58f0a9619cc0af41198022060457141178612006c56f811b022e131c74386730e2a030408c857d084a075425f408584b202140cb428b900e1fe213ecae902de09f404c809f051e2b92140c3ad105109fe00a80d3032d09be72f826e84fb09f450c82a884fb21cc132427b99e60f1a119c1390afd08a64bc83be844b085c2d681d5803a0e820e8c61f100a18f42ec83430b5a00741e040318ba2) (ReplayFast.packedGroup 6 0x58c30f83e1026201a4267843d100a009c15c8257058a097417580c70056017c01d804b033a024427a850d011e09cc303402782622b9430f8585122e05cc0b68835089d00960b0869f04ae012422785a50a66150c2eb81570b860fac12a850d022a0382011ca2d143e12843738ae0803f01a4572861f15ce0c6c2c08ae9002e201456f83c10092007c5728ae70b0210f456f876f06d6008c04584f080472ba4572861f15ce0c6c56f8581078201240348017100a05741a18293049e05540ab8917096a095c08085610bae16940688255035a0fe200fc01f15ce2b7c21a808a803f0d0c12781bb02e60c84171815502ae175c2d285330a86034412a845d112d005e574843d15ca2b9c30f8adf001e2b841c284f1063620142c08393145a005c0078ae109e20034069401781a609640fa83c10cd20d0c0ae8069049e06ec000886d00aa1f0c11f81ac802734b46a08ae51ada0852006cadf0026022a004c0d1163e0892002c58115be2b9c18d800d00c6048c1c4838715d2210400480c9084e079c00f8005124a0bec07c825f0cd601fc573831b00c6160456f800d15d2002421380c903ce21041c48387003e0c7c572400595be1604573831b001a018c1c48387001201fc5748841084e03240f3801f000a005c0cf8adf0b02109c18d80c903ce210450c80bb04462b9200fcae7084e0c6c26782e5143204241ab831900860da4043889b08ce27fc0bf401780fe2b9c18d8009084e018c1c3838915ce2b8c51c84cf05ca042418c804302fe0d6406f8ae0801300340318ae9108201fc57180051016005c50c809501e616045738e5f003e009402c80b300c63924706800d1bf235b403f8c6d0a1633c428b80271a5a0a643f087010fae152c01183ff046e14040418e870ce60db400b8b6912da0c6c3ee80af08fa31740bb80a715d224940b78ae515522b8c4058ae9070e048c00486c509d2191c0f381030f75029e2c78ed9047a127c7638248812b02ac0068a1900fe005c4b6806315d221041c38ae70636008c012801f0b02025426782e509c60d5c043846715ca058c00480a7075102ae0cf896d15d20e1c573831b0046009400f8581099e138c0848043025e2b944ff800903ce226a053c0db0421025657185d7101628e40b782630d6202f2013c00d143201fc571800500c6048c20c8ae9151e0b7400b896d10162104573831b0046009400f8581099e138c084829f025a010c08286ff033e1a7c29480d1018a146a00bc0f315be2b9c72f801f004a01640318e49004635b40068df900fe33c4636850b07fe08dc280808315d221040918e0d0fba2b8c7438005012a10645478c5d0af628640138ed91d8e04b432a8793033e127c0568cdf002e0a542a5858f0ce608f4124402782de009a050c20715c10256573831b087a01fc5718581099e0034031838714320b947068df91ada31b42858cf10a2e34b414c87e10e0203cc56f8e5f003e009402c8e4900460ffc11b850101062ba442087dd15ca350404a80090a5a3b6437480a1010e11e41ab842501560f0c57080cd03d50286571809515ca187c4058ae90246007c0028adf08de119c334850d09ea058c0ae8585122e030c050837f033e073c45e81490f8e26cc2058a8907550286571880b0169018e0068df901e6160456f8ae706363834011801f0fba01fc6788ae3016600140128d6d0742022c4b68c6d0a16145c1ff82370a02018c76c843d016e2ba4573831b087a01fc2c082e515be03cc04583a112da001416e80a1019e02845738adf01e6022c18d8581074225b403f8ae3000a029c30a834304f20b22067cae310162b9429082930c3e067c334844f0b4a1b8c1d440b79a5a2ba40fa82990cd21f840348ae51a821c0430f852d04de0d0c12785850af602aa05ac5a5075102ae56f8ae91cbe3a1c02c80b31ada3b1c32a8c5d093e06bc2c78e49091e1eb42a580b481432a3c56f8ae701e6022c16e884100c6133c21e831b0b020e844b6807f15c6029404e88b101422a3c3568a1907e50286172880b0046007c19f830b020a11bc1fc80d103c1018e03f8ae315be2b9c079808b063616041d0896d0129009e57182971016018c35885d9004e06c407e409595ca042c554861f05262ba445881f880c70a5c13c402795c6202c51c80bc801b009c2c080f3001a2b7c2078ae707f2033c18181f515d20094011824b0e360c6c1048ae4804f2b9c0798adf0e360094011824b063601fc5718581004e059426782e5038a0bfc57282510419009e1c38ae701e61604006847100fe2ba45718ae100c61aac3978ae715c6202c26780250046092c18d8581087a0b9414d81c5004e04bc21584a113fa04cc2b7406381e6160456f8ae71cbe007c01280591ada01fc38d8c6d0a1633c428b80631a5a0a643f08e491c1a3374570853f043e152c02e80831d0e19cc1b68ae307860c6c20780cf0d3e048c574880b00461f74002879300ca3b6424f8c5d1d8e084c119824880cb133429d406395ce03cc2c0800d00fe2b8c0318123012a0e1c2c0847080c7028403f8ae315ce03cc56f880b0b0200340318721004a008c125840f06360fe406885090fda2b8414883390586161c032861081432b9c0798adf0b02103c1fc80cf01422b92031c063012a0e1c2c08470812b2b8414381e3049901fe56f8ae715d2003c57083850636)))) (q (q (ReplayFast.packedGroup 6 0x48c18d843d099e2b7c27886e708e20a2437484a1145a12c437f8023146627f40d684c100f21d241aa4023945a160456f840b05c202fc016400595ca001c5548ed90b0210f4334801f03ea0e1c5738389004a3b1c56f80231d0e2ba41d68e491cbe35b400b8cf11a5a082c0028ae9004a16045728007087a19a40fa838715ce0e244208471100a004c1d98a97154e005c3f581530de2102c51989ff06aa086a002ccdf043a00bc1ce805d010619547068d410a5a11c46fc8005059a1f84380847b0a9619cc38a84a31432210440280130766048c54b8aa70fd6054c1f7858f00f6009c5728a3313fa27fc1aa80e30982146444d825706ca227c14e82fa804f102c170856d008602fc0ac83d704b20594124813b0479009656f8ae500463a1c402801307662b9c00b8ae9000e19a4554801f1c1a10f42c081f5003a048c6788d2d04160c6c2678ed9152e2a9c72483ad1cbe35040028d6d15c233741e1821d005e164416687b709f601743f0821f0106152c339836d004a37e4073857f0486128c0c48245090a00ec0f483c5004e00d4402802b100a35b43f5836702a61ed43b48711024a11dc2f887030c1e1454087803710e9009e66e8d2d1a8235b46368c5d01da03543b485f10162009a01dce491cbe2b7c57280231d0e2ba41d6858115c20f0c6a08ae7003e35b400b80070cd22aa47068cdd043a33c42c8802f004a37e4073857f1db2001469682cd0fc213ec10f854b0ce6090c105805d01060db42518189048a12143db843d03ea007418d83f7029631b462e80ed01aa1da4366833d1c4100d67068e2105961da4026846280571fec3f540278f96083a012cae9075a392472f8d6d002e33c400f8d2d04162b9457380070cd22aa466e821d15c20f0c2c8805d010600146a082cd0fc23834012802f09f6087c2a58adf00463a1c339836d0f6e160421e81f5003a0c6c3748123099e3b64207807503da0abc25f81d102ca00d431c80eb18ba03b409c857f0486128c0c48245090a009c63683ad1cbe35b46788d41043a0b343f0821f0a9619cc56f8203041e3b1c23b818d0749009e23782eb035602940f7402585da2b92009cae5000e2aa421e85810cd207d40918ae715d2058c35f804b05d6004c06f8259034206ac051828e80272b7c57280070f4a008c7438ae9075a392472f801719e2007c696852f1ada082c6a087a31ab2156c3f0823515ce19a45548347010610f40b1804b05d638342c081f502463b6454b8aa7100a2b8466e83c30026087c2a5867306da009401787b70e2204e42bf82430946062412284850fd61fec3f987b50ed237e40bd8195057900961768ae48047190417640039db21c5472f8e67075a15fc17982490006062200fcae5003e2b7c155858115ce0c6c1d0801d07ee048c011401f95ca2b9c0038b6b15d225b4213834305ba007c4588658803f2ba41028ae5000e2a5c553801f146627f411680f706aa0e5c1f68776803f2ba4573842705ba2b940038b6b12da0d0c2908759155210f43348017100a135c12b82bd05d6012c0b183b30a62211c32c4007803e00945708a1f15ca001c3628ae9002e2014091861f00d2143c30780c3004e13ac307814700ca0df418e89cd076d009e02886b1058e07e412b865d03610096003810b15d2005c5728adf0446010c0ac801f04b20694274814480472b9429084ba800f2b9c5748ae50c3e01a400f80070eb2008c1f0878b0f0e1e3c42f83f30d61001e00f83870712048c0348ae50c3e2b9c18d84cf0b0210f45748017100a2b7c01287210ede009c011802b03d2010414484fd0dfe128425888410a32226c01d8adf0822101421e8581147a27f40d68429061e2a24542825708620974303800701ad00ee01d812f10b610a2020c01f00560f3c74383c503d22b9c56f858115ca00943908027004635b400b8cf11a5a14bc6fc82370ede0e1c1c4812300d2187c76c831b099e392457483ad1cbe20146a0800515c233741e1821d05be0b3429687e108a2020c37f82d1106a383444d870118ba167423d8473005e1f2c219854b0e22039c339857f06da090c2518093048a12140de876918da01044fe840705d60d3418c804300d6166443440418c3e226c2ce80dd0c52095c17c81b910d20b14187831d00e2110201dc89b0b3a095c17c819f04ba0fc418781a7012e01bc0a7402b95ce007c56f858115ca00943908027004607ec3b78017003a0e1c1c4812306362ba40b089251242247c491803b15d224942c08ae706361a7c0348ae50c3e10f400b880515be13c427e86e9029601e437f84a102ba0c044208429000e05b412b895d005500ee570859502d22b845198a3d0da2061a015c5d70b4a10b2011c43d0b02008a013c01d081e05f408a4025803e2b9c2c0843d15d22b7c0128027081e07a4015803b00d22b9430f80410cc61ac40ab804880832b9440287e28077008c15c402b804a0e8c0b18ae50c3e0f84098801f02462b9c267843d15d20c6c402800515be095c0b982c504ba198c17580c70056027c02f804b04ee067427a850d0081009e18d8adf086a052a012c3a302c604c4572801f003a048c034861f15ce0c6c2678581087a2ba400b880515be009400f8ae7087a1604013806915ca21b424e402780462ba4573800515be103c00f8123064210440f4858115ca007418d86e90746) (ReplayFast.packedGroup 6 0x4c76c85770afa2ba41d68e5f0e3631b42e080111a5a032c743801b1ada001c14c87e1001e35b40088d2d000601845738adf000a1c6c63685c101960a643f08309081e0fec0098ed908422ba41d68e5f1d0e006c706805d0106005400c800300c22b9c56f80050e36054400b8cf315c631746b683b11a81006610f82810ce60db40608ec70e29003e5708289001e0a242108ee91dd61f741a8847f090204740db400f886e003c56f808915c20a24002803d00062b9c00d84db070a034c0238197062e0cc4194836f0282067402781c2801f383402e8ec7010619541f780c1043e003c38a40159dd23bac3ee835108fe1204142811d0369001e56f8ae7000a0c24030871b0c3e103c5a983fb12da31b428584c3039633cc66e8cdf06860e140698007088e1572009c00304f9002e5738adf000a0184207871b07f231b42e080111a5a032c6b6801505321f84005800300c22b9c56f8005081e2ba438d80111a5a31b46b68ae500323174573806115be001420783f900261c6c0088d6d002a31b40338c831902048434385968033028401e828901d20fbc5718151066d002e706800304fa3b640308ae715be0014574871b075a397c7248c6d0b82004469680cb00160d8c7438d6d03b201dc432821f01060a04117867306da3b1c001827d1db200145738adf081e018425f8ae90612064c38d869f0dd20eb472f8e49002231b400d8d6d0e2a008c0138021018216f47748eeb0fba0bac62e847f09020d8401c80eb0ad200a41a8840d069e337426d84c480270e1c1c48ae700262b7a00ac387071201845738adf000a1c6c636850b03963374009c0d30a550046001801103022b8a007c2810ce500167068d6d001e05d457180111a5a004c14c87e11d8e3924572800f15c600446968d6d1bf2060c11b8ae9075a397c0308e8708a21c040418655004e02bc2b580050abe09ec2968d40802733cc1e3400f802a026404e809b001e0b4400c400f8006004c519827d001e2b9451e8ae9004a25744ad81131c9235b46fc8d4105ee023411b8e0d100a19a41d68e5f15ce0184743801f07ea16e43f08701068e020c01587d70a9619cc1b6802d0abe163c0af402d9a822b942968d2d0a9e076a015c00315d2256c4ae8ae515ce006c40b80810381009600a887315d205c41c080199c92397c57483ad1ada37e46a082f7011a08dc66f823107ea16e43f08347010638343808ae515ce018474387591a5a14b423d854b0ce60db400c401f88c21c641d140158006003c572866902a20a9431c80690335004e001801500250066724800315d20eb472f827d1bf22b9c0308e871ada3b1c01f8477004d00560018ae5002a02644c380f0802b000c50c8a0a802728641de89871065003e6b68df90026002c11b80190fc21144763800e80170a0c0058d2c801f003c1188cdf0049003e5748e5f075a38346fc8d6d00321f84380801f1c92018474380830caa009c00a800f1a5a11dc2af852d1a81009e001827d1db22b9c0308e87003617e40f84015800609f476c8e5f15d20eb47248021002a000c0a88c6d0046009c00b8ae4804f35b466f818118ba08e40c24015800635b40128ae119be060400a8cdf0461005669684fb005e2b9c2138adf019215dc2be8d6d19e21adc26d838501a6015c00a827f010a022407d8d4101de01cc1e8855f01ca0b2a010c00300c23a1c00d802106ee17dc0e440258006054400b8ae48047000c13e8ed915ce0184743801b03e62b7a003c0070549007e7068df91ada00643f0870115d20eb472f80611d0e062c32a801f000b37e42c78e5f000609f476c80611d0e392416d8621000609f476c8ae700c23a1c06080051dd23bac2c58583090208f200fc0031cbe09f476c8df915ce0184743801b015e162c40b80448033004c00f801315ca00642f885c6803331745748a1915ce2b7c00c84610462137c1c280d319be1e4c0fb828918da032400a827f010a068c04480fb066e21b41ca401f824a156c6a0401980060a640c08d2c802f0cdc003801880270bdc29280cb0b3633c2007cae700c2086420c80d9024607d2006c46f00da04441ab40078c7a18e40f7400589460e0c0fe4003800a2b8c0018b3d15d22b7c21e8ae7001e014a001cae71c1a00145718ae9001e2b8426a858106a60c6c21e84ad0962004476384f11d0e2b7c1d68e491cbe35b40c180071bf208dc0ba81df0b721f8422880830caa34b46a0852d019a0e140eb8cdf19e62b94380847b0a9619cc001800f15c2034a001c00d04b231b40b383a10772187c1e08857084a108429a80490f6e13ec0e981390afe0c9c236800312f2270c330400795d200145718ae70622160456f800f01522b8409f850709e20e1412d400595ca001c554843d0b0219a400f81f515ce2b7c00287211a82005c57481231c1a1dbc3cf8d5909f20c3c4028aa7152e0074009876d0a72008c1d68e491cbe33c4696852f1ada082c2ad87e1046a0d1c0418ec719ba087457083c30b2214b42af821f0a9608ec0128251081e3b6418d84730e2204e412387150946009c4a9807d07a9009e74386e9055e12fc1d28107080100961d68e5f1ada33c4696820b0ab61f847248cdd043a2b841e185910a5a157c10f854b1d8e3b646fc884108e600bc38880e7048e1c5425180031d0e254c0a68544804716040fd83870712)) (q (ReplayFast.packedGroup 3 0x9b40e18043042d0036136800d09e600c2007c007003a0344571839f0eda1dbc37f8d6d000601845738adf000a1c6c6368cdf039617040088d2d01960174706800715c608a406c8cf105321f842968ec71c920c24743801b15d21f6426e8c5d06ea087c43281c7006607d432a83dd001a0b9472f828103ba0eb4011867304c213240af400b9a82000c0308ae715be001438d8c5d1d8e392463685c1002234b40658e8715d235b413e8151002e38345718cf30762130c72f83ad053201743f08083043e219432a8281004e008c339847706f2063c428815e800f39240058ae500062b9c002830915be103c0308b5307f6) (q (ReplayFast.packedGroup 2 0x16a002c0010b4d000e332800195ca001c0008721051500066a0800b15c2003c009800f00062b84003827d000a0044206800300c22b9c56f880701a20c2400d80d90826136c069850700020b9c40086470172002410b857d0019004e0018ae7000a2b7c1848807000e03443ec84dd01a6141c18b82e70652) (ReplayFast.packedGroup 0 0x15d22b9400180050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082000806000080004009000000000000090085000000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082000806000080004009000000000000090085000000460000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082000806000080004009000000000000090085000000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 84, 86, 91, 100, 103, 156, 159, 170, 187, 205, 206, 215, 229, 235, 250] 0x400082000806000080004009000000000000090085000000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j17.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
