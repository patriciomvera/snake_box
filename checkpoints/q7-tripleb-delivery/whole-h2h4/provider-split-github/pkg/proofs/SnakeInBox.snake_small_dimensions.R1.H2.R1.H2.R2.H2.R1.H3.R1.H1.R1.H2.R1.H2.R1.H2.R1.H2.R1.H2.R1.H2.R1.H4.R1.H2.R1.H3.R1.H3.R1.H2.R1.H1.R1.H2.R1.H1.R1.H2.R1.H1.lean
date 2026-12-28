import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be33c4784f)) (.fork (leaf 0x1da1b43284d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1101a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d2394628a5)) (.fork (leaf 0x10f18d) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da3ac728e3)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b235c6a859)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62744d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x122814)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee1d439853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x4f01e)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc0d7a2f2)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14e29451883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xdedb624c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xde19c2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x16224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb7d68236)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1e22c456831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x124898)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc4782f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc7d8830e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d639c728e3)) (.fork (leaf 0x1922a444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622bc568ab)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4768b1)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x128820)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a452889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ca31452865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x11a804)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b235464859)) (.fork (leaf 0x1021e43a869) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc48831) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123896)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc4581300)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee35c5b897)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x102169) (leaf 0xe0dba372)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x10a16f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee39c71867)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbcd722e2)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x102a03) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xba16c2a853)) (.fork (leaf 0x16a2cc51833) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x10f1ed)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdbdb024a)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x103175) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe619431823) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1da39471865)) (.fork (leaf 0x19626c45883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee39c6b8c7)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14785e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc8250)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x10613d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e2444788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b899)) (.fork (leaf 0x10c177) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c244)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea35462855)) (.fork (leaf 0xee1cc31853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5b036)) (.fork (leaf 0x15a2944682d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc2d7e23c)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1de33c5788f)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1662ac51883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xdfdb836e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae35469893)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1d62ec568ab) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb9d6c236)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b634c6585b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2d459833) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3ac5686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xd95ab248)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ea1d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1322240c809)) (.fork (leaf 0x15e29c4782f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63bc768eb)) (.fork (leaf 0x114197) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc9d8c240)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d6394718a3)) (.fork (leaf 0x13623c45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1722dc5a8b3)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe65c5388)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11318f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb5d64234)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c456891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422744681d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd5da4246)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c69897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2644b893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc658523e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023846e8d1)) (.fork (leaf 0x15224444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3945a8a5)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x114a27)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xe2dbe37a)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 14 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021c434851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16626c49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11d88a)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021f42e83d) (leaf 0x134838))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1cc32863)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844e821) (leaf 0x145683504))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcdd94242)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15a2744688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1b235c6a8d3)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xe95cb252)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15229c52889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239452865)) (.fork (leaf 0x11518d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x106a0b) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd0d9a244)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xea1cc31833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x5702e)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11e80c)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac738af)) (.fork (leaf 0x15629c51883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xdf5b736c)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1161fb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c71867)) (.fork (leaf 0x14224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb8d6a236)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd85a9248)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee35c698c7)) (.fork (leaf 0xea1cc32855) (leaf 0x130830))) (.fork (.fork (leaf 0xb214424809) (leaf 0x18620c21803)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x10e1e9)) (.fork (leaf 0x110197) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x120810)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623445883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2ec578ab)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1131a5) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xe5dc4250)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3382f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d22c454889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xb4d62234)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b23544c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b414))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822c4568a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2844e88d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xd4da2246)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744a815) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11f80e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x116a2b)) (.fork (leaf 0x18628c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x17a2d4568a5)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe25bd24e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635c69853)) (.fork (leaf 0x1021c437851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee39c53867)) (.fork (leaf 0x13625c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbdd742e6)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021f43a85d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762dc59893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1131ed)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xdc5b124a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21dc39837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1722644a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x121892)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de3ac678cb)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x129822)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622a452889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da39462865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xb2d5e2ba)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x132834))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c457831) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e89b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd2d9e33a)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe618c29833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x6a054)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ba3544e895)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac678af)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe05b9370)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x10116f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1762bc558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239c53867)) (.fork (leaf 0x1a228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbbd702de)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1822844e899) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12581a)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d432855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d639c718a3)) (.fork (leaf 0x19623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1be35c678c7)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe6dc638a)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x15e2b45588b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12223c46889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb6d66234)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e22c456891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13a2544681d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd65a5348)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc5388f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc758723e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x202384688a1)) (.fork (leaf 0x15226444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1de39c578a7)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ca2d452825) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe3dc037e)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61dc3a873) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbfd782ee)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc35863)) (.fork (leaf 0x1141b3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23bc758af)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdd5b324a)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd219431845) (leaf 0xced96242)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15a2744680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xea5cd252)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1131a7) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239462865)) (.fork (leaf 0x11218d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1c23646b899)) (.fork (leaf 0x104177) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56831) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1762744d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xea19422825) (leaf 0x122894)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235462855)) (.fork (leaf 0xf61d439833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x5602c)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2644a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc157b2f4)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021fc3785f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c629451883) (leaf 0x144858))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xdf5b724c)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10e1d1)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x110a1f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d239c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb8569236)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6585b)) (.fork (leaf 0xf61cc3585b) (leaf 0x133836))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xd7da8248)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1d439855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14620c11803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x10d197) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc8589310)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da3ac568ab)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023c4748d1)) (.fork (leaf 0x1111a5) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1288a0)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10d18f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb4561234)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43a839) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744a88d) (leaf 0x141852))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd45a1246)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10915f) (leaf 0xc4d82302)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c6785f)) (.fork (leaf 0x18624c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2ec4e89b)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x105169) (leaf 0x12789e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c437869) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce38c53867)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbd5732e4)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x104a07) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1121ed)) (.fork (leaf 0x1822844e891) (leaf 0x143856))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdbdb035e)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1422644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x121812)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1962ac45883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1be36c678cb)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe7dc838e)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3582f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10813d) (leaf 0x112a23)) (.fork (leaf 0x1d22a453889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da394628a5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb255d2b8)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43b875) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c457891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd259d338)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc29833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x6604c)) (.fork (leaf 0x1da2b45282d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x12622c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17a2d44e895)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc758af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe05b924c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae35469853)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c63867)) (.fork (leaf 0x16228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba56d236)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f636c6985b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3945686d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xd9dac248)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3b47586b)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xca58d240)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d639c718c3)) (.fork (leaf 0x15623c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3946a8c5)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe6dc6250)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11518f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb6565234)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xd5da4346)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc6d8623e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023846e8a1)) (.fork (leaf 0x19224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc578a7)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2b452825) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xe35bf24e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x85)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbf57723a)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xee1cc33863)) (.fork (leaf 0x10f1b3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdcdb2362)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x131832))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc568a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xce595242)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1da3a472865)) (.fork (leaf 0x15a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba36c6a8d3)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xe9dcc252)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc35867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622a453889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15e2444788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb155b2b4)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c64859)) (.fork (leaf 0x10a177) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd159b244)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3746a855)) (.fork (leaf 0xea1cc29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5a034)) (.fork (leaf 0x1da2b45288d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11e88c)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2b44e88d)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16629c51883) (leaf 0x148689288))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xdfdb824c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1762b45588b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb956b236)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde14427847) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xd8daa248)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be35c63897)) (.fork (leaf 0x1ea1d439865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1101e9)) (.fork (leaf 0x111197) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x120890)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d6394718c3)) (.fork (leaf 0x19623445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63ac5d8ab)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1161a5) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5250)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11218f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb5563234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b454831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd55a3246)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11f88e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023846f8d9)) (.fork (leaf 0x13224444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x106151) (leaf 0x1da394568a5)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xe2dbe24e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 10 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1021c437831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023e460881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11d80a)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021f43a83d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x20238440861)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1161ed)) (.fork (leaf 0x14227448821) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xdc5b1360)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39867) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde13c1780f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1722844c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcd593242)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1da3a4728c5)) (.fork (leaf 0x13a2444688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63ac6d8cb)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1298a2)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722a452889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da39452865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x139842))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb355f2bc)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e43b859) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c457891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d632c5586b)) (.fork (leaf 0x1422744d81d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123816)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x72064)) (.fork (leaf 0x1da2b44682d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3545a895)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xe0dba24c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0x108a0f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d62bc558a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbc5712e0)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762d459833) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10e1ed)) (.fork (leaf 0x1c22844e899) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdb5af24a)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d639c71863)) (.fork (leaf 0x15626c45883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1de39c678c7)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xe75c738c)) (leaf 0x1de344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11b806)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x124818)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c63897)) (.fork (leaf 0xf21d439855) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x109147) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5382f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc758730c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19226444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee39c5b8a7)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023c4768d1)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xe45c124e)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ba3646a855)) (.fork (leaf 0xee1d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x87)) (.fork (leaf 0x1da2b45582d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc05792f0)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110619268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc678af)) (.fork (leaf 0x1101a1) (leaf 0x146685286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12681c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc33837) (leaf 0x105603262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1762744d893) (leaf 0x140850))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xcf597242)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3a472865)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1d239c728e3)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x10d1a7) (leaf 0x1488e0))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xeadce252)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bc4438449390fa27dc4364187830e2912248c80715de202a247c1b9028e07aa246c373091711ec2274489918e233452e448190f61202243c3330632121617282e704fd120e21c8851090321fc142447f88f611c604581c688df291433b8add0ce111ae06880d3050511a64fa8456889b252448b444b904e20a4140444383a22a1c0e6443d869a21ec43a4439949a2134130885085b30b7416c827e85c30b8c170827e886f0afc1628282886b3ab475e43298652346a219c3291a3110be1948d16885b0ca468a42bd857a30b2215c2bd185510a615e8c2888470af46134417857a309217ac2f5183d0ff617a8c1c87c70bd460d43e185ea30621eec2f5182d0c061808c0087b70c045ff43d386022ff21e8c30117f50f3e1808bf8878f002c5f8431186222ea21e2c311174d0ed61888ba487670c445d142f385e62e22183c30716f10eae1838b7686130c245b542d586122da2164cb5b05920b545a643a985922d221cfca3b0f4d0e6e51d85e086ff28ec2ef437d947e15821b6ca3f0a210d7651d84fe84bb28f412e425384a61e8c527435b8f8224da1acc32b06310d5e5228677159219d21a9c5ed0ce90d4633d85d30cb10ce600387590e3a1e1219bc2890a9620bc29f432d81922902194cd0f0002344218fcc030bb630120c1c183148905660ac865a804f0a6401382a0862b290c32c8ac70cad0c4e5c08b8306171554523430197ea0a2c5fb42f598263054087c5f9148a043a16bcc0315023012166cc2f186204de09b81431486188452242bd98420a3c61142b597c62f8453e8bbe8017002c5e98bde80170c4c18a831117560c3c5ce830b171a0c1c5bf8301057a0b3416b82f5056a002c75d8eb9161d002e0058b1c856b0ad459542f585ea2cd216bc2d716850b361668b52857b0af45b1430186022dc218acbad17790c4e188830f05e62f3c5e88bbf175a2ee45d48b9b17122e0453c8b8285930b2459b828716710b261648b3a86232e7c1468ba0861f0bcc1858b8a85e70c3c18882f305aa0b245ae8b5f16ae2d2c5a68b471676039c59c431186122db2187c30716f50c2e185830906022dba185c30716f90c265b2800316cd0c1e5b9828916e90c0615e82f316c10af616682bd16a10b3616b82cd16810b5e17a82d716650bd617a83011d723adc586430180162c6a17ac2b516510bce15e82d5169d0af616682bd167d0b3616b82cd16610b5e16b82f31d6e3ad458542f380162c6216bc2b5164d0b5615e82c916790af616682bd165d0b3616682d51d6a3acc58442d580162c5a166c2b516490b2615e8b2d05920b347588eaf16090b360058b1285930ad459042bd857a0b247598eb1160d0b260058b14857b2c8c15aca3d163d002e51c8b1080130024562800a85670024561800a854f0024560800a854b002455f800a852b002455b800a800f002454f800a800b00145368006851f00145358006851b00145348006800700145338006800300045328002851700045318002851300045308002850f000452f8002850b28fc51d8a58850728f451c8a56850328ec51f8a5484ff28e451e8a5284fb28c4005427b945e002a13cca27001509de4f2800a84eb278c005427393c2002a138c9df001509be4ee800a84db237400542698fae001a133c7d5000d09963e9800684c71f4400342618f9e001a12dc7cd000d09663e5800684af1f2400342558f8e001a126c7c5000d090e3ca800284831e4c001423d8f22000a11dc78d000508e63c58002846f1e2400142358f0e000a119c783001508c63c0800a845f1dfc005422d8ef6002a115c779001508863bb800a842f185c003420f8c2a001a105c613000d08263088006840f183c00342058c1a001a0fac60b000d07a6304800683cb181c00341e38c0a001a0f0c5c7000506f62e280028343170c001417d8b82000a0bdc57b000d05e62bc800682e715dc003416f8aea001a0b6c571000d05ae2b7800682cf15b4003415f8a7a000a0a9c53b0005053e29c8002829b14dc00141238a6a000a090c5330005047e2978006823b14b4003411b8a56001a08cc529000d045e2938006822b149400341138a46001a088c521000d041628f800681fb147400340fb89e2000a07cc4ed000503de275800281d3139c00140e789c6000a072c00709c2001206ac00709be0012063c00709ba0012060c00709b6001205ec00709b2001205dc00709ae001205cc00309aa000205bc00309a6000205ac00309a20002057c003099e0002053c003099a0002052c00309960002051c4c3001102862608008813f12fc004409d896e002204dc493001102662488008812f122c0044095886a0022049c433001102461ae8008811f0d6c004408584ce0012041c26500090206131800480ff08ec000407d8462002203dc22f001101e6091800480ef047c0024071823a0012036c119000901ae08b800480d303a4000406781ce0002032c0e50001018e051800480c30284002405f813e001202ec09d0009016e04c800480b3025c002404180d6000201fc063000900a60308004804f017c002402580ba0012011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xace15984ba8f1b214c526478b909e29321bec08d06f917f60878a3f0bf91e26000823e8f0f21445264531800614c214ac29511bd0e1e1c38a4e8f070a2c07542fb85f629321afc29506bd0be617c8a4c8c330a3c30c4781851201ba3bfc287005509ae002826a871f0e3c5274385870a293a3bec38b149d0e261c48a4e871b0e34527443b854a10ea0c2c185148905a60b48a4282c7058c521416582ca290a2e5c28b0b951dee48d8a4e8caf195c52146518ca2290a32cc6591485194e3298a428ef324745274777856628aa004c00914691dc63648a468993244c52740c5818a2902228c45114a10f4e144853e876b0024264430987a60ed45f582b517da2f4c5eb8bc3175a0c221dacbd307691d6e10d81f682c3058452147558ea2154c2d24753948a040c0c8818c8d0731943418c668e9b002426440cb819629021a9ca450cf60d4a398ca4508de165433f82848d3b1a745ac43b5876a2f6a233c4671d011cbe2338e7e86270c4c5c2463f8c7e2e4a396c9b913311c7e01b803f05351c5e52385510e2919be3378a448e2b291c38786cc8e0f39744e38e5e858f35fc1638d808e0b32e43898cba8e07291c38685d30da11c066e188811b891bfe11a85548dfb0a64040829a8deb1a440d482850de3001414146e999ea088c67946e7998e332465c8cbb195a2a6c6524067854229bc14e406580ce01940c1405780ae2902372c9a50bf5062e0c58a448dbf27342b689908d8f21f443c8a5c8d6320ac245c48b14a10ef6527824b077a0e2a354c41d02560f9a312c6250c560a02111c22314811a860fe81ec89eb07f40f681bb837606e413f43c7948a17dc297430f8c7218ec1404301949e0da41f7838685eb0a1c27a42f38c6a18bc14042d7948e1b4456c86cc857b1744364400b85ae1a8415e82f5060e3044180800b175a0bcc5da83c7056a2f1a005c3c7056a0c3c5e58bdd00162fca350c2cd18750b5e6278c4d0d4230f416b8c3e8d430c1c60683fd08560f6e1668c38860f0f6c35083b517ba0c1c1878bcc8d432fbc1da8bd317b50ed61838bc9175a0c261648bb0860f0b241798bb685930ed435086a9060e0c2434e82c88d530c4c5c346a18c7e2e5234eca4116aa015c5ab46999a02001c68146959a76001469e4687948237c41a68df28cef1a1c33b8a4f1ca626ac72a46879486394c2028e548cef394c2008e5488cf294473e84671cf50f1674e82b31d3d0c4675280091d4d0c3e1798bbb062218fc1878b9885e70f1433b831305e519de31f8b968cab34b43e18d2e8c8b1764364463f971e02345c8462197c22f8c30bc5b70b620a1230acd791b1636346bf8d811ae62abc6b5461389f21682308c2850c1f0a34141460d89f6196a305c5ed0ce5182623384588bff00042ff46079022177a302c9bb1342265a2ffc247047d17ee4cc8af5132517e62a686d28bcf1b3c52345e192b6250228ec335065614742d243c39c6e0f0c71c45df902e0a122e4c9a5132d171e19985b48b8b043c04686fb038d170e2b688028b83126c14045b58fbe0c6208fca450ce2165408f82848b3b293c48c8aeb1235166e4258a4c8b331b1c52341ab8356296a2caca450a5e0794338459385a60b2c141458f806e0b4c14d458d997232ec3938a4688cf119c2bc8a4e88ab1154528457d91ce23a4140457b8caa290a2bcc9f3148d15de1a4831a8aeb0a840138a4f071e0e1c042807705050fce1f583f314b515ce3e088748ae30ccc19a85a68adf06b40a3821b03d515b63ee87e30501015e2878057148915ae1de83bf0505158e1bd837904fd1586526885115d6214a2afc4370535155e0f681f7153a1d2a2aac84d1499150e48a8a4e894721d4251886a8a7b2744297453b8b6616d452e45399296251c4a28949050a16b42d78a5c8a6f38dc4a68e388a6b224444a82848a671a2c52e452f8cda2912296ca4f077e03cc1c5452b949a10e44268253073d14a610f812703dd149e2dc85bb14b914962a485a08a471a7434c8a5c83132a0c0c44521929e255452e451f91da23ac140451d8a9e2932288cc6b190103360668a408a0b215452644ff90ea2b4443942378f7608dc43944f38792296a278ca45031a2a140c344ad92762bbc49f41bd837a12b2067ca41043e033a277c5f3126d13b673382a51cd113ae54a81ec89d3290410d80ce894705b425144e7843212ba272ce371c72256c4ae828489c7290411280ce89c3033c52044df86c6293a064ca4114f6032226ec31b15620c5a26dc61f132d02360468a4089b336746d744d79bfa0a546ff44cb9d0e132a26aca41043e0322269c48110dd13461b9844e899f2acc22b44cd86d2114211cc7bd047224f2153c2a71d21132e1538e8e8487251c4a28a5c8343090c0d044c794861d5c3148a430caa081432944c58baa0a12261c7b510e5130635585ca897f27344ca44bd8c361d9c25cc67d0ce912de33e868114b912d671b83c11c7112ce4068ac910150a9e74582a71d19054e0a982808963232c43944af836207aa256c17d0ca506360c68a4489571d7452344a982e6081c14244a782f20a12252ca430ca62b8432841a183420a02251c2690509120e2418a4c88a7114c52844a1949e0e1c1c78077077a0a0a24fca45021a10540c1449d8d2a1a64240449b948a17cc33644998516173c31285ca892f1efc435449590e6) (ReplayFast.packedGroup 6 0x273440449098a16273440349038a960f4a47fc16d0cd923f62e9877091f7120414287b510e923ce2a383d291e307ac54581f0881310241f348df8aa61d742d046a18c3e18dc3508a4291bb07ec10681f091b7293414284810aa21e3246cc47514b5235e520821f01952356520821b018911b64fa846d149922e63b8816f0bcd206640e881914b9094612982511499090e45c88bf0485177e2ef87210e4a23522efc71d0e4a1c9c39085df14b9235640d8284919f274c20e88028f3f1e7c2a248c787ea00e414c48b783962a0c0e648b1850218b417a48af93920022318c1b10af105a63a7861b0e95058e521816314fe05a2316c6310c5a0a02456c13104fd22a61b2888b09f60e2a3d7c79b0f5e1e42451c6270c460a02450c29b15460a7a44fc5d7050922663bd82630a85225647188e5050122463a786290e95223e52685510d9a05ec3c3488d835a03aa445c94912960a120c4ca450312061a444c629134a2672113c213044e296a443c02f02521dfa442c795110706dc0da827e90cb00cc4294863848e09fc0778371036a217e083878290ab0ddc1ba827e832b06440ca828290a7093c1ff82988af308640fe812703ed11b62bc846d149d00de5218037032a0592372c6290dc9214601881450efd09063dd8790847708ec1208936909f36846d3484d9c3238a2216ce0d1bd210b2425cdc71bad211e6d28db49087360c6cb48239ab635ba1f0cd5b1ae90eae1d583e08f8b32fc66947ad997e33623d4cc9319511dce6498cae87bb0f7464046e998863172166c2cd18ad1a766218c568d331a543b98cd48d2b18443748cc08c23105c34e8caa882f105c34c8c94882f0f7434a8c8287bb0f3c20b8c6c879f0b341ee8c58859b0f3c1668c4480570a1c027802a80df0a2403a81af00dd0b4e1698815103e0b2c30846f58d12069437a44c18c5a239414585f30ba213023d3c8d50f59146e46a851a8bcb27642f2460393b2180a28cc9d90a311e5e4ec89b48bc7282c2f145679416159a395ca230e55180651186008b7f288c2df45659446159228aca230a2919de5108964886b28843d443559442208a12fc35504bd0b2616487c486270b245eb83130cee2fa21e7c2c9079e10d45ec44678f2e119a276c4ed0f4d20fe3cb87a6907338d472248379c663912417ce351c8520b67198e42902f384c712480b9c26388a3fbcde108651fd66e08dd28fe736fc6e947ed9b8237423f5cdbf1ba11f966ce8db08fb3367c6d747d79af6363a3eacd7d1b1d1f4e6be8d908fa310a46b3432999be0ca23e7cce106511f3665b8cca8f9732dc66647c999163282005c00b18f11f1e0058c768f8b2f5c1e742c98f8a0b245d947c5975e2f12188ce95062110ae749831087fb3a5474c43db9d263a62183c30718c10ea61838c5e80170c1c0058c6286130ea462343078f8a0f6c21583fd06120c1c60747c58752312a3e1c3a918910c4674b8310854f3a2415344679cf2119a3d3ce7708cd1cbe73a872e8f4b39cc39744ed9ca213b23cbce4f09d9195672686548d0f392c32a463f9c9218fa219cdef086510be6f6842e89af37ac26b86871bed135e26b8e02885334ac21444239a52108a1f1cd2707c50f8669183e0865333c419443d199de0f421d9cced07650eae67483aa8ee732f4374cca70d3b324434ccc7f0d2b31a420bcc5507bb0b3462043cf97ce0c4a166c677059a105c1ee8c0717ca0f3a166c2cd186519de5ea8435975e2f0216acb4705a90f165a282d4862310d418883c51d450c461888eaa886b10d433b83c51d4119de1888ea889db13b473286771cb513b62768e6e8cab195473186771cb119562768e6c8c7f18fc73086771cad18fe2768e6a886710cc3438dfa8867135c703442f885e1a1c6fc442f89ae3812216c42d0d0e37d2216c4d71c0110a6214842d0caa34e2216c6951a8d10a66a48d548847108c21486551a6d10a634a8d44884735246a943e387c6108c32a8d3488471a546a143e39a9235421f0c3e107c6195469943e38d2a35021f0cd491a9d0ca619483e10dd233fa1f0c6991a190f4621983d10dd233f21e8c6991a150ece21783b30dd233ea1d9c6991a110eae21683ab0dd233e21d5c6991a0d0ea61d484290612302c1f143a9859a30da189c31308460f841e88c0886270b3461a42d5876618fc18983ab05aa0ea434e45dd8bba291a069c02501a600a406f829b066a1692299c87d10f214cc240466d88fa15ca075c28b027a041c07545e18f6e17822a2c0010fb61ef43cb453f8512151429f460b948a19ec305434d8cda0d34520466d912e0c721b3c28b06ce03bc075451d8666147229eca430cfe183229dc289011601ba287c04d148a143c29e4539835a086c0a381f686cb25144a3853b0a7108fe000824706ca08fa028c04d148a01444e6866c8da30a2c09d810901d514962bf85248d9f26844dc899686a30d44521448d84461dca227ca51140a06dc2274457891a294219bc5890d5a0cda1c5c5a3159a16a2042ca470da22b3c3674081949e0204042838a837b294422b40cd837a290a064c0c9019912f625e8a448ce319c452247a388ae29423cac44f14a1116622c8a508d9b1b3452346cb8d96291a3c9c6d1148d1e1600387848ce719cc52246758cea291232dc65b14850bde17b8a4c8f2300043cb478f922e293a25dc0050fb1))) (q (q (ReplayFast.packedGroup 6 0x2c1e1e783dd0a22278c628430386061c045264b05917a293253aca41019629d42704af591c2270c4444a8b9b92135e5458dd909ad2bbe06e8a4095d7290402a84d4958f169456385a692d319fc4b446b38d6a1acc1404ae9841e0a12291c52305090c0e6e183031b892b965f18be101ba2902570cd7f05a2360256ec57d0f3a1e42557cd811afe0b3a425cd7f155e36021e2c84b07892b662c585890a3d2b5e31c88ed13212b5645e88b488db11b452346a78d4e15744794ad19482086c065435b93860d6a564c5810a8e1a9c5644acf825e04cc13f4acd8896240a565cae90b31020e0418282939732b46614921950e2482337ca450bda27443378ae50ce526f6523875d0e0520ce4de89cb0d8d20c6418883305012b26419855d07a52b0e0a4800d00622b0a562c0a901561bf42354ac38efe09fa30ec50d0c3a2b0627c82f489e738dc71c83c309e52a8665c8a6d1975176e14e8aa10535157e1f7855e81eb03d42ed8a42957f0f2c141895b15391c7e37e871f05052af66e68e3f1bba38bc2178ab7950e387a55ac54f05092ac6046886a955b02344374aab948e03bc0788a430e9e1dc2554c8cb10d52a7e54f8a4e9277250456e893a954f174c1424aa58ea2154c2d04a9f8f1e2b5c3bc4a9d80060a1254cc1e90ce52a56527824f0ae929ee3df8790947b073c53d81ca945f234c43a49fb919615ca4afc95f097517763dc886e847b08940c141539486059407ac0f50bba293a07dc0fb047a054a1f4cd6b1b12355c41141a987d210220d2cc6518ce06940d482829233290c2ec89a50ca51336528846509991fde14782848e0f2934282878a863f0c7c38389fa863f293c3838e31107228f448c4309863e314c5228a43187e278c1848c5b18dd1f0e383891888cf1c1c233442d945e1fda1e2c3c5145e10b231fc7070c7d135e51784d68d2b0c7c3e143ab93020eaa1f1c98107c50b5618f82d50d2a3362211c98108451f464c087d087530c7c1d44a8f863e0c22183c31f060d184618f82d50c210b3616a831f05991a6618f82d50d312a3616a831f0d2a334a1eec31f05aa0f721e7c31f05aa0f3a15ac31f05aa0ad220bc31f05aa105c65747c980161f2241fc707107d13b638384ec8cab1c1c32a46878e0e1a1a40bc3c5102d202e1e2880a885f28bc2174433945e378c2194a8b878a383a543c3c51c212a0e2bf858305012a06085878294ff04ec09f827e94fb04340e74a79828e052413f4a738dce323464b4a6f933e268c52e4a61948614f427d867f14c129b63928721050929ae52386a30e1e0b5a534c28511161edc49e4a67948607f409a816094cb230c3bb4a639486196c530cad70af5297e0c28a8f031929666bf82d31b01295e01888a094ab156c4374a53948a27344c6890c9497291c2a887230b31292610c81f2947f21fc0b38870947b14dc71f4a3b948613e43ae86529473086c0f84a3785aa0c7c1e7851107ba1a0c6294a3585820b0c52d4a33919622d2516c2a70f4a132c5164a2b8f3a150a3e3c8d311961372005c31f0f8e28cc6288a311456002a519c3a9001528c64f18c3c878b38244778e0a863f300c1e28c03180a28c418f8a46946303d452143c5949e177460242d594620b5427e83c49463290c1e2803d05a928be6f3833f1bc928b674d831094570c241834a29826a104c1f349b58d0630fa101c203136a1dc2130c25504ca21ca0cfc261049a21ca025c661033e012c278425984b224fa513c32f064524ae4958a4494470a0428f85f5093128864e68802943b290c14086250b9e2552017c02f0efd168e56585a284a7293412985530aa9141656685049423099412d878a808b00b4022877e941f10541f345e7948e1c342eb85e691fb1f044a142078ee2081c36648c5948e1d7447e433f867e23145264a0d80661dfa505c11d0232167a12cc259126d116e22e845a9413291433d85eb06ad281e23d845a80df022c0374975843225d24b4c67b050905b6435896910ea05b414249ff843602340e349fb9c6220e448c89f99c7e390425a8e271c5527d63cc879093e731940cf8c6693db31bc63886cb8d06314c34e4313948e1d6438580848593291c3658ad50d990ad616482b5062527ae13a8a5c936b07f44da8a4693cf357c6b949e598ca1a5c63349e398ca066463349e1823615ea4efca450bda24fc107867493bb082c32c49b99c3638aa499c9b91489195e499865693b70f6c21549b7948a0f1c2fb89b693b3323c64b49d782d60a1229acdc30a6a37120b7c17b02de1e1a0d6c1ad035e09fa403c80715da20224eac5cf05010eee632868918cd0ee61dd83b893a721d40b6886a939332e43908cba938f08040fd8a5a937317dc4e283c7136f044433a49ab8e1626aa4dac5d9148526ce2e58280936308242f349af9482087c06249ab8e2229724d4cdbb1b99263606080bb0226047a4c2c3491481260668e82511a3d25fe10f8975828207aa443c053110d25ae199831892d31ed443a8265101925864b0848110e1259e10d84ae92cb024c52d496195a2156c47d4957865e0c624aac653022e19624a6c9a1134e2972499cad50af524ae4e283c69243387c48ece2f1c7d246e3e089c31019246641f8687054e1e941ed84cb08550ee61dc8a5a8a5307f429449178e1e0a1248ac21b1481244e64b8cac92132424576890d8a16) (ReplayFast.packedGroup 6 0x18d612b863517ee2fa231ac9c504b217dc0f08bcd04ae06cc06a863515c6286c5e287b9014a2bf435b86bb0aca0df231acbcd04ae271412c81e117f62fe42fb81b301aa03043cb8bcd04ae271412c81e10c6a2f123cbc9911436284c5e287b9014a24ec35b888b129e1e5a5fdc9c5132e18d45e2c7b9178a2f525fcc9c50802265c30f8a4307fe1de652789490ef10c06527824f060122b609c88ac97ef1ee45e24bf58f8a0eaa2afc283006a157a5f7ca4f049e2fba5f9c4fd007a290a5f8c21b11e12fbe232838e97db00f42d04beb8b0a1f8430e4be9938a1f9c0f08258953f293c4a48a9e84ab0954133893a97cf11941278369071d11362268a4e97cb2eb43418a43034a2b945834bdf9972076465d4bdd843623c2134ca510f2a114423a847908c2296c54d83450641095e12b826912752f6e133880497b3222c5274bd786920c6a57ec86f15fa21b25eac28110621e425e8c56d100d26b61be886e8f2f26b43cb86bc979f0ba418b4bbb975a2eea5bfcc99195a2dfa5e6c24d04c624ea5e5cb211aed2f262a9859a978f11941b484cd152e11625e2c15f029a21ba5e1c743199d2f0655c8454977b1aac356828095f729342cd8afb0f152eee5e982b49773266457b8996976f27144708996976b0b4c25946d190aa1b425d9c6390b9524fe49e8af1127d2ec609e8145090900a6012802905392a6e1938a9a975f03d45654bab9afe164c6c046159b1618546bf8d811702357c40a8aa117530ecc6618cd6974f35fc3fb8d80974b0abc14e4ba387c21f325d0c5f712852d1602b82b110051c5638a8b44973f03bc1c34b9d80ae013c404405f85ee017c17d498182160d9a1d9c98107650eae4c083aa87a326041e847cf93021f3a194c981065110a636687710b3e0414254431f9c4e10a4717831f1072386c3e18e170a6e38fa5cdc2db065616d25ccc21903d52e5e026877e972b11f41ad4b9388be118c0cb4b9192fe2912490c46305651f666af8d790c2a1f4c6cd87d91b561fac6dd842d1b9a20b459489210f852e3e2e78152971b290402a89ae94cf290c01c8a6691d323a458d49d9998e1b9c38289d8962b29142858b14971711f423d8938971329b45234b87940615745a94685948a17b43428674970b319434f8c6697071ed443d84fe970335fc40f8d8096ff331464687a895d32554574865896fb1f845bdc50d10052bfe49b8aff12712de6285881f1009213671d8e3d0a6e385c4264b779c6e38e44ae8b5a96eb0e1c07ac0f5148d2dce10d8a4096e3142c33f867083bb07740e7411f8fe2047a55acab514991abe33d8a4d0cfe1abc4b44b6f92d2176418a406b8436073403581c696db120459c855b092901de527830107de01dc1c741cb811a072a5b5c5530b3d2da652684830a9e2ce255acab509052d9e3b187709677293443d8b3a96cb2904044821b09d201840e6475981ea1d6433e815896c7050c2734a75811229d25b0c5590a7d18662e9870d0cf618624c6c98d12112d7e2fa85ca880b270c1ea8998880310042028a4f134a290a24fca450432050424f4b5d94820d24027877f01520cb24c0cce50ec6338a183c981060e2a4c62d4307860e31ca549cc6518ce314c5498c5096b738dc5088e3892af0b6c4ab44c989922bfc2a14b599296293444586af8a9e120a268c6af14a211ec16d84d0937f290c3a78918903726fc40d8804832f065c0c98a5a96af15241e94b5594ba1c444f486cc96a721ac57c886c96a3234c18b4ae393362b8c4c84b4f828207da326c32b049e009a325c64b0c9a1dc25a6c1bb161e1e0a5a5cc3f0dd2290c6378c7113c6314434e4935926a389a275c1fd09d52d2610d8a4089d713ac0f74b478f0e0cd238bc717168b081c14243ed87da10225a1ca4505e614ba531ca4309f6298a5a0ca430cf6175432c4b3f8bee271449b4b3d807a0bd259dc7a10e0d2ce624082850f7221d2531c11114c52cde1058314966b15b430e417982f2167a54dc33114b51f366c382c707d11f2e3e687cb197232ec6588ca515352a1e2b18794902f06c451c480b93e2291a078c0f110bd10ce219881687c710cc40543b387660f8a1d4c3a918e526061838c74902f2a1c40b4429950e3882211c423130210a46b44b3388463592590c4231ac510be6ef842e82b313f40ac47638ec6291a3c7c0bd0f1d2c5e2be8b2095bb02dc56e4acd816a2b32447c88f148d2b8605b8b168d4318cc350479f91c61e7a55fc3ef07fe100452186290bf5297e05c8ae0805f013401747f7902a164c40f87f694230f3455f450594be2912132c25b149a09942828a108c471aac2e786230b950e7e128839e93db27b4374c6950dd12cc6520808901951fa608785f703a2086a3f3c7e90fce0a0218ec8d311960c721fbc3fb07ee296a597c09514b515ce0e68a050ae52cb608a82849657173c3b84b299bba10ba593c8ef08a12c9652289c50b291e3e3c78a4e9647014c3bf4b2185020bcc2f886a516352c7e27e82988f1f222c2eb878e963b290c27c8918963717442e54b198432041c0e84b17815e209c3df8adc962b19fc3394b138436110a3bbc9ef0eed281e0d88a0696232b841404b0f86de0dc413f4acb948e2b2c3b84b0d89ee0bd2585c34906452c26520821b0692032a570c0b5014e1a94511442d885a202a017c129005d2abe5578ae114b5)) (q (ReplayFast.packedGroup 6 0x307414e4237846e2a5c22c846d040e0c6419f8439180a120a11bca470aa6114423682070aa61f0411b4c1d867e2fb260dc0e7119d299635482af116229124a9c439178923662c38985062d1eae1a483168dc703843d585bf0b79143e52883d90362122a085c0db14a20f641ea83df1386261c4c7898b12f6042c3f187c117f6291c3a88553177a143c06d83d507b2042c5fd83df083630745288219036229cc2428b4f006607e414c8a9b08ba11d40de450f948a290460e82db18362dd437188d915060a2c2f98485126e24f42e58033141a27f407a86c50532143c3be8a65168e1d9c4a948d9948e154c3a88bbd16ea06c43a5822303ee07fc0fc88d9070e1df460f846d12061dc4140817d051624f4242895b006630545e2495392a61b1a46cca4701ea05543b8829908d20c9c23c88d8983f05ac0468c03070e1df422081cd0b8a076c508893c983b1f8c5238bbd0aa61d443ef898714a20f641ea89c3178e306c5ba8c1d150606c457dca510d7e11445ca846d15f5307652385530ea229440d88b5108a21afc336846d10f61dc45e2833f0631306e3f18a47177a154c3a887c113e21dc42e8890512222a0c2b689410e0e21845ab49ff8bda085c49f43918bda252c49f410b81b60f641ea83df0822291c3f18751177a30741ec8a4701b61f8c5de8a410aa61d44528847b08220f541ef880b0ee203d42e889ff02160e5c0d8821b03ee0e4422b81f908ba121454d8c1a93ff1f8c5de8a41150615b45ab86a7036227fa60ecc1f1482291c2a98a510362307260fca510362122a60eca51148e11ec4c084690f4612143b8845d141a00cc07a804305321df42b58a9b072e02240ea821503a5306e0198298922f1c3448b4c19806600aa371c6e3167d305e5f98c15867e0a62609ca03167d2da6019802a81b700043ee80db131218cc52287bd17f60f541ec83df138628cc5288a0f16d206d40db827f00662e5c52040db8fba036c47587bd07aa0f641ef89c314662fec5078a5103622da2608c10510112dd6366808508da2dd2607c6cd0e2a1b74437883b180b282c4048bff81fa10a25b4ca51099a29cc5b4846d08a22ffc2424b69948e154c3a8841d14a2078c5208b69046d2ffe0198b9714812da6242884980662e5a11bc6bf06320c5c502833f11a62da4505880c83c7300c2cc820903c624fa06dcbff0fba02bc52883d907aa1eec56e8a470ea2154c06d823711d629ec2328849070e14b607a877081b71f743dd83d907aa02bc56e852d082229441ef89c30362036a600ca47148a00cc506829d00ae2e745a28c0111a2081c2ca89e913de1d9c40c4bff87b206cc2668237082206cc3ee80af07b20f541ef89c30f762b7429680db94a2115c23d87a308ba26042428a410066283414c829d173a0c1454d8593042a036c59842bb81ea166211bc8eb14a21f7405787bd15ba291c15d81b3148a00041ec83d507be270c5fd823708da11a41c3807708a22e5407785ed090a2ffc5208033180108de3ee8a33148e06cc2a987510f7a29146028733046e302414e82a1007a0cd42d04c058fba28cc52385530ea21ef452289c3046e142c60486710542046c08b8c04846f270c47587bd148e154c60587dd13ea1e440008a51090208dc5a3859906360c64150829901ea234c15482e700662ed413f8c0d82021e0a605c5ed180624f41048598857723ac3ee80af0f7a2b744fa8791148a000415d8a51148e154c3a883d907aa11b4420838700ee03d4077879317fe0abc52881b114a211a45ca85ed140a0b4c437890d13ad0aee5208a470ea2154c3ee83d5138628cc5fd8c0d0a16302414e82a1007a0cd42cf8a0b0b6e202415d8c0a981b291c2a986cd040e08da605c34901913026157881f121928ce45e8a1b0b0e28ca603ca1b0b0e1d2a602c3350b3d08de55a8481050a0cd40b5831b11a608da601c1e9042e24f2600c2d3173a1dfa5ffca51053a00cc13f81b7090a1142458c2811506143454f88b097fb1df44b28099870e02643be4bfb8666231a516cbe709da28b25fcc9a50c52264a5fbc7ad07652fbe4d28bb897d3212c6b54be79d0628147424bc99b262f246c9882b1b292f2652682df1b291f263f08c870f911b9e65986e69363085c4d84bc58d861d542d08115095118de31b812d1489275627c89d497830ba4358879508fa270c4a088ed0a3e039c5e84afd8ee212a43664afb82fa1dc254fc0e901ce2cf41ff829c94e703bc42f493b949a209445e87868fc331ec0d98c7c8d7b32946588a72899b294423282db08a1113619983188737294416d84cc84ab0e6c52886bd179a09542268797138a26b449d82e904ae291c3f08349148126b6053850d17a124ee12b8bcd0e0d1f865268321066a2f223cbcbcd0d7a113412b8797050207844e282588f2f293441387068d7f29445e087948d7b0e6c52882db06560c6235cc2a90541113612b8bf68737095c5fb844d073518d655b8e2e8bcb1f6c3f08280889b07844e28258873718d45e68a5104ae17944e282590bee18d45e68a5103660354060839b07de0da435c89c504b217dc12b855308991ae652687b91276222c4ad8bee8bcb2bec2f287b91275179606a80c11116256c52783ef17cd15965f98298889b06cc35c86bb0aca1e5a1cdc0e5089a2a7c07a86bf07361ae42f286bc8f2f03543dc88251359) (ReplayFast.packedGroup 6 0x291c16d82e917f610741ea83d907be283c3e089f11676154c47081b313861aac35687510342078c5fe8a410b32212407a80eb0909153e03b8a4f07aa0f641ef8a0f036629444e18795185a153c2b84c2d836625fc5204c2592fe29025fecb0d02e60a122b8c1b308a209745fe82ef0631153e0af82e907aa0f641ef8a0f11c2270c12e87c1184a11f418b8319126e153c46981e116a615b42258167119e039c2b84bfd8f8209740d98a51062e0c64228879511a60cfc236847d17fa05345a9479183b60a0a12ec82504b912b606080d509591de652787a10ef11a263ce87bd0f2119be52286890cdd30ae1c88c2996762ad2613c79d0aa91a46344869105092a661058a98984b23840af882708fa1f041ad894103c2222c225856d18452c362b6811d020a2c343de880897fb23845fe847d06b607842b68ae10502308e2848b0d861e2c3414044ad9116250425687b70bde0a122b2ca9b0ac930763ce8bbc95bb18cc35586ad0ada2cf45de87bb15b9305e501835a982b302c2d380fd022e19c2605c105023619c25fec7c108fa2fb65ac894097cf0a34142409981322ff454d834506352c1e1c58bf3153f30542d243218d720c8222dc3ed08322a7c583423788ea116a016c02d046d2f96082859e82c305841404bc992fe29025a8c8cb16a12f0610d8a40975b11b42348393071d2e3e40a828493d72dec28f447384da27aa22cca5108ba11cc22c49db8e1e1c344d5881305091e9632a84ed0f4a0a9c26589da921b04744864b3d8a1a2cf2426ce271c562132597c7a509952c1e54d82a081230a6414e8091165d01de03b8a5107be29044b34afb812a023e54d8a5b011e0c6a54fc41914692a36528845d08ea1e8a51bc45d08c2296a519c46d13e20e1a4efc7bf167d262e5fd85a112a62fcc19582988fc31f845f247d997922f9c3ec431f97ce0c7a4c2c7e1175a2c1a458c7e1175a28da3e1cbe70f85210e5e4884285ab2eb43f082d48fcb2f243f244d997921362308cbad0fc21842166cbad05991a665d687e10d311cce5d687e115190f765d687e107b90f3e5d683ce856b2eb415a45118fc2144220bc7e1175a105a005c7e10016322465042a797ce0a9a265cbe7099517fe5e48d98889f1f8464344318fc23212213cbc91b350e560708a9a84d310442b58a9b004d01de03b8a470816291413484c1012a1f042138633104e20a41ca44278862160c2bf8427150510c603b83d5148e154c3a8809504bd10a660e82a0884f15b456e43958ada22c2134c09307b20f543be8a4f148e1d44528855301de03d41ec83d507be270c203809507da102c0498a45071e18cc23684650ee21ab4355856d116202bc2258a450c66294400088eb0f7a27d414e82a100ce00f4019833504fe16843998a53090a2ad422789de84bf0a8419f8bfb17da0a7212ec7df146508fe4c7898b0e95068e2a98751034204542d041a18ea21d5460b838a82c3147c2fa893680ef0f64528807705d2042c2368a470aa61d440d1877101ea0f54600898508ba11845e3882515f220a441383df13862fec18c833f064e166c488877d0852160c5418bcf03420a2c0be85cf11a6028c54d826902c200cc12e8a5109160e540db823e84bb109c57d87c1127e10c40db83cb04be09fc12e85fe8853291c4148bc50b421ed412d826303622f0211fc23f04fd05862e780f502c22e3a134c77101ea283c0cb81650f8224fc01e895b0b3e10a457e8217941620120d1c98514a20f6403b82e90216291c2a9875108da209c414830f104a0f541ef89c303662ef422b87950b061f8c23e87c117f6290418c8269067e16845f98a9f01ce13e440382170346064c0d3866f05a5085e0b2815301e6166416981e9042e24e24c2ca5100ee20944c28bce82c301f40b04c0185ae2dd254bca0b09020a1412d878c94cb015c50648d9871e0e4c22c461d940623843e08940846f010c3bf410b94a2116454b8450820328145a940db94820d2418b4077821608dc3e08a5101b6291c3a888d90c3a154c16d8bfb07b20f541ef89c30202111c0da848500660a6419f8a0d00ae201c5058a4118422e5c4f88a4500ee18cc600410194a2036c523875111b218742a982db17f60f641ea83df138629045328a450c66040419f8c0b18363084236838700ee03bc600848482030f7c1ec83d5148e1d4446c8a4114ca291430e855314660b6c5fd82a105323024019803d090a0a2c0778783150604041c58c05070e11b41038bb511a60c6a610c2070905306e505890c9817291c2a9875113e20b5c59d84c10ee22a0c5e24c05948e154c4f88b3b15f929965398485009a283246ccbfb07b20f5435482af148a0a741508633006600f419f84850a4a0a2c532461d87b20f541ef89c303661ab43558bbd061e2a0c5328287090a29cc0778783148a043c08089ad1162143430e82d3167a19cc34481648dc711b43b8450f88722bf2003c879000e1b8a11bca470ea2042c3e08a470aa628cc5288bc717f60f641ea89c3046e036c085850f0f82291c2a98a51178e2fec1ec83d5138606cc35686ab177a1afc228830f150611e423a846d08c2299446c88b10a1a26b460482cf167a200c40e8a5b05322344003833f168e120c3638c0b142a25c43bb48d9948e154c3e08a33148a0c6418b833f11a6306c2d04237846e0ae415788d90642)))) (q (q (ReplayFast.packedGroup 6 0x67c52385531862294403b8a4307b20f541ef89c30f82032c19f8b1f0542008c03b8a430c5225d2011c9190726293c54685f1004625ec4b8808f103e30e4406408f890229441748a4f067e0a8414c88c311821f04047844108fa19b41c3838f0aea250446880f502b20a34107895b12b2148a047ca8d14a21e8c2308c391236125416982cf011a040c525402385d2293c19f802705420a645218b1f148a194c2bd80f501e20e1c04084851872110423080310046023c5838213033a046c282848102061254141808d03a9032e0cf8a45083a1f0420d840b148e154c528807714860f641ea89c30196067c52287c1148e154c528807714860f641ea89c3134a17644f888e10b321dc40f180d905d20b6c24189e10c5225d206cc8e1148617644d287c114a21e545ca847d03c225042fe89490c021aec06c86290c561adc2258b5103d1036648c8ae9163e05cc28e40cb949e1334546867b05d2032c5288077148618a45b140cb87261abc241848108d219b423e88d310de290404682250f0616842d580d90195292e11381c6916f1c7452e41d583aa22da3c1ca41163e13f42b28333153e038406546af948613ec4f085ab12f604746084393948e154c03b8a4307b20f544e185d3072611b4234838f08fa25745c5894103ca25c432c467b87b230c4266819f083a1f04523855314a201dc52189c30f2a114423e846d0cf601dc521862912e919ee1c98491090612042cd867b1052209c523855309f22754225851f0ee207845ca467b8b560c5c4698b5302ce0a14131825b1282261c4064491948613ec4f085ab12f60c5c08e810511a612421c9ca471486174c0f1859912e22cda0f4c14d10d5067e523855314a201dc52183d907aa0f7c2098415148a067c61a8a4f175a133456580f50ba6173c3be83bf072e0e4c3c18795090a0ba414381e90d4e0cfc61c82810ada0a8433d419f80ee290c20a8a450c3e104c5238a5107b20f5423d84570f4611a41748ab303d20cfc150819f05de207c4bd8908833f01dc5238415148a290c30f83d51862115c52883d908f611a417487a3156607a419f8b1f0396009c14c88c31182311c52784130aa6067c4bd89a109021c1c2598285051a15ac3be80f50eb21664525816b14ba234424a467b8f762ed2259c7b504b612cc469831a8397290c33d85d30cb5067e19f80270542290c58f8a5108f61e8c5278461151a115c55982e908d210545228411080e0d442bd84a5090203d4383877d072e15ac61c828d011e25a40ea81cb033d07a603b8a43082a291430f8413148e154c1ef84390f0e1abc43c887d1892290c522861f148e0d442e9859903d21c641ab894d04461dbc0f54c49890613ec17785ab12f604744844c479486187c2a989a51682298448c8481168e2c7a52ac87f14a91ad64148b3508950fb635a83ec988b29041a48bce988727dc52e4c418bda257449f4c379486187c4d28a61186d30ee2ac84949873234c6174c3791c2158461b848093c327845214c379486252c2ea893f03ca0c524f0c4fb13c216aa61acc35148d22264708888986b27c4619c5d9159530c6528825d07be259c52042ef948619fc27d857a85d70bac177810a98271fac2164bc18b0e259c5204091807a02425b9c10f038d0af608a85a484bf0d14193831a812f1204439407794a20f7c5e08077149e097c04b85830afe2b4c2be8b730c2e202c523855305792f064b38a4096e7097c569857f012e01dc527856d148e2a662a9898b93e20af2317c55313e213042aa879d1505185e2c18a8308962f2212fca5107be097c4b38a408be30cfc45e83188b2f18bc2f888e88ae306ec3ca42ad917a168212fc09714a201dc52783d907aa270c15682db05d20974523825f0aa627c43a88c0116761dc45fd898b03420cfc57e81050636047446987c11009153e3e08c1288b715b412043ed8aba2d5a156c2ad14a206c21cac50d08950ab61ec84510f2a11b404b8a5100ee293c1ea89c308ae23843e0825d08fa0c644a0833f1292291c2a9875118021dc45fd8bc484bf01dc52783d907aa291c2a989f10ea2097c600877105520ab44c5833f06350ab63a88077149e27c42a983d5117a262a04bc1b3055a1d0404b42ad91e22f0206dc58701b5057e0a785830d5615f45de856d1791025e2a78a4514a201dc52783d507be270c5238a99012e0b6c1748bfb02be01dc5278a47138623841c889f116760f541ef839517f6154c3a881a104be0ab4154861701910e56520896682bf057c47089f10c661aac35681a10ada2c345708c2b177a165c56e415f9482259a04bc077149e2a64523854f148a06cc1ec89c308a21e540af809707b20f7c0d983d508b60f641ef83ed013e0f543a8855317f6068412f82ad0552290406483950645116e0f681ff03f2116a0afc1b30f2a2384528815f0ae223c45b94add8a1a0bd254cc1b3186601dc5278a4714a2153c522855318620b6c1748bfb13e20f544e186330ea22b7414c833f168e068c2aa84810f3a175c5de8a990b3130ce4788a4104352a662868a98986306cc22b4c2f867e22f418d4c2d841a07da0afc15f0f82209423e835b062e0784469856d184b2dec22542418f3a239c1204bc98f3a09022a7c54f00ee293c52381b317921aac2c1844b029e2384355856d0d122a0a2a7c1b314a2153c6128077149e) (q (ReplayFast.packedGroup 6 0x2adc296c91d0f85148e58788488a430f2c1e682828a3b2dc452245158bea2c6a27ec04d10a112ce017848483ab1f045ca847d03a912ae2e685e9176512960da8a728923145428044138ba602121efc46d14661144077848487ab17cc31143c593de27a452e4397951a293a0b7ca470aa205bc164424d84c6093449e4269894625020afc3330531032e3d0891e80ef0c6c26e8b4680470f641ea80771486008c52884ab148e154c1ef85830196057c174882708962ef42e780d90ee211b446c415f94a206c403b8a430046294425583df0196104c0af8415148a15fc3148a470aa60f641ea8bad04d21a8c3b58acb1802173c541856d094a1eec529871684d30f6403b8a430046294425583df1482032c0af8a4f07aa291c203855308f62a343a08c01011e0e5c51e81d703b609a2065ca51019606c21c9ca5105b62f1a06cca4713e21912065c02314a20f7c2c18a470aa601dc52184ab07b2032c1748827089611445de85cf0dc5032e01183df0b0e0364522841d0f8215fc2c1851f148e154c03b8a4309560f641ea89c302be032c3518a5f1406288c60b8b75011e15b42f08a7b0dba21bc435884111a6124460740cb87b2008c1ef858700ee290c52884ab14820364522815f149e13346d08e170f822f4c15a8c3d18a61a742bf85830a3e32344f684310e0236cc3148a470aa639c41ea89c3194a08941c98a8d0e822dd425980bb01822e145c086210a222dfc6ea841d1ad62a3c18387c9089e326c3e582b513da10c464b86e70f9e33741e884230fae13643f5842d0836102c7138749169e355c12f8b21138e35dc5df8d8b05aa109c1d98dab1abe36ec6b98dcd1b0e2ca42ff8ab71b4e38bc6db88391b92135c70d80cb1c5627e41e28a2d108e19544218e3b10462d6c1d581db19721a62248c3330635067665c81db1975057e523855313e217640af877081b3008c1ef857f0b06147c52380771486067406c882708962ef4175c5f30931067628f86a31406124206cc3d900460f7c1ea807714862944255858314820bac52784cd148e154c0ce857f0a3e18a44e187410e76086c27e841d0f8212cc29e82ef0a1603642e7897b119e2f440338c39141513f610d8a430c52270c25980bb0182142c39844b38f82291c2a9808f16ea1204259846908fa17844eb886e89671204523855316ea293c3b8848301ea17c46178c1f11a621ca175ca470982112c17544a58e161c44521861f0aa62e0c3e38c3911a2232421c894d13de1b1425b831487bf0f7c5288a4112cd12464ef8a2285d7290c30f8a4713e2246462382eb163d1106469866c85531dbc0044255867e1ae4617411b8236167a10aca470eba2314447828484271f7c4ce41e18ada1a22065ce271c3a213471580ca83ab07d44a0419f843607aa0acc7b313e903c6521861f134a2d02011c0771486008c3ae8a46819739043d2408f871e1df4236852c8047008c52881b080f3234c617406d8f6e2054402402380ee290c011819f148e01b452f80790103029459a40799406112c35382810a3e277a036c0771486008c30f8a4714a20f641ea808f067e230458f82990542072c2f882e90f820364240806d08d228cc4f4866d01ea1d64468894d094901b603b8023011e0f5419f82a11862067c5218a470c3e2c7c48c8a4f07b213343e080d914a217c417481cb004e230c460855301e211040ac87c1055e01dc521861f07aa2c7c48c81cb07b227f44fb84b70af6196c4bd894d01ea1df404081d5051a1c6c2d682830f0a01b403c80ca83ab3024142848109661c1a0acc7c1090230e443a40f1948e290c30f891907aa0a6452883d90f460e1c2ba847d01ea05641468771094a25a44b8825481b3290c30f82ef12f63022065c223039d023e03b8a430046187c0cf8a470aa629441ec83d507be270c06580771486008c30f819f148e154c52883d9138610740bf81810f821abc04782e905b630dc1c98481090611a423e866d10de234c04680c4811f067c3e080771486008c30f8a4714a20f644e187950cf611f45278aff134a176404740cb81960ba416d8c37149e2a340ce81d508da11a451989e9071e027c23e80f5012614f424087c10cda21bc46988c911a2023406c8a410aca08543c140d9894a196c33e894c819701dc52180230c3e067c5238553186229441ec83d513861e54228847d08da032c52784cd01b203c424884830d6a23b42f98b9483ab290c30f8787090621e443e84fb05de16ac4d089a70b66302c52e82230ede07aa0ceca430c3e291c1ec83d513860d4406c897108da31041c740f19486154c07884fb0b420c5c154806681e3154c622848281b3290c30f8a4706a2174c4b889ff0b31032e521861f148e154c4d285d911c2246458e83150b321dc43cb8b1f09fa25a41998173153d023e32f831480470f6461880771486291c2a98023186a293c266819f14be291420e8a5107aa270c3e08a4101b20ba4353856d12fe18a435189bd16ea1c2c065833f1182230c150808f103e20344698c2e811f1f045018a5509022db4142886f11a2148404740d987b2290c5238553186a293c266841d1386114418c846d067e2b2c2e980d90c5203c43508b9081e318f446f40d98d5e120c413882913aa168419940cb8f82280c52a86af09020a143c6886f04c6023e36e89388047291420e841b0816) (ReplayFast.packedGroup 6 0xc7e6de831e897721a44a0431f9b9a2ca4219831f09ae37246d98db684ab2a943aa811504a90556240888b09760a12048cb81148a18cc52189c3036202443a487410afe1cec2c1851f132217ec2b68699051617cc02b893f172a172c47c8a4f0d7e0b9c1728485159e2832048cb81148a18cc52189c302aa23bc47088eb04ba290404844dd921a242408c85a88123293c1ff8a470132068c52383ff034206c454684cd0ea2154c552803d05320cc426e83df08d204cc04f8bb303f2024204cca4f07fe0cd461785f1053e0a6405182e705ca02540198acf090a2ecc07781ff03f2026226eca47148a120c28785ed0e6a2ef4073852e82ab291c5218155026604bc2428b810362291431989c30aa61d4426e825d1701137618b88d309ba1cf429f8553148a18cc4f885af0be2291460a8c2a8a7f293c1ff86bf03aa19b42408c0b160d13763e08b810c66290c4e18991080a2e6c2f881a304aa293c35f847d04d30754134425593e230aa0efc28f090105560aa8a471702291431987430d5a1aac36f4155948e270c5228b810ea2290c31981b11822290460f8c51187e2eec34e8bd30f6614fc39e82550f8208246b58a19142a36cc6ea81f903fe077c6ab8a8f060e1f242278b4b086232743e58c8d192e1b9c3e787d10b5e36840aa8a450ea21f041048e710c66355c71387011c8e0fb45ab8ca50ab22dfc46c863d011a29143a887c10412154c31989f105ae1dc426e8a050b8a19d4297811114d113763e0875106b61edc4a087e9178a25144a3871d09b918f666e87d7149e385c1e884d907fe2c843f581a11aee10b46058d8b09ca18f20aac1550ea2154c26082d7181215b45fe86e308022c1a0aaca4f07fe068460584810f8628144fb86bf05ce299419a8c2f05420a64051809500660554587809894cb1afc1738a450c660ffc0d08c0b0ea2154c552850f007a11a414e8b0f050e28345328057017211bc5e8823310311f0e3e0886f06b621d42e288d3013e11d4617809115490d364f88771121623e43c58857127e250416d8a05069a171424a463d884e18f22d7c2db06b113764608a5c84ab1d442a98349185e137412a8755182a0ffc6028a4e8a7f36cc6ea8d57187e2a3c18387c9089e2eec5a58431193a1f2c6468c970dce1f3c3e88b811ce21d442a981b10c661c0452189c31c8e264420285fb0e9606843b5876f0ece32943d48b7f19ba0f4459082551ad61f045cd87dd0fc635dc1048da10fa613643f587ad017603540b3853f0b5e2bf414089e913de17cc52e826f127d1eb671388d91b16109c6d58dbb1b9a2ca4219831f0aca135c6e48db71b4e17fc6c38d731abe0ecc3d68cb91976076c5ad882d0f8638fc7178ab71c2e27c4487877084ab06843a885530692306412a831709ba068c173850f180a293c58783de983f09745c04c1197662902104cc030bda08240424c0993e22cea532ca45050217045328c08981f0b541d94c098516130424286bf149d2ece0d8821b03ed2eb623282e102152e8e44589408413082449f48c59196246a3e2cbbf118a2f7c3e24b91880a0a62190c2db06560c8245bc5810b0a0a022c6ccb91976163445b45dd9406245c24085dc924738e4272892314a92db610789388acb389c5278e150a6e1592296c82d0a590e1e528846502162db41c345118a221dca35acdb71b9a1ad25c0ca51148629045a74b75843606c44784b71991a1cca5b6c0ef05c1101620083ff080a2d564708a4e969f06c45ee4b3f94061efc4758b3e89771ee43d084ba96872d2c21849c99b1217fa3e6c0ef02c91f166c387cd14b20eac4e487c496832b3c3ad4b378b121f9a59ac9f919852cb613f81ad15012c7e5f180df17c12c0623684650aa92ace10f81f694e7139470b856494e32f84071c0e101c5294e23684650a1d292e5ab8280945b1144266846d0a1d288e5aa8a4693f31c1465249ed91c22ee2307ce371c7213941e683cb0c1d252665c8cbb0f2307643c847b792921edc4a044a5824a129244fc89f0b39278611280c493bf29440d886be93af039406080d514d1266e2eb859c92eb32e465d8aa103b60764378478393321e0a4adc7df0f8d25665f985a086db015c1b6491f83f207da48ec56d0f8d1f8658784cc8a2b1a9428a43858efa2ae41c247b3977e30fc3d98511000a1f82462cc3f1486231448e83ab018e03543e28621130a1ea248ecc3f148623146c383ab1afe36043e287f70f522b944c248d99afe36045c08b8e918b355c5d142bd857a1682425c5a1165a1692397cc3f1486291462989e30e5d0fa62ff884b07d1213614782829087336c1e848418072057a41cc30f0afa266201fc03f01051fd663784308f8f265458089908f672efc61f8a430a2226141dd86208f4b1bd463347979b0e17fa3c1c40102bd1c5e66187168e5f1a7428847179ae6335c1d98d5e8dc7265c573899a8dbb36843ec46bb8a4238e235acb291b921ad235cc7f51b9a10b459485648c7b36ac4168dbb0c791ade2888c9883c318e40f0830e8d6b135c18f463f8a221ea2265c63f0e5e132a357c823174e210a350ca6f1331170652282f30b811a663ee8a450ada17cc5a1467b9b6e197e6c385ff1b4d1916445893c8c7b2af43e1460199ae0eca2f4c511193232b22f0c6871459038e0718a5a853f0a84538829e8b671a641d54565905a))) (q (q (ReplayFast.packedGroup 6 0x5c42b687451321068e2db848082e317d460b403d948602443188d57187e2a3c18387c9089e00a41848431193a1f2c5dd872f19321b9c3e787d103462e0452386a3194a2dfc66e83d1164212ec6b58d770fa632343d48773138605c4521803d149e09746ea80910e02391c39f89911786335c30a8db30766109c6af87e51ae61fac5208bd3052e1f1443485ff063236b4195884f063d068e52389c3170200f404887510aa6290c52783ff04ba0684520829710d20c6419a81a314a61ecc085417197021f8c3ee8171177a291a0b8ca4713862e043e087dd0fc605c4521803d149e097404885530ea208640d88127046215b42558a4107fe0a5c43484410be2068c24042b7949e0ffc0d087510aa60a24520829710d22c3c18c838702160cd423681a30a1d08c652783ff0f820a244818945148202340bb85230a02023c60081db0e42284201ec03d148d0786240866c82ef24fc4a08a050b8905c65018176807b270c5c087c1097600f43718ae1080205c46ab8c3f151e0c1c2278029061210c464e8bbb0e5e326437381e1194a2dfc66e83d1164227c43a885530f921f2c3e787d104ba02447138a43034210a414c803305aa39c429b8dd50e02391c35682b71786335c18c83b305b621a46d9823085ab078c3668173121a207c16a431f9ce20c7a16ac105100d08c66d087d882e327c43a88553066a0cac55285610aaa068c240890b11ee300c4a086d310b62ef408ac0e7100500f64e18b8113e21d442a987c101221f8c3ee8bbd022a00f4200897312f2267c4d181a104321d2c0d8822d0ee20d3447c86c713fa250201eca4313862e0408a8d57187e2a3c183844f00520c242188c9d17761cbc64c86e703c232945bf8cdd07a22c843e487cb0f9e1f443e08c53012200f450a8a1902e2270c08a81e1194a39c44f887510aa614dc12e8dd5177e1f0452189e31c4e1c0461f8e4707fe38543bc8c8d03c618845e9831905aa08c20b8c1a105320d94019893f128228140d887e30fba2ef40b889030b7a29020b8c56d0516174424286bf0b3900f63f18b810fba2ef46ab8c3f151e0c1c3e4844f00520c242188c9d0f962eec3978c990dce1f3c3e889c303c232945bf8cdd07a22c8425d8d6b1aee1f4c4f887510aa61f0462980911486075441c8903128a2f4c256829f007a290c4e18751194a27c42a9853704ba37545df87c113c6389c3808c3f1c8e0ffc70a8779191a078c31088d905aa362c1d984271abe1f946b98d870bfe36b43f6842d105a05c47178ab7165237346d98dba807b06840f1890d103e041440288d106ca00f22dec2250b8904a6094812504fd04563f187dd177a27c43e08335065612b4552875511e604542b684ab185114fe39983aa8a0307340e8810f172912b64f88553066a0cac55287550ac204544308bec83c327c43a885530f82280c60b861d0d4612b435385f503c215b44cb8ae111f205843698c23122d12ee5c08a43148e0abc14f832b066a2a942a987510eaa1fa408a840107fe293c4f88c2916b2266a190c33317ad0ade4c88ae1061d0a5e094884884ab1aec71b423187660b6c6d986dc84131b1c24a41d591861dda0c0c5d70d9105fe36388c110ad05de1f6816082e314dc71f8e710bc100f643384ba8053291c521802900722e0431989c301e60ccc5c8803d02e20ccc3e0803902be25cc14f83ff149e0e4418d88d316f21204484849482e3265c200815e81e7286c3ef8990807b0abc199829e8053291c01e8a43170202444e18633132e264450d80f302e205dc0148b810ea2154c01e8a430122270c31989971322286c50c80f30f8205c40bf817707222b842608a8304aa172c240853f1182060459e8bbd03620d32014c7490ea21f042e58a4f148218cc4c88a1b14862124434831900521f042868b51100500a601481b303a906064f8840102a60a5c2cc890d0e361c8c53740f3880206040bb8ba506420abc5f9829f066a291c55280f30c5e293a079ca0d01b621a201ecb810fba00f4541828b012206040bb8a43141a12142f98b9501e6277c52740f38982291a01ec2b70fba1f8c048817102ee2e044e1803d056e2e0404881811486270c3c48a46807b293c5238a4307fe09745de8029053200cc43483188053290c1ff81a10ea2154c2a787c1066a0cac55281a3007a0d740a98165053a14043c98771041203cc2df872b02e608c44f4848105a61ca4142878d03b6001412682830cd200a440288c90b791e261c887dd0fc61f042608255177a15b414f8903128a02344868b7911a6235215bc09102fe06040bb8b8114860abc15b82b90fba0a7c19a832b160e2a0c50680c514820a2c045848504fe1e241b78a4f0c5e291a583c2af053e0cd44e18b0704aa291a583ca4f07fe2e945f98aa5148d21a6173886894cb1dac351874a928f071c02d81ce855327f41544869890a2c3c2524255866a0cac12a409194a202445c088691482286c52181fd06660c6417382e5159e2eca3ecce150fb125162ac8902921b2e3c0aa4909949e13044f8856d0ef21564142486994862e045228633080a024401c815e81230244528442988520a723f4c2af08522e923e1ccc317ed1ece58781b703ab110435f81d509011a6659a8b7e8c7b0cd414c8033090a17c2220c31708821afa2e5c90d121204641c5453f948e095416d832b0631) (ReplayFast.packedGroup 6 0x242623d810d038d240e23d8a7c91ef272c30046a987ea1aa2365c6e90fea1b2c21848e99482034453a48e786920c5a09ec13d04fd22be1d1844a8ec3323464b8761148d0d361a683de8ba327c42e885530ea21b22447ca4101a22cc2440ccc307a118f64f885d10c7a23a2438cb0f149d219e20083ff16aa1b8a42dc8ef1321215e4a08adf12791ca65908728909f015c270449189220db2395c0bd0bae1caa424c7450e9226423f2cbbb0fc9109e6c58426907307fc15947e997ea1c1452347e58dd21fd20b1c16302a62d9a3f0c81113b51f661a483168fa30ccc18c47cf817614d2188c22311e10a9e15383108f9321c4576886e8f8b1d4460347b38376027a3c7c78f148d1eb6236810a800f008c00347a594e22f8a3d0cbf713f2303a217cdc9085d14ee0db853a8f1f154c3a88206878f0f1c522478989820a02316c62d13651e0e5f1852717c11dce351891701091d863b98698878f18b4140850d0ed60f1a399c79d14f51cae35189170da518562cc8a6d147910ae105848084b317dc12c43db87b610aa27acb690c2912962f68938875b0eb41d2879488ff2aec2284007800e29021d1ca470d561d4454c424191ce1292003c0070361027e0fe8127156501464c68a44800f001c521809f00a21cac52382410aa61d4436e84f5074611fa27ac48b05ce13d2120ca1514321a8c120472f856a1a72395ca4114862d3a394cd770e47362c227405180a206c2120c3ed148e27c42a9875104811b5616d832b063101460288a4082ff12142454051813e001c521805107461b5447789c3148e27c42a98723143228541f687510d461b742b68acb05ae1b8c3858711133e242c0bf8a6e8e47290c5ee46d5969e291c2a987510dba11fa028c09f000e290c028809f0daa286450a83ed148e27c42a987510d460902028c80b148e154c5a78a470ea2122c17382e505b62b9c50d847b0e861d2439e821b159e1b343b880f50bea2a0419f8485063600cc3bf80bf16e601422f3c08b0f0111fe55d88ef0e861d2410d847f038e2154046828716ae0a042b684a48483179c36e86cd0ada1c2c12082810bc21c5424087b50f42215c4608a2313b6257a36aca4317b91aee4f88c2889d7049c52444b389660c62061c1bb03ed027e52186d5000e030c01c89c309d60a2452081fd09ea0dd404f44f583fa06c404f82e5091513ae22d86ba8187290c36a803913860ccc06187c70c6e13aa061c1fd0b8e1f7c17282e706362b3c27a81ef0efe030c52046d58daa290236eca470d5608c236ac00714861b74395837507460ddc39189c30e521b52391ca4513861c8a395c6dd000e290c12e89c30e4629142068127083e2a14394847b03622ecc0de8a3d03f207fc04d8a5b04bd1ca652385530ea20fb4351845b04622472391ca470aa61d444f886330f8e2e6c3ee87e318122ef411882070ee21b342b68a8307da240c4a2874b0bea023414282230ece1dbc46188c108f606c40e38b130a16171408687270ce61a3c52e46dd94862d3a0d3cc65034e319a36ac29704fe1a460db86908da30d1452d46c1940222ba35dc7c70f061f8c2be445b8c72116c1874691844a11fa344c0c701762ad231ec6d50da50fb62bf83ec8c5f1e94632461d98ca1a446334615869217fe24283168beb293436089528bc3160c0528c228b9700540098b4c8b7f06e400986d0895723b435584aa8b7b00440078ac288471f3c21143298652108a1fec7cf0fa10a9e15383fc87b70a9c1ed4427884e1f92227c4271b550ea61d4844e860f0c1c22743d199ba0f42218cc710861085621c82148b2f2a5c52645618fc2294228acbad14a105be0b78a4c89772a1c52841a38c76068a256c8e30d1112964138bc88103029c0404429814a26b2202cbc714a10f7e23d8b948767031c3c743ab814a2b320eac76103a90e1e1b884a4870b239428a437f8d4a165a1afc0f506fd0d3605a80a70a3d0c7e10784a286132ebc0b842b98266306215bcb710755068e522850d0ed624aa0b8c385149d027e0d88b40813322041af4049948a1d9c342403d8092037c19640299c4e222c5394007805200f40034091900e246c02b88d3018900f652188e1149e0ffc01c815e800f00a44768a4311c2293c1ff8a51148e2e043a888eb1506154c04c86ad177a290404888ef007a0a1c4348c23036609740d08429012a0e1c18c83df0d7e042c19a8327168e14ac04f8a3710fe001a04cc9c3170200a447788e111da23ac5218a4f07fe29440488a83148e1d442a987e904ba068404c8a43005229444708a47170223ac4768a830122097415b40998a3e2c3414381b110d2290404c8a2c807b097447588ed1506294452388e10fc615b45de82b6805329445c0803d0e92290c5c08029007200f41998745172100a65c0803d0e922e0401e89c3063e355c61f8a8f060e113c0148309086232745dd872f19321b9c4e18b811486024401e87c90f961f3c3e88c8d02e232945bf8cdd07a22c843d48a471ce2154c520825d1baa2b4c2c1857f0f821c0472387dd0ada0a5c1878bbd051612ac24285fb080a0d34520822514ee0ae43fd8ba5018a30bc0648bf3011a167c0d18872869b35ac6bb87d30462293c5cd863d062e36846d988d309b21fac3d6887f111e19b422081b7161e182218fc74513210b5643482968463262c52341718afe)) (q (ReplayFast.packedGroup 6 0x2e1456648c7848a231a5c7c8bd0b57154c2d543a7874a0e9a5c6c9c517412e0644588568c07270c3ef86e28207040c0c8818a8bfb17f4301856896e71d5c5b94b7f822620325b9c629180d2cae3a88b2a8ab70a1448b855b0e112dc6564830f0f8914064e2850096d32e242cc4b6794a211ec267417f82fe29425adc3ed02c1109621283b496b30c3c07943858c720e1202dc1c7039e016c0ca4ae19636130457040f3938603ca550cbdf0de22a82252c4a50bda2b4c1c74b578c6627144c84a0f87de283a429c33d0072214a20ec3ef083a0f9a54fc985153d1d861f7802307cd110e236859a85d71aac47682ea834b22c464687a917761b2c3b08a4717ee110c0ce8aa1000a06920a2c145148d03b60768c0c96ab291c3a789f8910b179446588028e4b28144428a50840b081410586d28deb319c6328cb91976067439286f4840308040fb4419833a106209cc13914192d3650286be92bb076404244199542000c5ef8282868f087420c8346894b257425243d3861e1d142a588290aba0f4a499c223043e24ca5a5ca51140a1e8c0d848778ab621fc43b4a77860e2eec34a4011806200420c5ca45031629dc0c64b3d8c52286c4c94b3587de271426d4b0794a211e452881b10f45016602c806103912b364f28be7034904de314861f026e2e645224997938615b44cb42b384020aca26dc3ff0802136c52148af85021eec5ea47b58366122a37fc9c30f6d1b463da8b528caf29144e6851c813b290c30f89690cad01ee03d809b013a296a30bc4810f6a209456642378816106c52d41f994a204d45e081f905160e1c5418a4f04822c1a0fcca510b0615fc28f8a41026a2f040fc8a4f046e0c6419f861703f2293c09a8a511782160c36a88af1499185e36a8a47149a154c1d189f10c2e1bfc5414237890a013450641f994a206c45208135178208640fb81f903fe0fc41b483e70816106c11b8485009a283211bc317046e1b42595ca470a9a29aa583c6d514992ad61bd848488a72944232836308a52a6616d8a4c952329144e28352950f10044c9899d07de2d5217ac50905e92a062a186a9148529be4e18990874f0e9c0c146978ba61a5c32d42418fba090223fca5108fe11524e7c61f153126ce02b8a0c933729342c388bd0ea2154c5838754930b16a45f949158256283a458c8b1130a290a362cb4704a20a620bdc17b11151a9602b8915018917463b1875103d90ea61d48c65060e2a3c61f8c3d1522319a1aecbf306b9111635585d0887f111421f463d8d4a18f22fac6c50be91e863d08a4690cf029c55a45019436266a221c3dd181d105e221850087bb0f7420b401180222a1a09ec13d14dd1fbe4d98a428e570394395411f8fde047a2f0c0af0bc103fe00780fe8d130fd443342a9939e0aa22e5c0d50d1114ee00785ca86ef0ddc0da8a80899f2944267879485c70b8c29d4a29844628a21f6c82907d916fe00785be8d971b2c5a14b238036005c0d2401d804200740d24b0d8c3e17220edc1d903b61bc24bcc9df149d15062a08978960f0af42874609836611b4228447d88fa1822581ca47177a2b7c3b84aff836611f43ca45d58baa0c52262c9a509892bd60958a4295db290c3ae891895130fd42ed4993932626520c2ca8903092ba6501855b16a52b860878182807f017c01f82fa887f291c236843f0b321c940e6453b80ea14ea4fcc9f9148d2b7e236810a89df23b44e284ee9533238454c4ad393a22bfa250ca4f0506092c2504acd919613fa558cab109c1135e6e584d6894f0af42534ac3973e293a4acc2f705320c2c4ac457580be15d255dc7670ede1b1a55ac5f30c592ace45c89b10509114e2298a5093272c0c4c94a99938a2ee254bc27f150f29fc59149d9992e1af465989d8950b291c3ae8c3294fb232c3ef87c110051a6609b8bee8083010418b441797761a5462d87f51932105c34c8a4693e71a1c4f943d38d5a0f4a53aca4106922e32539c9291c4d1e8630887a08a7f329429f49e19482022c4f04a7186960d140cb4a6f84fe2e5a4b1c52112c5077e0ef878c93e713b459783da92f315641e941a598ca319c0d28a430d0629144f989789453023406241018f8204024a2c3f5145122b645683f507cd114e23d84528a87150c528474d867e0c622a1c54306d210740a083e707dd030e10f80c2868f0d1c23c874c8b3b088c4a2454394a218a4527859d134a0dec4778a41149e291c4f885d90a861e745378bbd050e239c1788a4e94df293c523874f0aa60362473c48511cd167652789a50b3a291c53786ad149e17643548a3b0af929be523874f149e154c06c459d949e26945278a4713e217642a1879d113216743a786a915d222e451d8bbc93b7293c4d288e113b5292626c87ea945b15245634a11866612145854a0184520ed24fcc54b01b119663a785d90cb1276e52785d512961672399c8e30e65272e5018a549367291c2e98659041602123b9c5d30ee526b62a980d8898b293c445877b0ef213124cfca3b0501266e3f38888931b0234439498b82820f9a4bcc19b050511c6112847092bf27945c28b388cf7135c33d8dc881ff03b407f85ca92a7234c24a442b810a19644aa842a828b1aac595413d828a04f24a2c10f0cce060a49cc22512110bc650d82f0923b27c4129490d86f6121a178c7df15e90bb617882ed08a1) (ReplayFast.packedGroup 6 0x184a322c36906e6191452743bf85b60cac585407180e20efa35aca4d1b421c046d386b48963120425849538b62059c4a980c893e736ec55e89f2988f32b43004b5f8f7a272253ec9c314f916ae3a885aa80ef2f3c03b4b2b88ca042a54ecb2b148d10761b4841c93830a041878b5e92bb27044fe800883bb11d40ee416f82de023c1038a9d0ad50efe1df895d0bb20e22622ca4f149a11941958424801f003c44180ea98833034608816c98730cfc195855487c335841f045e78616179a61bc6d50ec22932443c543110e290a317c7a90c7e2b943174c33890a2942618c3f507cd10de1418437006930ae2188bc7187d00d6199803498471cbc31f4b3398a22cca5f4cacd0c7d113e391844f17d235ca60fc7a917e92bd615f8af498330afc125829c979b0a144b484fb141616dc298425784ae2f343c64a938ec61d3c0f647f586d20f9a180c0f50bb2293c23283008dd315b457144318dd21fd42188a930d393046469831a9023087c0f54185830a2912300cc8d148e2ea43008705194a18fa0b1ca4307fe058a2e4c6bf0f2a293c47785c882f72814604817b10d906be0d78c088e4f29b438e872710222972607c13705fd3036465816c9813281423d8940980f11d423c8a3497cf1fbc45c80cb850a222c0654035806a2282135c7f514620ad2124ca4d13e21e2a0cbc249032e09aa5eec88312711d5e0028a6c8c272a0c3ab861289a729442678795149a0ba426946598cb2290a5ddcb610d791f863f08916950b291c2a989f115092a8e4e887c1101d0e261c68aa307112e4619987df063123de6ab8723089e29646b9801d17be357c35b88f694431f7c51042b5856a1fd42188a930e5d2cce5f28c5b08622f1c61f872e8fcb290c61e86830fc90ca64588b610f961af41944ae191ca2b82227cd8d089d071659981c496e32ccc6bc4b21964207121e8ccc507a11806662860087530ea464e400b8752002a183c30719352d861838c9c91630c1c00547a991621ea2507c8b119311ba65dd86e88d2b2eec34a42b5856a1ba23cdc79b05011b0e3518b708bbb1c342ee45f58d8617d20d6cacf0359179e00685e693370d8450748af9336291a3d0c5e5115d0f761ee87a090cf02e443349ad935a291a558c8eb15612b6e56d8a44968702dc5c849ed938627b230bc0e50c2d136e1f784da8bc3029c2f04367824a0d9a3eac82916c100b60a4802c86770cec3ea4733904e1cca07fc13b01fd29de05e8be68c132944434860892d7355c36547b397f61ecc172896a8653210c19446cb94ee0ff43658c3f151e0c1c6468c9b13b22d0c5e982b48c3318cc30c4a778d9630fc547830700161f2c6468c9a8d9729dc0058c8d19361f2c1fe89d914a206c45ee86ca97f700c409f8b9697cb0ad434a4bdd97a60ad2365c6950d962f1c2bc8c3c954306745918b8515412bd612580668c23150c57a436782120d9a29fc6110a7d2ec60618a408f6329041a487b096ff21fc0b387c88ad329144e88b148a3315a428c836c960b2ec43b04ab18fba29ea474c0fd17c91fa654884808aeb0ccc18d416d939205b228eca4513a214741a98284884b293c526824f05b615d21a7c32d11a62ac2114c229069e109229fc7e90a7d082e5238a430e9e174c042820b0cb51ec6520805513c11e0625582808e5b268439646f195ca2c7c3788620878f29144e883c689c7011c271404394820a0c2358043019106be0b5888a80e701cc04382dd035e1e022b8ca41043623a2264ca4117a62f7415a8c3d0d9510461288bfa85db293c4f887b080c7018c52841318ae22942034ca4713e203bc07a813107ea0f9c264828b026203d40778a4713e20fd41f3806912f625c4011824112fa0bb412883b31482291c5d987631506154c208877089931324128802288230bf420882f505f127265bf880287d30fa43cb49818fbe20d416d8b051169208e520846b09d1169e2be8bbd16a913de3cb89c917d2208a11eca4500aa108411e42ff91c2172217ecbbd14a22d3a0cbc2ff05fa065a17ac4f705e906b60d6898104fd168e2d185a695b7147456d8b14980b0b8c2b14bfd8ec61d3c0f84bf7940a133a5f7c34905b60c8a5f6cbe317c22b942d88ba697cf03945c445e7835a179a5ebca43134a0c520c2c18503050be6240870680c70dcc5b3405d80c6017417c4bd5949a008c128855497a30ccc5eb4bc980720fd419986fc978f2914628868317290ab62c382ac978b083c0fa867296b302bc0528b58896302342584bc382d60df2304c88309150846108891e882329341748af90c1217c42cd4407880e104452d4103820629125d7c7bf17a92eb63e089d116f92aa63e08aa88fab07fc20189208fa7294422888ef06d229ba0e2c7d30faa2fa46bb41c383860714062469d97761a72519ca330f192e9616b8a4e8e571d442a989f10e5528ce1288a328bff0a5c2ff4ba18b0615fc58b423d948a043411e4b9f833219e256ac82515a921365728b1f109a18825ccca1b16ad2e5662d87f4945b22f42c08a2c9457294416d845492b7286c3f3851f16ad13ae0d884ea843b06946af420d841a087452d44c98992293a3d8ca4f11c628aa109c9c304251e6e3d8879b17a918664e6895a8297052c0c745eb8bd61862349ca5103622d9a346cc6518ce1a343498a5c972302945238751177a151c2eb8770959b))))) (q (q (q (ReplayFast.packedGroup 6 0x8743b2876d013e015c1f686290f82297c501856d132a264c4d386c709fe21bc469886284cb290c10e809f0e7a09163a886291482097412283ed0eda1d942a987c114be15b44ca8993134e0c5c4de8a2311a62ba4303891a848b0d2418b421d8e7a293c10e82db08ca042a10eca4304ba18a42a982230ea2368439d81b1030e0874122826508f62424234808d028a0eac2b642659c4e08aa122c7dd01f2154c33587510f5a17c41b68513086a3124295421d8ea2154c5218629149e097439d81b1030e027c12289c31322088c0fb8a430aa6015c1328a410446293c521825d0ea2154c31481870f82087423d8909126211a4046878f09a508767138e7113860ba40fb8da11baa19ac629800b17a62f9462d826b07521f2c6ab8bbb07fa329461e872f0e02385c04f8e471b66015c4698349123635ac105851f11e6150404684e509c202b45df821313ca1adc56b8b21179613643f5842d0a5a2adc5948dcd043a36ea132c4d5145230bc05683ab015e147a122c1b104ba027c335831711a61eb42a98a410692270c3e089f312362d344ef8b5305921e3c0b5816d050a20a41338bc30bfa2e2a115ce7105d2375470b8db30e021ff46b5866b18a6002c5e98be518b609ac1d487cb1aae2eec1fe87f11b021f5c26c87eb085a1fe407c8c3d0e5e290c2a9809f1c8e1d4402b836d0a2e159c110854109ca14b455b8b291b9a36ec3918bcb15ae323464b40299b6605dc0148b29191a373464b8dbb15ae1ca2110ca4105d215b414584ab090a12043bf8bfb092a26140b3837c84271204142866d08d20992105c2e9050e039c242820b10be05b4555846d1695061e08880fd0f26196c5208bfb01ea217c243413185162a5a082c11101fa15ea04fc73d0282041452685af0b0e041452681310ea2015c16d87df1196061c521822b11de0dcc1ec83790b3a1f044e1835b127e275c502827d013e03dc31c8831116a090c1108a4105ae0efc2a689c90c89027e2c3875100ae084c0d888f511f204e4559809f097508ae0828a4d0656061c52183f511961f7c16d81310cd6088c3a880570d5224544e188e10f82246c4e4822b01ee18e44be8831035e11f43a984050ca2175c1698a89053e00cc122872484571f0447082db04262e0447c894103622fda0c3c2f102610416098825d13e2154c33582230ea2015c120822b1486106c24688ef06e60f64082859d030e1f044e1893f0c8a0a3443f87d5032a0c3c5e48ae1133e16bc3b889010491123609882410456106c4f885530ea2238452183f50f82270c02b813905ae1dc407a8a67111a06c43c98c330f2a2d440bd441b87462a0a115c1310ea226b2098c40b0262290c527822b10d2015c09c422b949e04c412e866b00ae08ac24883190fa20e2a205ca4f06d20fbc622438b867e2a92115ca4304ba0da43b082511896091c2a98317150604e418c8a4105160cc4149827f036e1eb45468a7102c504c6527836907de015c62383e7188a008c098822b027221a2115c05706d210741f783e7004604c417382e904a2312c3e0824b048e154c4e1862904461d441c587c10c5219ac3a885830afe2a0c5208b11051612ac2e7813d0c1a2fcc149836d0cb6194c18d851b045625ec4698775091a09f40b6438b88161a9c5018a4116220d3c14380e701a612145d880ff015a0e2c141440b85d21f042a9836907de0f9c011866b04461d4402b81b103ee2a34205828710a230043bf8bf30526261418d822d11a60db428d877504162164246440b85d2266c3e0836907de0f9c011824f04a2154c205841b138619ac111875100ae1214446810701ea0e0c555818d010a2d2c03e8a9b0636234c43a887b085620f44b885ab1806236a1c5caef07152166240827d10e904c61288247049e154c18b88d30be20c64149877f037604c4228810108da2c0442c859a9897209c5584c49828a112a623ca4f06d20fbc12e8c4497471adc62345118d6e14425b5c08d0ae5267e41382e91506112c07385f1154904161bd810501fa290414b86d5156a121c52685f116d50ede1db89469147290c451899e8bcf1aec52641af93a62e8a0bdc1af02f5027e520809f0bce1e4a600ca4109fa1e4e082879297031d4456f81b111722fdc5d14899953a2e02328c77b11322aca2f1c11101fa1942281c03913090d7e4608a2286bb0d741af85e30a051c3e4f888e10bb22694369870f01951246073849096e32dc42274abd991a244c55e4ad7994a32b444083d115422b0e646863e957b18045508ba893771d442a980d88c1b044452188a30c1926564dd89a1132927ce4e18ad68b57041407e85aa855b00e45f982ac91cb20b439189f2892303f4248487186e22b0a3c9c0fd0b51054e0a9879285f72934127846505f51246248835c90cf239458d43b7821e191217bca4d049e119417b43af875e0edc0c24863811a26ba420c9f110e21eb20d2cbd3056a323464b8cad148e29040d287c3163e25d210ecbd31aae1c8c2278bed043915265208a430c66291447588ed11c2293c528851f0c6e21042a48a8308960ffc14488ef052e218c4348a470d5a1d446008319066a0cac2fa87710f59210652183ff05122104520829710c5138e2e7886680d706c403540d19482022406884e08037006c00c8a4108d6138a4c0c8cb1301184e477863707ca2642057c0a7015e) (q (ReplayFast.packedGroup 6 0x2d7c2f784a2807f0cac5f78a40806701643a880330a8e161c07986291486294400386ad0c621e4c0d882190512270c22780f7007e0cac4328560807f293c470803e80b30974526403f8f8220c42a088f3111605da019c25d01e603dc003844f0cc618a4521812d14a2286c2c389810ea20a043de800106561f7c4e1868900ae016401989c30fbe1a2428f832b14a200fc12887a0807f0a7c14c82af05560b0416181890322064c0a8803f1242117c5c98c07047100ce14087bd0002147c3ef89c3119620c448d89c90f3e163c14f829905960b3c168803300b6281426a405b94a2220c22a845f08c6089c3a9805b0506021c02e84168473089c1da4059865629445278465049e214c432805912b20a7c441828f0646225c44d86bf055628140b6410b8aa60ab2079c00700ae03cc05380a501f2039c2868509067e29042c38a1b14a21d440d889c30f8a0cac16d88cb0f8209744ae810b11c224643e3851b133a18c44d18323068a0d2c11c81af1282226c121410b8816042a19fc25d1499090e1b285a2847329445028aff08aa0f645c9818881e7286c3a880070b0e1d2c35586ad0bca2ef452888cb10620edc45a88bf01e6102c44a879b0f420cfc334866113a2142c1c882a90472090c142433f8ea2001c2c3874b0d5a294435583b701e6102c52682db1062179446588b5067e0c8c0a08bbd043206c402b88310f3e225446585e513860bc45438a4305421d4c15583a481e703cc2be810a8a37049c0a08a430fce2fe228ac059149913fe27e8c0488ef08640fb424386ca11dc12144d5906222540d744bb87161c14440448d91d62ef21c5c6b7071511de38d8784889f1aac31c87c4884b154c3a88bbd01ce036a1dbc8cb0bca2b521d2c7c10bca20c44e4880d0f3e06bc14f8a0517ee164c14683b684fb09f462140078e6a001a02dc27f0252041c02d818c85f71ec413f426b949a154c3c6870711820f1204fc2db08ca281a04bc5f90509020e34b8a42800f001c52840598656093c02f82fb0c9a020c14f40379482022402c84e0800f027c3a88037000e025c526855313e20fb4120830f0c7a15b414085090e7a1f1c3ff82d70e2a1b6436b86d082ab1cac2a98751153a0b5c3f0815481b71f4406d42458e56154c3a88a430c52298c3874097848a1b52003c73d000d01fe4dd8a42800f00dc2278a4d048227c42a98223013e1094122866b0ea2015c47089c30f821b9403f810d030a0e9404b873701ee001a04bc2230f8e1fe40d8873b0af22424358878f0f26023404b407f9b66113c52687011b4219ac629800b17a62f9462d826b07521f2c6ab8bbb07fa027c01b842513c623843728c3f0e5e1adc1c58b2109b21fac73889c313e2154c1228dd50ea21ce472387c70bf61fc43fe8d811ad62f2c3918dbb1b9a2ca42198565121e1dc2003c639061e112c479800714820234128829717ba30e403f8318889f09142d7442594862384372438b994a32b456183d084cb11dc1a58a0080bf093c232805e848b00dc04f88e10e7203ca115c3c10711042e526832b1436293c23280f3138623bc47684250ada2a1a01bc037149a16bc39c810b11de027c0794075949a0cf403a82f68217293c01b8a4d08ca0b6c085421d97522a843004215994a2af201bc037024e00dc10a82e705ca29fa10aca43042a027c39e8244842b00dc0938a4f042a0dbc01b821d05ce29fa10eca43149e2ae41b785530ea2097418b88d30c5219ac39e873b03ce277c53f87d302020a2407c8b9104ca059c1be87930a31085601b8127006e085417382e514fd0856521825d0aa6293c3a887ad021611940a287d106320cfc057844b042a10e45ff41bf9abe2dc20cecca51aae2f2c47b844f13ca18046af40db8e9a168201bc037148208742a98a4f0ea20a5c37986db10d2036c60b88ef0f5a1b3206dc3630f5a1b3201bc73d149e087412e8037148206fa01bca4100ae1d44111866b0aa6087412e848d1baa39c465289e317a6314c5f28c5b04d608ac61f872f0d6e32b400583a90f96355c5dd83fd149e0e1c3a983ff0e02385c04f8e471b660a5c24888690a2a1eb46d08c8d0ee21e3c31f80f514b20f4401b8b2109b21fac216819d1ad62f4406d838b063106766d08e271c2e293c6d98bcb0e4636ec6e686b516521e5c55b8d730a5a357c12a819d0f85123652783ff074e04340c18399011e091c3048a0c84570874527825d045606fc520422b84ba027c1158a4088fb283443441bf86de23bc335822300ae0a5c29188691106278404583190d7e105c1988475037e29c40c6422b8c52154c3a8829710d21eb43b881450c9619244c98b910ada0c6419f8524843b293c04f8a430c520874477836304561d943b683ed14be11f450d8a15091908ae39e822a891b280c60b87c10ada1bbc5a9860511a61b1c18b82e90f9111f652f83ed0837270c3744265863217c41998ac6845708744778a43013e270c571826505b63684520873b04ba293c10e8371090a0d8c71385530ea22e5c0188793045509963a88a4f14860874477809f06c609744e18ae30ffa35ac3358c5300162f4c5f28c5b04d60ea43e58d5717760ff43f88d810fae1fe46ea87c11ce230f439787010aa6385c7238db304462e4436a85f11b4213643f5842d0e7606c44ef8793158e04040b38028843b1cf413282e91486) (ReplayFast.packedGroup 6 0x154c019805710520eac3ea8a41011a26bc53a88d313861f040538ae7005223bc4c188e112da02444e48a4f04261fbc14b82d51082081a014c751000e00cc02e8a4d0aa6002405286ad0afe20a41d587d51482015c04689af11a629d405387c11386086427081b1051202d46d08dd502ee025c172830514fe1d6c056879300520b545ec40298ea2154c02b808d09c202b43c981b1082e01845d389c30f8205dc50a8a191ad62f4c6ab8a431152293c02c87011b662f9461e82b5177622c45b087cb07fa1f5c26c87eb142a290c50c87510362270c3e08177015a22a470b842d177e2b9c738823f12e6391c3f7802916720a141e789f7129e149c5f14059812201643fb827513ee22842938984812f1f044e18097018a2f62053c7c1138606c410c874b1122290c2a48631052e05dc3c9888b149e21a4062403f994a2e8a004c00900ba293401f8a4f070a23844e187c104820a042848898807f00cc02e8009138629342a9875114061f04520803f11d61f744138c4b00fe27d44e58251050a029c079816d11a60c5c0698848814f044c5208a030aa61d443c985ab043e0c8441d8aad012100fe019805d0012293452087c11406270c3518553000e1d4402b830f007e0584053828701f2160c07385090e96087c07b82e705ca0ba453f80eb069e030c43180ad11a601644b0896d05aa131a07bc5530ea2036a079c321069230bc47440eb940621bc2ee84810bde1c2201fc03f0b062a0c5208b1105160d242ff8a42807f154c3a8803f05ce0b9407580e717e604c414040eb94820c841a48c2f0b4100fe3ec8a4080130174526803f0012293c12083a31505034e1b48b04819b125433685c4818b1f044e186bf169a09a204bc9c90b8e17c44744009807e1f044e185830a3e290402e8a4d0066001c3a4808300120b9c17282d514fe290c04b80b91896106c1288369186d025e52182e505ce29fc17481b10e8a1d0452082250b06147c526875100ae2a0c14584ab0932138c2e78485021e18340228b97031a0db42408bf30a262464066865b086a26840cd869b04d60e7c0028263050630245b2400980ba293401f85830a3e270c00487fd01ee2122004c1b10e921d143a087c100660c5c5a68097095606c43e089c31482089402e8a4d0aa600cc003875100ae0c5c22686bf169a234c60483df001213bc080810f02fa023406781d10d9211b44f787ad13d21f4c1b487f10bf617c413788e90a4e12042cf82950922190c19c83c4812f234c03f856d089605b2041c8d112b901fe3e089c3128207d41ad406980d203aa02cc7c116a6270c406879312820d6c13381f5050a05b40b3844b01ce16a201fca4100ba29340198083149e090401f87b300fd00fe02e8a4d0106293c12089f111c21f044e185530ea2015c3c9803f05d22cec1d181e30502120414280e712a616a201fc05d149a020c01987510aa61e4c527824100b227c406d85f1084a12444ea85a50da605cc01f40838066017452687510aa6020c120809705aa01fa04bc44d0f2627c447087c1138606c45a686bf062e2504469890502f61662041c0330432025c3e089c300ba29343a881b10aa6015c04187b317f6290c314844d05ce0b94174848514fe2c3c14581070a7611dc0c3856d01ea02b4067832d011a234c104408381e60b941738a7f05d2025c4e1805d149a154c003875100ae11f452180c50c520da43b08251156204f407c80af00f20b941738a7f05d208643e08057050e039c2868485020e14ec0c683830106064a062c0f305d21d4402e8a4d0aa61e4c10c89c300ae290c31480c511a61fe446488d1185e0cb42d280af0b72147c02d8605078a143a062ca430c5203cc17282e714fe0ba43a8805d149a154c3c98219012e1f044e181b100ae04b440680c511de147c14380e70a1a12142d48107031a020c24089530425031604b87c113861d4402e8a4d0aa61e4c0798a43025a203431482e505ce29fc17482190362015c02d86e30c0a2b8c20089a714320314182820b0f82144c1aa82210a2e159c2898677043202340bb837d019e099c063828d13a6034c4fb89628443040424a826116ca21fc43c87f71041082e1108287161e082a110c6290f82270c02b836d0cd2138c1ad893d07be0a044fb8b6514f6094401382a10532148440c875902e101fe1878751163a2ef403f4209901a040413084690c2904f628f8a43177a0a0409e889083272d2c0b6413d92ee290c1458499027a2fcc066412d85ca0b9c53f805701f215b4110851f0d56138c28c40f38ea20174526855300661f040d88b4d062e234c5a9879301b617c407385a50a3e059c1ad837d0cd2146204bc05d0066025c0798a40812f025c52040f386922f3c079409780ba2934527803306920c8407b875110021ff44e185530f562f3c61782e705ca1694552809701ce290c53a8aeb0a3e18a43028ae3011a16e450c8a1504110316617832d018a1694293808d092504a652189a50bb20bb44514035858a00d207bc611083903ce52689f10ea2154c1908793069215dc6178c39154a179c3ce80e70f01025e1c3812909e9021e48b809680bb294416d803306b1016e39f8743132101662868788807f293c47084c4806700cc12e8a4c806700cc56480070066294422786a30f8a03dc187803f0a3e1f9c4e187bd10ae232c5018831182e))) (q (q (ReplayFast.packedGroup 6 0x11c00d80c9011a070446989df10561252009ca4f14822fec243837103622a34112813b04022ecc0fd80130aea029409e40139c8e004c2b08da11aae2c8426c8d5714820c846b58bcb17f6121c09d8bb303f606c452780130ac236841b8885f044a080454680ff020e36cc73883330e02375470b81c91056074423c81d3155e0234391801b1b76055435c8071111d074e6d98701140a11e408087c9155e234c43f8723111e36ec5bb86b883a339c452082250666355c6ea8a4f0f46251c1c1838102aa009a0e4cdb31ce21f044e18a41044a35ac3808dd5149e2e4418e89df1006040402b808d01a2006c0aa40a5868a08da038c34509e501b652087c1148618a43a7833302e600bc52786a3140606c45fd848706e204ec42f80f5010a1b845a988d111920c7441581d08007290419089c302e6290c3a7802f149e0d8c23d806d05ce0b94052800303a60b94415810d08f60d8c3e08a41044a0ccc0d98447110607d40268a57100a03443fb859310fe01c40e441d38f462fec53f84871766217c05883830702057a0e4c495011a0722079c8d114321dbc4ae40a582e62904036882b06421f044e18a43066603cc5018a5f014a31020e8ca430626021438886e1129a10ac3e44173949a0b6c1978318805f29440178630825b27143198998814b1f04199856d03ea2e1a036c333063101a626c87ec80731b1c439402f948600bc4d2874f0bb218a44aa89bf11c2270c17f80e90fba2ef401c8b9b14a100e652689f1007212ac06585510d9100e64f88a430c52270c17f87dd137e03a45de833311c2269432c874f0bb225544cb844b0a96081424080cb03ea30ea017ca4114a2074c0b98411005e27c4199803907ea07640e8829b00121f0409688e1138607d4402806d1006207c0348369121a0ecc412889d11b501a603487df014907d64658c1082e705cc52841e592aa22e43f7828482e713f419981d31486150c00187c103ea12144e1828b02e61ab44428c110ada200a0b9ca43134a074c2a189c30f82000c19985d90e9e27c40f28c111006263c470817283eb290c17887d083cb0bc452141d394a2074c31841d9806e29420e9ca51149a290c17886d483a3221c540837b1421073e46587bb101d06d60868690825b13f427f812d00d306d403440df85c22b7a067ca41008e037c06741c390e2293a0d2c1b906cd066e2bf83aa831f11e4114418d94a20b6c5954187820a06920bfc80515e6202209cc04d027105ce4aa8be682ab385c1fe8b2117961364609815482df22043828ad682c3189c56041559c2e293c5d5825511c904f61f7898a801f0dec007413197d22fd2096c2e3067a231c13f412982521e5a095ca4f13e21de4445889e82532fb415b4125963e04144ba411386e22a5a088c9c504b104165f185b717c103f631989cd0f8d03e631984be81ef18a44d38a15132503ce3a780bd01ca1dca075cd611ae60fa2010ccbb14ee32e200fc021003e2eaa069c0bb017a236200cc0d501ca236200bc01700322eaa061cd57037d02d631f8ae50599029619984b2811312040664037882a0dcc0958c308053103403d4003800600a405280c30052000c0528089006e02d2044c0290f8200241b184cd0006280c3518a410afe160c0528553000e1d4423d810d044a122c358846905aa1b3452182450e261b843148b1103a603ac3e48c4b01120304082883b04a210040b740c3949e0e141208a82816b00a43e089c30012000c35185830afe147c05285530ea2015c1b18a030386234c5a986e10df61b34042894308da03d41154037870a090454140038052160c0528003177a00dc0618002806f09045274003836200a405280d3001200a45208939011a11ec0868a3d00ae089401b857f014a154c003875106c61afc16a846914861b343b88629135a05140ec80f5138615b43e080b50006041414184010779034e527844504822a0a014c00900521a8c086847b0d5a1aac0d980a50aa61d440618a4f025227c41208bbd050e14245208a3d08e221545b386b102fe2cec0928b8905760dda062ca43187a279461140c380121a8c23d81b3014a1afc35686ab0ada270c3e0810d000e1d4402b8a41044a0b5449c8a3d128e290c0468629016a000c08880fd0a12298c082856b0cb62ef420080f5189609440b840b58ea2154c1b1847b08d21afc52082d51486011431486b1099a134c2408483126227f44fb878b092a230c460825111a6034c37186cf129a1c742cc86410672149c06440458e42174c2cc40298ea2001c0528009036202d410c800908f602942a9875100ae0d8c35f84690d620b9c172878f0d9a1dc453f80f500520ddc0bf877f008a2fcc0588985154a1e4c2548c2f0902001446984c30f222e0c5b540b5949e09042228a41016a0fb41e982810e96142450c8a1502a902d64f88553135a02d43648a43075a03d4093829706ee121205ac9f10432043423d855300ae073c4a389ad1486049c2bc818f0d9a1e4c3ab8194814f11a424140a5949a02940048a4d05b61ed447784d10d5a1aac4e1856d00b5029616d81b10b5e0864004810d000e015c5b987c51486198c1d68184813f0d8c04f409789ee369a02ec7930509016602b810f0cd21412019c1e516d900a60d884768013294402e8a4d00120fb43a880090d5a001c2bf81b104320294144805d149a) (ReplayFast.packedGroup 6 0xed651b83b487fb06c410c890887e3290c4d2861f16dd0fa643e887910661a821e8ca43134a290c4b485d505090ef631a8db707a62a2c1de89b907b638ec1e84205905a08121eecbcb0e4626a41f1882d03820f6c0b983d30c6a2ca42178dd51b6e286c32f8ccf0e2d082e2168b290c6a07640cd83d30415085634a821504c108e67208238833738fc0cd43d39c7e08e21e8ce470995070672381c0877b391c23341d1884e07421dcc4d903a10d9635b86e6864b1a8c19241598a3e056201ec03d1481035e06b8a4682ab1acc0aa42c5858a157a188c365148d09963b5831081430284523400d934e003200ac41f04c9003e00a800e84ff108c0fa41c3949e0ae41ff81c304fd0ede4128bce86ef1d44526855313e21cac1af8c2917420af21afca4d13e2309a122c7df06ee091441842f586e62512148ca470aa6230c1af41a5949a0fb452387510d46154c36e8365048227c45358b3b08b62a0c2b682f50501058e521821f024e07dc0ff821106c60ffc0d283b70bfe116423f834b068a29c42368a370772058c206843b05220c62056c75d0a7a142c50582bd0b9e02b445b43bb857212143d543b7852e069424243b5953620e208dc1170235017e50c805e876704d461843ad88962a0c5254129951636dc6d3812909ed0e9652685530aaa02bc60e439f8ea229342a986cd0ee222bc3a685f48713290c52689a513e20c9a0d5ca4d10161ac461441a7949a05142258b4681bb319463381a70355009e1508027153e2074141880501ba213a193ca4d0aa60d44177848285830c9c16041ad857206b21c0c8b706d90df6362878a816b32944a48283016a2fd21bbc8bd11961f7c45b88b4848b232c122436b94861d741b5423d847a29121b6c4f911bd0bd617a828486d718ac58e405f91a2017a1b3c357001219e21b2c9f10f1d0d862f78a031296270c47088fc86b32f7c5d443558de2307a1a1c73d0e8e1a942ca4125977e10c464b8cad11020f4409287a8830f2f4c6528bbf0d3a323431f818707b908f653f823c85472f4c5208b2305450cfe2a685b10b49011e0238cac867b2dfc142430f949a1b1c1874339843e29fc0f54325940617dc3b5855a864727443e083910bda23bc5fb8ad2864304d41f880230fe90c3e1e287868607117c23a8454841b083448f8a5a825b238409642ed93ee27f452e42e385ca0b9c53f881082b30a042b6815885c3234c1a4816c848f091c1b5876085bb127436342d985b20cac1914041948229d41a4804085870d1416142d1821a086423d894680a7049c0298a0c859f059c24a42cd84ae0a12165c30703910b161f7824b057e0a82161c325064500f6159803d05050b061a1831a8577051c0a488e6856b098c38342b394820374598429f98a229145218c3f0d3a0a7a0cfca5108ae067c17382e514f10a7e31f89b5053d0abe6b588431796030c3918ba900422962075c0eb1b4d0ab652289cd0c3e2b6a155cbed0a7d0a8e58f853e853f2efc31f83bb0f5218bc06a8620852b04742d44275868a0c6a135c50d00e109a654584d706061abc42342618d2a30aa12cc3a90d79000e0018a50808b011458942458b0a2b52098c419026102a641280a8840b18d4723820484871184159400d94260032065c5d9134a032a054ca03015108fe4d289ce842b085421842399c8e1a1a115c7df14dd08a671f865483df20d422940ab8a3e01fa03ac1190139003645d875f0eed000e00180751482087c0558075001a290409d8a10815707bc0f581b91482087c1a48b5d090a2bac0558b0a83cb21ec26140d7948617644f889f903c902a63e088cb10ed01d60018a41043e01d40a084ae80eb000c520821f095e270c0018a410a52290c09d813f015204fc09d848500e902a652788e10d32121a050c70d082501d60d886bf00ea08a40018a41043e07c40fd8b4d0b8e270c3e0807508ba1f4453e88c5104a303402b8aa9051e0d3c046846b01ae02a405589af04960b2c05083f7054508a65a685c713861f0423f8b2700fe1f44104c825181907965218625134a079203ac07500060504520821f095d050e71f8e3b033608241ed4075800606c4520881100ea293c52080030a5208a40a18a43134a27b203aca4d05b62934001807509ce119409f8b0f03621142114ca4d12ad089e393881314d9089637b86f910d5017e3b686c0805f2a9c0424003805e0974001402f80be290c526802f149e214a110c36314a108565188b94841705cc15340d39b6e034c32f405f94a200bc2058003143618a452682db065e00bc527846500be270c3ef8a8710b62a52104c65502e508160e08e3f07b61a1c0b94201906e076425a8e2683a7386c0e941f59aae2c820eccab7105d074e55b8e3083a336ec3f941cf9b76373a0e4c8b10f95002e00587ca838339c441f419b9ce213b20b9ce71165d05be477864482c32ebc14041558a3e270209ec6ad033502b63ed81ce80bf017c5264045808a291a052c215148d01c62c1816080df0e2452740118182185a006c00d002101b63f185e0808f10c450740038006294200dc2dd00dd004e1b084150279000e3188bd3187a0ad46468c9717ca2d844ec817311621f2c52186290e9e25ac520802f149e000c713806d194a32b40d88bfb090e0dc409d8bb310be03d4009888102de32e4010872f015a314c29e89750902)) (q (ReplayFast.packedGroup 6 0x7245dd884304fe29243e08d6b187a1a0c4e28175177e1a545dd88430c3e355c5e58c3d194a36cc3ae89c5149a154c6d089f1161a26942ec80f114c2032c2b680d50be618841ef83cf0d7e11543ca88f71c2a1dec21f89a9085a02345948b5314e608120baca4f029e2d3435f8c5108f60f7c27786690b8500fe5208b4f187a06c42648db31baa2934380841d0d062f4c6d08ccf007e104c0ba88e1029e314417185f082eb2934520803f08261f0419a841d169e06c461e84c91b663754380868317a627146d08ccf008e293c0a78c5105c60c5c5a686bf0b6a0b842f683de825315b45bd4047918623043ae861f01e229841c784810cfa1a0461788d305da21d201fca41083a2d3c0d88ccf0d2a13245dd8843065230f46528db31baa2934380875d0c3e1a0c5e98da10712385c02382c70f560b8c628869d007e0714524842d1aae0412023c04714822d3c20e875d0c3e271452685530f8205d43e0804714822d3c10d841d0eba187c4e28a4d0aa604a4477898312da306c193835108da12045a5886f011a15642cb809082530a2420e875d0c3e29045a783891c2e37546d08a4d0e0236cc5df8695036213245b081c91776333c421827f149210b46b58047149e30f4652868317a6355c0ce833918a204a20cec0b70f821d7430f8389138a29342a983270a56269c4b987a7183628942418a1f0bda27f420888fd029a26c20bac1750a3e260c4b684f908521434193859f0af609b440189ef13d2234425b41758f8210743ae861f14822d3c1c48a4f12ce086c0d88c3d099236cc6ea8a4d0e021a0c5e985531b42333c0ce846d029e31441718175062e2d3435f847f11a610f41a783df00fe274c3348bcc833b06c420e861f0eba29045a78389149a1f040238a4f0aa61e1c21c85cb064e269c4d089731836120c0bc85ed07be1afc171851d04f61b1c38c8598820b2efc34e8dd5037e26a4594837f151636dc32f83e1056e2c7c082897517ea323431f414f9aae385c5df869516c207245dd884304fe29242168d6b194a04a634e803f0bd206744f389a9165204a41bf4047883a1d7430f8a41169e0e2470b8a4f0362333c5df869509922eec4218329187a32946d98dd5149a1c043418bd31b42011c0a782c70aee1eac19882e318a21a7401f81c5149210b40e9846d045a23bc5468469160e11ec7138d57040108b65268ccf14822f4c20e8dd51b6632945a78695036213245dd88430eba187c1c48047029e1eac1718c510d0630f434e803f1c2e36843808329038a292421681d313de27144c8872d1aae0e720a7ca4f169e30f40d88db31baa29343808683138a333c3e0814f18a20b8c18b8b4d0d7e234c23d84ef083607a62b689ea808f10743ae861f14822d3c1c48e17149e06c46678bbf0d2a13245dd8843065230f46528db31baa2934380868317a6368402388ef151a07a416385770f560cc41718c510d3a00fc0e28a49085a074c2368469160e11ec7138d57040107a60238289083a1d7430f8a41169e0e2452781b1187a13246d98dd5149a1c043418bd3199e1f040a78c5105c60ce45a68b5103d2048a100ce17149e06fc4d48b2906fe18d454582011b6e070432f83db07c205cc15b83d307861e920e9c2c70eba187c1c48a4f187a293438086830aa636845df8439064e10046ab81bf13522ca41bf8a8b1b6e197c1f082b7109a188460c8bf30395053e70b8da1177e1a545b081c91776210c13f8a49085a355c6b58a4f194a074a091c7c1149a154c193896f18363082023c289083a1d7430f8a41169e0e2452789c5149a154c4cc89910e5a355c4d3839d0246053c0a68ac711be190c20880470f0e12544f4833911921fe44a6822d0ce1048e20e875d0c3e29045a783891c2e37546d08a4d0e0236cc6678bbf0d2a06c426483291776210c6ab8b21149210b41448a4f187a32943418bd31ad6048c19c8c5103a5048e3e0841d0eba187c5208b4f071229342a98787008e23444fe886b02462b1c15e850e88231f0446889fd10d50e7620e875d0c3e29045a783891c2e37546d08a4d0e0236cc6678bbf0d2a06c426483291776210c5908a49085a30f4652868317a627142a982c70f560b8c628869d007e06fc4d48b2906fe2a2c6db865f07c20adc3fe87fb17c62f84082860b0b6216ec2dc88fb13fa0c3a0e9c69d007e17a40ce89e71352074c59482b706fe2fb433d433983620ce4171836f0f59011e526887d10f235ac70b8dd51b421c045208db3199e2efc34a81b109920ca45dd8843083a187c6ab8b21149210b44e28999134e1cb45278b4f187a32943418bd30b1a1e0c1e78047007e06740e98bf5191a1ea21c7c5d917ad0e0647583810a3d005e4f389a916520dfc31a8a8b040236dc0e0865f07b6005c0b9860f07a505e63ae85d30c8e05e414242a7917a16042538a2c84d311b4527840b06c60e741c741d39b4203ac6db81cf1652074c11cc411018e09a20e9c1d30402070411c82a6883f1a34449861c883b29445218a41169d03ae6b580ea882b29445a7437f949e385c1bf4413917a0cd42bb44119b42293454587cf04d335ac13443c9973e14ba1bfc1d3040207041ed823982e60f4c11c84b51c4e26e2179c37f11c21b7c2b684ad05e50ed61ff8e371c720f0c27983c9076908165278e150a6e0812206c4ef0895102e4f884df08d1) (ReplayFast.packedGroup 6 0xdb2032c2190276041c032853a803b2944065801d077e2902065c0cb003a04a452881b1029e064c0aec4650f82232c3ef89c305b62d34593815d11562b8a065c129029e270c52880cb149e238434c81b1102229020a7ca4314a22d3c520410d8432049c3a9833b0362043416883af09e206142c981950732065a094c01d065604a209fc07f13a623ea065c01d027e2914065823f149e053c477818c829f2914065813f047e293c0a78af7003a29440d88beb11961f040ba8a41077e1f045278465036227140b0836302ba2814515419386c62d9a0bac2df03de20c45a684ee82c31f043498bf702bb01fc0b6414f803a2914065813f047e293c0a788ef0319053e52280cb027e187c115413f803a0cac094412b831a293a094ca5105b60c62065ca4314a22d3c52040b5997232ec20c80c1044d025e1f08096807f023424b401d803a00fc2c285810a3e02d44e187df11662b8a052c5b908e500fe00e8a510362293445e80b5104a154c3ae82bd02462b1c520803f148a270c3ef88cb0f8222d45ba8b63014a17245a6847b019601fc01985d312da0c52091ca4d149e276c35d4105949e238409540b594a2290c5208b74803b00fc522801d14a229043d580a583620b8a00ec129149a00fc5228a41003a029405a88ef14a2154c0d882e3062e277c3d688d302021b8437682c8816b290452881b105c60c5c4ef88d302021bec1ef40a5950a293a00eca51148236cc01f8a45043e2f4c6298bbf02ba30f434e8d6b025229343808dd50d2a08545b081c91b42333c6528bbb0362259c5b1884305c604fc13f83171492234c0918b4d13be11ec713801d177e1a5410a8b6103922eec421827f14922f4c34e88e11c2e3234052842d018626a4594837f0c6a2a2c41b8db7038203ac1ed82a302e60f4c71b8e390c1e0f341e58b850169007603f81051aae27c45e58c8d014a385c0a788f7085a0072082ca4d0f822d4c0468da10e0236cc5df8695042a2d840e48bbb108609fc5248ca5187a1a7452889c31ad637542a9807f082e355c5e58c8d014a23dc4d48b2908660414414882702c21d744d285d906d61edc50e8b6882c300740a741059b6630f44e9895f1672236408284fb15d9048e34a8bbb10863294528875d149a1c046d08a4f1c2a276c4d285d9085a355c4aa8bcb0be223dc4d48b29040a389c0da885503550076091801d15420d520aeca5114822d3a094ca4314a22d3c52041239b4203ac6db81cf165208e41bf40d581d636da065ca3f1671029e5278b3f0f7e280c4e2855309b629ec5c68251078209a4184404781aa293201fca510362293401f88bd083a011c52f8ac90702297c56487e7047e293c45e8a510eba187c4e2855317722b8c26d88b306da237c58881610c8e2cfc12882691595011e20e803f008e029a064ca5f15921f9c5278825117a29443ae861f138a154c0548beb015a0564588851f050a2cfc55884db0ba609441348aca814f290410d8a4d104a22f4528875d0c3e27142a988cb0f8202b405380c9024623bc47688eb048a25b419383510195048e52083490fbe08fc5278a4d117a187c4e285530456136c4598ac711be00f45f98c1881931f0446587df149a22f44128a4104361d7430f89c5019223bc47688eb048a25b4193835108da064a064c7df047e293c526800d117a187c2a9822b0d9e285c4598ac70f82232c3ef8a4d104a22f42a98a21118a015c136830f0b7203241a7830d1699032e0f08468814f232c412828f09621204336806a808f29045288b74807f2944520841d138a293401f8a5f008e0ba4414844b062e234c1a487c10251011e0d880cb083a1a0c520803f008e1eac17282e702461f9434a8b61187a0b8c628869d06ca0724667884308461d7430f8a4d08260e2470b8a031b66375438089c50aa6368456d89231aae2c84524842d191a23bc70b8705149a1c043418da10a222ea40df89a9165207640e083db02e60f4c31a8e27124a11ec2f580a681971074520803f008e1eac17282e70246293420980ca82472934209875d0c3e27142a982b9159e06ec61a81ed03d620441328a4f02ae05744998353161e035624184811465011e01f8a03083a297c5208a4d0e021d745e989c50aa636843e0804711c22dd461e87e5024605d46ab80d505c617c206ac7051b6637543418ccf18a2323406a41238362290420e803f008e2dd43f28c3d11de29343e08a031b661d7430f8bd3199e067417183170f5a234c09186ed16a506766ea8683191a238470b8da1149a1c045df869516c20724628869d06ca210c13f8a49085a35ac38285111752030c4d48b2906fe2a2c6db80eb0a7e2fb432f8d5713cd035670b8bbf0d2a2d840e4869d06ca210c13f8a49085a35ac2888ba90186279c4d48b2906fe2a2c6db80eb0556197a023ca4d007e29043e089cb1406107452f85f70eba187c4e285530a9e23f40ce817501aa011c52783630eba29342a983df091611a41718acb15b6174c1428481056906760d8841d148200fc20a80ca82eb06cc3818c2f11a60b845c3856c81ab23c410d40cb8a9e1d7430f8389149e0d8c2fb89c5149a154c1ef848b08d20b8c3c38439064e2b2c56d8178807f29046ea841d17a627145268ccf0362086c5a784c9007e0ba4414831711a60d243e080cb11da07a2065cda1149a1c046d9869516c2)))) (q (q (ReplayFast.packedGroup 6 0x63406385ed00921fdc33a891b04e62324187418d8f8229342a9848109060a1443789e9067e16b45a5832d10322e74587418583621fdc40e881516ca0a1433680490d8d06063198751177a1d2c50a80f3149a154c4e287550302234c48d827104da0c3c34285ad0b2d06065de8a41043629342a989c50ea20c5c082813d075a1704096c28b07aa1214521813313650416046816701220d0c2cb40fb8f821372028c01d0f82009c52685530c6627143a888e1098227c407e8bb70e66016c39e805100822b740738803164a234c240831705d209244858770808329344f885530ea2112c1408b3b0faa06041424027803a293452080fb004e29d4046813d0082160c28f81c70ad9009e07d8a41003a18cc3ee87e3177a009c2bf8a830a3e17cc433834d07aa293c0e289de804f00743198a4d0fc61f745de81ab0f8203ec520825f0aa627143a881050e7a1d9c333812d149e05d40c683350be223044618c2f05aa234c1a5818511de23b44b7851f075a0d443ea808d090219b40134185803a1d9c39e8a4d0c6627144cc83df029e06120c6c6670e7a18cc52687e30fba2ef40d580f30aa627143a88755154a294c5f981ad140a0f7c1a68b7f11de25bc1d681d5011a0672082c633149a1f8c3ee8bbd035603cc3e0821b0362154c4e287510e9628544c18973020a086c0d882ef057a052c0c68297024e17c4617840307f2293c16b84850696083408381dc820b07242f888c1185e234c08282d514860d44240866d019a21d40a789f7096e0d9a0e4c633149a2ef40d587c10362154c3a88755023e294c0e48bbd149a1d543a8855314a62a945f981b105ce0b9416a8a7f14860c9c1a88b9707aa2c3c140846916961f5423d82cc83932d445a6847f027d010652680410f560b9453a808d027a104c5528bf3152e0a2c2b641c585aa290a0d6c1b113be06f417382e5161e29fc5cb4175938a052c200818c820b2ef4527810509821504140411f949a293c08289f10b9503ee5208a4d0aa6007431989c50ea2047c1a484130f562f3c17382e502ea160c2bf873b01f6147c52781c5038e2a0c11a878d090217b454886751486083c0d6893e82eb0074520811f06922f3c52684130362154c31987510eaa2a9415e80e90326293c0ba88ef11d6260c4b7851f151a2ef40ea83ab14a61d2c0468b070ede1d9c0ca4175803a290408f8a4d0826154c3a882bd154a03a40c98a4f06922f3c12f8a4d0826154c00e8751057a086c0d88633138a1fec3fe81c90e7a1d9c0ba8998839314bc5928088838f0a2c1ea83bb1485071608d88e90ce1065e0ef803c83270d245e78a4d0826154c26089f106be0a045a18482823f00745268633138a1f743f18bbd0356047c2bf873b1506147c24d828b07aa17cc4338a4307be293c4ef82e705ca064c242411f803a1f8c3ee8bbd01e61f045268a4104be154c31989c50ea2047c39e8767025a293c0e288ef11da25bc28f83ad03aa1f54046818d033a0cd44608c2f11a60d2c0138a05032d07163ee87e3003a047c39e8767025a293c5de87c1149a154c31989c50ea22afc4cc814b02ea23044618c2f11a6061423d814e835720ac22588ed0be6219c1ef8978804f06c454687c1043629342a98469039a01ac10386cd09020a1459c81d70e0e001413e83f704a2009c520419d83622a343b387c1149a154c3a8875514a606f45a58b07032a234c0cbc8fb0cda17b455d895117150656526855306362b4419885bb01c60a94187418d85de0ffc0a541858f82271409f827d04de09c449f8665100905d652685530eaa05d4502847b00fe095c19e4175949a1d543f187dd177a03cc10d81b10aa618cc4e2814f02ea12ac2f6807f075a24fc430808d04de2f143c383c500ae16ec2744175949a27142408483031a1e344f48279119205d452e856d04de17cc49f414b8a160af419a8c2f11a62de4402829b023a2612096c01d177a03cc52685530c661d4447089f1025a268c1f4824912161b2208fc7e30fba2ef43e08a4d0aa618cc4e287510e96260c08f81170296281423d813b00fe04fc3ea88d3050a30bc12b414b8ea227143198a4d0aa6045c3f187dd177a1d2c4c18a1501e61f0410d89df05ce0b940a7814b066a230461788d3027e27dc0c2848110c206520c2c7c1043606c443980cd011a05dc297867500d6015c25b827716ca13a45218a5d0a4e0ffc2818acf0e3e08bc0a9414b949a277c17282e70ea227143198553022e1f8c3ee8bbd0e9625cc4c181b10eaa294c0de8b0f0296234c0c68b2503260d420a5c751138a18cc5268553022e1f8c3ee8bbd0e96260c0a584ab030a0d0a0a5c7e30fba1f0452689c509021e340ba85c10ff22634352411f8c661f8c3ee8bbd0ea21d2c4b987c1149a154c4e28a4f098227c459d856d0faa041408f850b182a052c402419589560eb20c9cacf136506363e08a4d09021e3443980cd02ce09341424185811a0eb20bac7d507560a142e2824c82e329344f883910905053e3e0821b036229342a9875106c6102c546878f18421b343b88481185e03d438388d3069609444888873011a105c0e381d707420fdc0b841178a16302c23781170b51044e2a98751154a294c5f981130379052e4698c2e82771f04277856c81f729342a984c1150603ec1af4109884216fc084814a8253232c5d640cb8b0a) (q (ReplayFast.packedGroup 6 0xeb407a8085011a033c58c81db1711029e3e08b51164e04fa052c21911c206c452685530ea21f043ee8053177a104c61788d300ee0104255863901122c6a03bc793100a046414a4053949a154c1af8bbd0ea20af42228040808f014c4344025804a16ba019c7c710b604aa013c48d00b5009600e8633149a009435180270066160c0d54033949a20ac01986330ea22994526882715f220ac1f68a030aa6260c2f88aa5057a03a42258155162e12ac07a8a4f064a1ee40888b8d06c60f04131844300dd00ce52087d90121009e00e8a4d004a271401385830e9202dc4e2801d0c660fb428f89990802280c2fb86a30aa61d4407987dd027623f4179815504de293c07a822107821df4037825108da023c5804027803a293401283ed0bee1dac2a98633138a1d4452080270066104c3d58377154a0b9c1728a4f17e6011c53f8a97051606e403b80af01ce290c34483c90f99011e00e8a410c661d445328a1514320fb40234033803a1d445268553004a290401380330c66299450a8a1907da280c2fb86a30ed627143e08a55008e0144214850d04d62b743f0867914862fcc0cc8689024e054a047c6cd0e160a4203bc51f014e0a02028c7c1003a0fb450186a30aa61d4428f86e306b623f4200888b149e0d8c1e0808f04a2312c0aa8b1105021734521828b05c217fa023c7c1140617dc3b58633138a24ac33a81a30a3e1b8c47e8273041e14cc17087c9011a1a92019c2bd082603ea013ca4d148218cc3a88a6514321a8c3b58553138a009c01983ed14061f043ee87e30ada2c4414584ab14860c9421e85fe80671d444e28633149a154c3b586a314ca28640138983140617dc49586750f8223f43fc831e804f17dc3c982bd0cf21a3c3458290804b2934012802710561eac5204027804a00744e28027016e06c452685530ea200cc14380470432290420987ab00aa0af405782e705ca12145218a7f16820e1c0848049149d011e0198287004a00744e28027016e29342a986330ea229041a484130f561d5455282bd015e0b9c172848501ce290c0238c2109061cd4592404991c205c2023cacf043606c423689f10386293c125837101da00f2019c025003a271401380b7036229342a98751006601240238a4f00ee00044758a7b0f32016c59a8251034201444ef82e70226104c52040778092009400e8a4d148201dc0468a74809300743a88a4d0aa6271401380b7004a00cc3198049004a00744e28027016e29342a986330ea203f439e811703262902024ca4f009200044758a7b0f322d5c02d8b3504a21cf40d0805113be0b9c520821b0692104c5528a5317e6070c14e8a430562029428e40498ea229342a9803301e62ef45208077082602343aa8aa514a62fcc52087ab05ce0d2416081b1149a2c2446a85b901c2013c1588b0f151a2c1c1fb819513de0122052c33f065901de5de813d075a147c0e3404984a60a72019c2bd08262902012c01d138a009c05b8a4d0122009400e8751149a154c01380fb0f82290431989c5006609ac56e80e71486200c469831705aa293c47089f1176e016c10387710902242c1244033804a00743a88a4d0aa6009c07d8a41138a011c5278049017223ac53d87990dc6016c0308845006501265de8751149a154c07d81b11482086c07987c1138a01dc4618c2f11a6246c401800906c611ec4818469009101de5de8751149a154c07d80f30f8229044e28755154a294c5f981ad140a11ec5bf800909de200c40383ad11a6165c046885d00ee17b446b89e913de02945c540b78b0615fc28f884881231f0431989c51056209c18b88d3100614345de81aa80c3154c3a88755154a294c0288bf303590146502847b16fe01fc1424049844e1b32023ca4d138a007447084c10e66016c020403395fa081c3b885a90c8e0d72012c051149e1f0401381b1149a2714012882b16a20412012c051149e00743a88a4d0aa6009c07d87c10c662714012828704d62b740738a4317e6200c34488d316a230bc17382e5008d00960288a4f003a1d445268553004e03ec520821b01e61f0431989c5004a1cf439a876701f227cc5ab8a8710b623ac28f83ad0faa02340488271006623044618c2f04fa2aec51740338e6a1f040d88a4d0aa61d443aa819d14a6165c13c87a31696094c23d84a4804b0144527801d0ea229342a9802701f618cc4e28025017202dc4758a7b0f32265c36f805b166a09440d08033108a2bf2019ca4d034228543a8855301f603cc3e08633138a2a945298bf305320a7402488d3060a0402012c01d0362290412f8051149e1d445268553004e03ec10d80f30f8218cc4e28bbd0e96285403088ef11da147c54683ad0faa02340488033066a30bc469834b1006015c2748185114200944c280e115de0fdc150824b05060a3c0358a0505c100ce0d88a4d0aa61d443aa859714a617b40de8b4b0cea11ec0194061803a18cc3a88bbd0e9628540288a4f149a154c01380fb01e61f0452089c50dc62cd40c083350be2230461788d31236200c1388057025a2ef410d81b10aa61d441d68281011a1f5420b84e9044e01843fb829b130a16e41e286cc820b277c5a6880308f614342064047890a2c3c56780ef02ca19bc023410192362d144ef818511fe0402024ca150ea229342a980fb1482086c0798633138a0c5c159810505ce) (ReplayFast.packedGroup 6 0x245ed828480df291c52185d30eba00040f18599131225c44ee406d949a19b4234878a80cb1d8c3a884ea80c30004123405f917a032a02ec0eb0cbe007c00c813080ab210c02a401d9b4203ac6db801c80ab030c1ac82ae808f0f944b34033994a32345e9829f04c2244c61f8a4318a2291452387c30dea061a005c3a9001500964dc814280030004523401d9b4208e200ac8cd0551001e1ea895a800300740008a430c5200ca000c007004a00740198a4f000218cc522805d0656093c52886370432040c00a4001949e18cc522805d0c7629440238bbd000201545204047949e18cc522805d0c7218ec4188a510b0e290402a804680bb294453e825d0012027c526401587fe1d4400a810b053100ce00e80251436270c3ef825d0066293200aca990a29001e0038a4100ba29441df400780be2914470801d004a286c3a88a7d13861f7c46587c10c062d6400389f3139220c400a86a30d860d842a287af120e242c0434015804a294400e87df00be291453e8009148200541788a4300ba231402b810c80bf00740128a1b0c31017600e802504ba2932012c02514a1016e5278a4d07da147c50186a30aa61d441ad88fd06c60f0410782770ab612041318c4b02aa03d4037846d011e166a023c2e506de011a02ac387052e0bea029c0bd11d22f32028c35300ba1cc2026c8e9042d012e3a88a4d0aa6014c02684ab0d56120402581b7088101363e089c300a206cc35686bf169a15b423d80ab009901464e1804b051215b40284053857a0cd418c40518f8229342a98751070e0b542ff88d31392200c00483630f5a17c4610404d85aa2d34170831680970a5c16a8b0f008f1eb41cf4041848213045414025804a16ba014c9c3009606c2012c9c3003a00945268029148206c42a98a45008e20ac18b834900821f8c02a40418f82209c1f68a030d46154c020844a808f00740128a4d005229042a98a450ea201341a484130f560b9c172823d008e160c3f1805a808f0074522800905ca0b9c53f8219149a0fb450185530ea2147c0388a4f008e290c58887bf139601445018a4d148a08d411d878d021e17bc0c5859709021a7c27d85310b6e2baa028ca7b0f3224dc05b85ef1095013600e8025149a00a452086a30aa6291402f804d050e18ec2c187e300da014c527805505ce0b9424282d514fe041c29d8a4301ea2aac1b68a3b062627a4032404d803a00a402f8025149a29040d883ed0d46154c52287510a3e012c05b804d005229343e089cb1406009452288d305c227242f78050809b0c5c0268a4f05aa290c3148a5f162203dc302815914f60184460884513561b32030c5530ea20af40304071870a0d7c14040659182253202ac5830ea20152026c3850e660a02025c7c107da280c35185530fba15b4020cb5b16220e140b18a4e805329340128a45003a06c410c804d005220ac18b88d314820d244e187c11006015c00486b1036a0dd453f83a6805329040268a4d0aa60094522801d0ea2270c05b80410052104c02d87aa80530074020863b050e01340128a451482270c05b825f043206c452685530ea201b40298a4f00aa0b9c172848505aa29fc58781070a7603fc52181f701ea0db427c80711476196c617805700121004025834b00ca0b4448180290941016e15e80af00a6290c0238a4e80ab1f0406d8b510229014e5268553003a1d4447089f10dc6016c3b8831112160be2020c01d009a00945228a41138602dc12f8219036229342a98751004e01042bb84130f5601540c783310eaa2a9415e82e705ca2fcc53f8a9703ee041c0c5818300fa103c52d847503ba044c5d24041803a00945228a411386013401380b704be06c452685530ea21f0404180850f82007401380b7149a154c3a8873300a630bc469823100ee0102042ca4f05aa290c0428c2f11a601dc401800907fa11ec046814f0816051447583ac810b29342a987510eaa2a9415e8a5317e606b4502847b16fe00244038597014e23ac03f40838f8200740128a451386013401380b7036229342a987510be2020c5268553003a17c41af805307462a0a041cb510eaa0af4527880314a611fc004404d9386009452282190362007452685530ea229043f1804d10562be44138829076e112c2f887ab177a147c46987c10746293c5a686bf10da11ec1ef8c09011a00240be8417100a282c1338b890109013600e8025148201345208a4d0aa60094522801d0ea202942bf8741046215b2026ca4f011215fc28f801d0e761d242bf8745004a291410c81b1149a1d442b68083009a17c42c888c3185e0b544698a430e5a188c2e780cd05ba196a026c01d095626640128a4501720074255828b043206c452685530ea20b9c17282d5090a29fc521804d0efe1cb44d386230b9e2fcc32d859f023608cc240830f1192033205cc7ab0f8206c452685530ea22d3435f8b5113a611ec2cb8009100902265228a4d0fba029c2f888c3185e0b544698413005f290c3e08219036229342a9875100ee00bc47684ab0112188a017c751149a154c3e08077148618a43ee8bbd043206c42b683ad0faa023449c8009100a00bc477896f0fde02e2017c08d0f8204fc0bb841713fa099c2ef802e8173084c52640a7977a06c42a987510eaa2a9415e8a5317e606b4502847b014e0b9c172844914fe2e5c242828b10be))) (q (q (ReplayFast.packedGroup 6 0x60c0a8810f151205bc1468592803b000401289c30046293c4d2801d001e291c180875d03622fdc00988cb0f82238453e87df00ae178c24f807f0dfe0a142a684cf02c205ec41a8adf0b31009600e800f148e0004011830103622fdc0098a4f0002238453e861f17ae018c32e835a8047290c00ec1b10026000409a800f17ee293c52388e114fa1f7c02b88c5003a291424f821900120d6c03f875303e601641698151151100763ef88e10002270c0078bf711961f04094806302c213bc41840138daa003e5288a41003a000452681b1001e004c00081390d521ec42b140139486150c4bf400f948200740008141005a000400e8141148206c44b3800f148e00ac3ae87c1149a154c4e18025118617c4617882b11a6008c52783ef06d2004c3b087f500120944467806d15621f8c014802f107a051454140258002290401581b1026e00740a08967001e291c3ae8a4d0aa602bc012882b08960e8c0a28a4f06d21eb2012ca47149a154c05780010eba00740a08025148e1d74526855313e20e9406c4025949e0da40098761001209443c68b0115622d2c5de802513861f0400084fb0236282c2bd897b10110096240807f12e21fba011ca470eba154c1b580d904822ef2007c001003a0504520802d148e00ac3ae8a4d000200740a08a4112ce154c0fc8139043e06c40fb8157001e121406d864f0be202bc4e180370012008c012804b023d00b6526825d12cd00ae000801d028229040158a4d04ba259a015ca4d148e154c000801d1486019452089c30282259c0fc8023043e06c40fb81ff006e0024108825f02721f04012802b0be230bc16a88d3149e200c3f180a4805700044e187c100560da455a811f16a225ec401402b948606c40008a4d0aa60ecc5ea823708ea11a2012c00113861f0457c882b10522d44401898700e215b2011c7c1057a01e403b401d948e00740118a430eba291430f8a4d1482104c0008349076e0e24527802506d227142a9821b036200ac0a48147090a2d343d6893b0872172c1938971005a12040bc859913fe115c000402d9486017c3ae8553017a14f415e8053054e173c4538b09007e0a02015c00106d229341db87611782094412582bd032e1692012c00114861d74522861f149a104c1a483b70712293c1b48553057615dc030876105260944015878d11ce06ec00083690ec2092c1a48a450c3e104c10d896701da00f42d2859f0e7613ec3f44023803a29045228a47149a00041a483b705ea04d4209855303620d1c5ba875b042217440ff80230b0e0af43aa8025149e0da41908a8d0352094451a8a9b041a038c04c878c804729340008135036208441a38349076e0ae41fa84130f5615dc17382e5156a22b42048023153624741cb4025938a29342a98048803b00945268a45003a2094415831916a22934414882b0f8227140008a410362115c0168a4d10562be45238a430eba154c00089f106d6036422581a7008900b65278b4d09de04ec612401d948a009400e8001148e293445e8a430aa6187c4e280ad02460da43ae838904ba29040d889670ade03240a48485008100760008a41148a0094521861f148e1d7452681b1006600740168a030bee0ab44b3856f033e0d6c0a48971090a0d445a88960803b00045208a45004a00cc52783691c2e06c45268701177e1a5464682cb060e09844ec8a4718a230f434e8a430d06144425d827f1b4236cc5248dd50c3e1d745e987c11ad627142a98ca5030e030c4d48b290866010417382e514f2259c3b080f304a2092c625804d08da27bc2348b4b08f6389c2778635106e2a0c04081751aae2ef414089e70a8213940cd83db02e608a471d89b9151600746db865f1b022fb405a85b2809b29341288c4b148a0094521861f148e1d743e089c50aa605143838a8310f621fc0288175050a1cd43c7404589de011c57f4041948e290c3ae8a4d14821f042a985f116a21eb45a6804d16a6120c046804500dd00ce0008a430c3e291c3ae8a4d0aa627c459d8aed07e2090406b836b17e621fc5de837d07ae259a016ca450bee271431980f303461dac4db805b06ad00965268a41148a291c5ba863304ba009441380910fc60bf40d54025800229045268b7504ba36cc12f8dd5036204d43ad81ff148a03cc523821107ea00940008a41149a2dd412e825f036204d43ad81ff148e174410883f50f8227142a989f11676238402081a5029600b40d8800106e611ec1d981bd0762101c04d8a3c805b078c0b88285090230bc1be88d3059e140a012ca4f06d21fd45468761080e094462580250f8229144e28a0303462d6a012c02502b6055c016846d160e25941c6402d84a229342a98253187230bc450834b15f5009661f8001026a29040d8821107ea293c3fa875b03fe0da454684071c4e29343b0824b1c2e2f4c5df8695191a0c1c13089d918a21c046d082cb148e32940198125018609fc03489a9085a2ca431a8837004a11b43d689ef13d22c1c1da8a5b01ba066c152809307b61e0c1c6817301de08a42428e3b005a26e44a48a8b0b660352012c001149a0da409a8761049609446288a45148232345238bbf04a61c1c46188c1185e355c43d841f0696106442685b3076a007401240718362270c0008141148e139c2f887c10956154c3a88755057a11145278b4d0d7e21b423d8c0902ce) (ReplayFast.packedGroup 6 0x1cbc31f8a4f006a15c412a8a05003a24c44978e27105a07041ed817307a618d42178db7012e2fd42b48974803b000c5228a430c3e271400b82ff000a00645268a4114a206c410d8bfd0ae2293c4128991166a22cc4528af5086e01ac04684950902142c5518119023a2e3a007c01d001e007c60380b11141007e5278a51086e01ac0468aa8803b209424089fa80372f44520400f818202ec1998003148a2bd415f8401001e228200bca43000a0064526833314a206c40018a45138a005c0168a1b1112293c5208571005e006c5084017800a294400b8a4080370b140a380ec80330ccc5288bef1481005e017856f1421003e01d809c801707ec616400594a206c452887c1000629144e68a430c3e006c526800515b6297c50184811482005c005800f05d220a4413831d04360f1c05981f0801f000c5228a430c3e27343e0801b149a001452f8a0315b6120400b800b11a223242fb800f14aa21bc142855d02b210a4409825b078a1c1a00bc7e30ada112c2ae886e8017200c1ca8960800b290c528801b149a1f046d98d6b000630f45478bc7148a187c628825900461f7c19985c71baa355c18d82e90d96234c019801f0056007401980230fbe0ccc18d88d314a2171c1748d571baa006c52687011b421f046d98003148a2734521861f000a030432b85690a16206c1118927126a20140668e39006226944d38e1715762f4c005400593fa281400d802300661f7c199831b11a6355c3658a510b8e0ba46ea8003148630f45478bc718a2096452687011b421f046d98a45139a35ac30f8683090212540468a4117a6086c035872f019a29641c580191796292439189a9165210cc0028003148630f45478bc718a2096452286830e5e0e2c10d8bfd1aae1f7c6ea87010aa215640b5856d05d6173c66780290b32102c4f88016800b0a14002882300ae201433986071026096c33e83c50e0d00765a9887513a6120443d802511b214742b4850b103626944d389730fae088c70b8abb0b8a29045e98ccf11ba11e423d825f108600a42798e270039005e7138016803f1f7c199831b11a629442e382e91aae375452687011b421f046d98003148a2734521861f149e385447089a50a6e17644f880250ef621d424a89271252007c58a8a690ab22f4c2b682eb001500ce01187df06660c6c4698a510b8e0b9417382e90fba1f8c521801b149a1f040018a4512f629e454980250cda00cc1b483ef151a1f7c199831b0b8e0b9c1728a7907ce028c46982e9149a000c5228a4104ea259c3ad89c705d602542b680670a960944036403394f2000c5228a4f148200cc4b34025939a120443d803e804700dc00d8a4d000629144e687c113921204401850d1486294430f80230666006c5268003148a27343e089c90902200c02b8a410436290c52885bd004a000c52289cd0f8227244018a41041220942588a050d4a0c343ca802d008d009618d844d04ea121c1a582e9156a14e40b688730cda2d2c046806b0ae613a403d83eb1589008e17f8a4f0046187c4e682ff149e1f04401850d00ae27245208a05169a0ba4439808d00d6208c5da800504960a142ac851f166a019a011c16d05d2112c35f85f30699006e52887c1000629144e68a43065e0b6c5cd831d100614340098a5f140605b441882db065e0c62009c003148a2e6c16d832f139a290c0128003148a2e6c520801b0f82273419782db063a200c02b8457089a10142de80130046293a012c025181e293c0ae8318807f142c01888048067290c2d38bbd1486176406b8b55006618b201bc8d3119615d2005ca43187a2a3c5e38c5104b2002c52286830e5e0e2c21181f5149210b44168ca5001235ac6678055005232344d489e700ba2ca41de4031817601d2012c9cd0d262e6c012401394860e4c52785d90006291426081b105b600fc00989d10e9e186c2d78a2711a6290400d87c105860d2c5be8037064620c402088ef06f2158c0d78a790eb616f40188a0503f6015c05f806b07e6201416985da80832fdc55481af11c622540908b02807f0c0c52840238ac62fdc0114037948619fc2858b4902fe2ff401b403d85b60bda01bc1190cb500ce0d8821b0b8a0792017c04f0b79001e2c5858915b2001a016c003148a23bc1ea874f138a18cc50d836907ca293c4f888890a022cdc35683370242080c2ab402b86820fec1214029994a31445218c3d00121cbc10e4011904a232c3e080a90022089428e402591de0d8c5868a4e802f385c52780c3002d008e0018a4513a21f04465812903620c8c56985f31062303443585e502420534520821b1472259c24782030292037a00fce2714e624b44e98569167100766d081bf003a0ee4105401d9b4206fc4f38da1149a26a40e780d30a69004e52881b100c5003e5228769097100265998c51148a290c61e86830e5e17a2000ca5103620024007839b000100260078009077e2902004c001003a0f940048013149e2904178896680331f5c590801f00322b341c540099486000409a89c30362004c00e837311961f040078a4714fa1f7c46283d900ae27240048a470362004c000813514fa015c3ef88c507ea270c00e837b06e623bc3e08a4f001e04a41c8854f14822fc42608a0d065620c416c856305c20a240458073140a0a0403585930f3e0a82004ca4503120864004819103e6)) (q (ReplayFast.packedGroup 4 0x2a3c5e38c5104b21a0c5e9872f07162c8414789c50c16015c0688bab1b66329400480c7017a13940108d6b00262f2c5268da10e461c040e889a907c6002c6b58a4f051e290c522861f1522088c4e2860b00ae03445d58db317a600241998d5714a206c40108c5108f60d8c4ef8c8d151a1e8c17382e5018a001c3e189e70cbe36dc217837f151637543ef88c50b262282005ce27105a003c199803712f6002c450400f87ba07041ed817307a618d45948dd5045623ac4768244801b2bd421b400b8b26246a003c36300560ccc0d8828f14f21bf40af87f500160e0c2038b2d14820d144478042800b00140078007148600140068a4d0006291430f8010801f2f44520400d94a20efc5204007800a001c5e88a40800f1f7c002801b000a29440018a45138a290c30f8019149a003400b82ff149e003c0038b3d1732286c52085710802268400a8af5086e00744128a0513ee2bc4497806b097a02342448038803b0074240887b10fe2aec39881690a0e009a00eca4d104a27ea007ca5100062914521861f138a005c17f8a4f0056001400c8a4d104a0ccc0d888dd148215c440b800f00062914521861f138a005c17f8e17000a006452687011b6636846ab86cb187a2a3c5e38c5104b2333c4218b2114922f4c01481bf13520f8c3418ca5191a) (ReplayFast.packedGroup 3 0xa4700020014528800305ca0b9c56781fd000d000e00281fd14a2000c003cbb31481000e0028133025e000c52884868007001c001825d1499000e00380030b8e2904528800503fa2ecc50d8a450c66273409a81e70c261f1c2668a4e800f29440028b75148100160038a43000a0ccc5288003148a187c5048009149e088c0d886eb17fa1c0c050830b007a2932004c0050006290c522861f01ca031c05e83d0800f29440d88005051e000c5228a430c3e2714548860b0446015c5fe80d101e20d445278401001a000c52280051486187c52881b11522088c5fe81cb00760d4420080f11c2e293c6ab86cb187a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4088000809000000000006000000004000000084024000890000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4088000809000000000006000000004000000084024000890000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4088000809000000000006000000004000000084024000890000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 55, 59, 74, 77, 86, 91, 122, 157, 158, 204, 207, 215, 231, 235, 242] 0x4088000809000000000006000000004000000084024000890000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
