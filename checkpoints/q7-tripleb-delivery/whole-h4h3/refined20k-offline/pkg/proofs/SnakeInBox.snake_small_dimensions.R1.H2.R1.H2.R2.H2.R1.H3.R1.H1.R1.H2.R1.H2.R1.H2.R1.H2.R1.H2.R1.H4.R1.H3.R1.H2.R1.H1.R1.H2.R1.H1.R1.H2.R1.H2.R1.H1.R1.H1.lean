import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x63e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa1d42a815) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be3446788f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1742d81d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba35462895)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x420740c815)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc21642b849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7)) (.fork (leaf 0x1822844f821) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619431843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa25449815) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x10d613424))) (.fork (.fork (leaf 0x109151) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(finish h)⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d2394628a5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa33462845)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14224447889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc29833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622b448831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1161bd)) (.fork (leaf 0x1b61742d81b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d452825) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da374668c5)) (.fork (leaf 0x1ca19431845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d432855) (leaf 0x13583a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822e45b899)) (.fork (leaf 0xb215c29817) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1742681d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1d439863) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642a849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043c841) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a233448851)) (.fork (leaf 0xfa1b43582d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x6604c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1a432863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x102a03) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc778df)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842f851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214426849) (leaf 0x20230440841)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15623445883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x15222414809)) (.fork (leaf 0x10d1a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea19422825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2dc53837) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc5a899)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e434839) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21c434865) (leaf 0x129822))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xba1542681d) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11518d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c436831) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c638a7)) (.fork (leaf 0x2022043f871) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b435865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x5702e)) (.fork (leaf 0x16629451883) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2644b893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae15429813) (leaf 0x20238440861)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da39462865)) (.fork (leaf 0xf61cc3583b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3584b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023f4768dd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10f1c5)) (.fork (leaf 0xfe17c2b81f) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1161ed)) (.fork (leaf 0x1a224446889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646a859)) (.fork (leaf 0xf61dc39833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf617c2d81b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c64869)) (.fork (leaf 0x19226444809) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3746688d)) (.fork (leaf 0x1ca1d434865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x105175) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822e45a899)) (.fork (leaf 0xee1642b847) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x105147) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1aa334648c5)) (.fork (leaf 0xc217c2b81f) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x11018f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61d439833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x15a29416825)) (.fork (leaf 0x1da2b44682d) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf21642a819) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x18622c41803) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43282d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da374688cd)) (.fork (leaf 0xda19431845) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xb215c2a849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021f43a86d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e470881)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842c851) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be36c6989b)) (.fork (leaf 0x1e61ec39853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023045e8b9)) (.fork (leaf 0xc21742d81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1aa34c62895)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a452889) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e43a839) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de3446788f)) (.fork (leaf 0xe21a432849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a631461883)) (.fork (leaf 0xc21742681d) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea35462855)) (.fork (leaf 0x1021c437831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec568ab) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21842c857) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021fc3783f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21b43584d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x4e01c)) (.fork (leaf 0x14e29451883) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19231c62889)) (.fork (leaf 0xe619431843) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c4768d1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec59893) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45a839)) (.fork (leaf 0xee15c23817) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x108133) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3184b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa212422809) (leaf 0x110a1f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1a224447889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b859)) (.fork (leaf 0xf61dc39863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2581b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10a139) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19224444809) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b635469853)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11620c05803)) (.fork (leaf 0x10e1a5) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3346288d)) (.fork (leaf 0xda1a432845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x114197) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x10e1dd)) (.fork (leaf 0x1ea1d432855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45b899)) (.fork (leaf 0xee17c2c857) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3585b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61bc3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x101147) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca354628c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac5686d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2f45688d) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf21642a849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12622c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1101d1)) (.fork (leaf 0x1da1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x73066)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da344668c5)) (.fork (leaf 0xd219431825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x10617b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ec35863) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f899) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1021842e859) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a626c49883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61cc31853) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda19426845)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x118a2f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15623c45883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b2354698c5)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca19422825) (leaf 0x1288a0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22844c889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x16e29c4b837) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023846f8a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e2444788b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x131832))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043c871) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e234466891)) (.fork (leaf 0xda1ac3282d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5b036)) (.fork (leaf 0x1662ac51883) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b234464889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2644b893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec5589b)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61ac2d83b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1151c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1a228448889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d4598a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b617c2d81b) (leaf 0x120810))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de3b47586b)) (.fork (leaf 0x11e23445883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1b432845) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc39837) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ae1642b847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394668ad)) (.fork (leaf 0x11718f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0xea1cc31833) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2d45683d)) (.fork (leaf 0x1b61742d84b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c728a9)) (.fork (leaf 0x18624c41803) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43282d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1da3446684d)) (.fork (leaf 0xea19431825) (leaf 0x12781e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0xb215c2a819) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021fc3d877) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234467891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5)) (.fork (leaf 0x1c22844f891) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e31c61847)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe618c29833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023045e8a1)) (.fork (leaf 0xba16c2a81d) (leaf 0x121892))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2444688b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10a16f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be344678c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x106a0b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a859) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3446784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x18e31461883)) (.fork (leaf 0xc21742a81d) (leaf 0xce595242))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c437851) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21642b819) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021fc3785f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b435865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x87)) (.fork (leaf 0x1c22844f821) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce33c63847)) (.fork (leaf 0xd619431823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722d44c839)) (.fork (leaf 0xee17c2b847) (leaf 0xb6565234))) (.fork (.fork (leaf 0x101133) (leaf 0x1d239452865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61b43584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4781f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca33462845)) (.fork (leaf 0xbe16c2781f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3345686d)) (.fork (leaf 0x16224447889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61d439833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf617c2d84b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x102139) (leaf 0x1e23a473869)) (.fork (leaf 0x15224444809) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca19431825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10d197) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfa1d432855) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe1642b847) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a432829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca334628c3)) (.fork (leaf 0xc217c2d857) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19e27c4780f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1d439833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21642a819) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x20220438861) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xda1ac2682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10614b) (leaf 0x72064)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba344668c5)) (.fork (leaf 0xd219431845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d439865) (leaf 0x110619430))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e440879)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x104a07) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61ac3184b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842f821) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16626c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xba15426845)) (.fork (leaf 0x1762d459833) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1b616c2581b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13623c45883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x19222424809)) (.fork (leaf 0x1722a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca1d432825) (leaf 0x128820))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722844c889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e42c839) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19a324628c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2444788b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021c434851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2022043e879) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c234466851)) (.fork (leaf 0xda1ac3284d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5a034)) (.fork (leaf 0x15629c51883) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x16e2644b893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x134838))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda1ac32863)) (.fork (leaf 0x17a2e45a895) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2f45d83b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da39452865)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3582b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1131c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1181ed)) (.fork (leaf 0x16228448889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2d459833) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c54869)) (.fork (leaf 0x1922a444809) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3746684d)) (.fork (leaf 0xd219422825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722644b889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc39857) (leaf 0x11462126a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722dc53897) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822e45a839)) (.fork (leaf 0xb215c23817) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x109147) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f897) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca334648c5)) (.fork (leaf 0xc217c2781f) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x11318f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b617c2e85b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c728c9)) (.fork (leaf 0x14624c41803) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b42682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xda13425845) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b432863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762cc5589b)) (.fork (leaf 0xf21642b855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234467851)) (.fork (leaf 0xf61ac2582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c460881)) (.fork (leaf 0x1822844f891) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x10218428821) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc59893) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023045e8b1)) (.fork (leaf 0xba16c2a84d) (leaf 0x121812))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2444688b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea35469855)) (.fork (leaf 0x108a0f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22e454889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820c416811) (leaf 0x116a2b)) (.fork (leaf 0x1021e434859) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1de3446784f)) (.fork (leaf 0xe21a432829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1742a84d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10f18d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c436869) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762b45582b) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf21642b849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233464851)) (.fork (leaf 0xe21b43582d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x4f01e)) (.fork (leaf 0x15629451883) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d232463889)) (.fork (leaf 0xe619431823) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c4748d1)) (.fork (leaf 0x10e195) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722d4598a5) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3b472865)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61bc35863) (leaf 0x12b826))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xbe15c2781f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x10e1ed)) (.fork (leaf 0x14224446889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61dc39853) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2d459893) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1b617c2d84b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f23a473869)) (.fork (leaf 0x15226444809) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3346284d)) (.fork (leaf 0xea1a432825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13225c4a889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1141dd)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe1642b817) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1b43584b) (leaf 0x12a824))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca31461845)) (.fork (leaf 0xc217c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x10d18f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61d439863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda19416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b21642a849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43284d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x79072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a23346284d)) (.fork (leaf 0xea1b432863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d439865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc21642b855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021f43d875) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f460881)) (.fork (leaf 0x1c22844f899) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842e851) (leaf 0x12581a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61ec39863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xea1942a845)) (.fork (leaf 0x1e62d459893) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023045f8bd)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15626c45883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea354698c5)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x130830))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61dc3a873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b21642b819) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043c861) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b43584d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5d03a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d234464889)) (.fork (leaf 0x101163) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf61cc35863)) (.fork (leaf 0x1722d452895) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb956b236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e324638c3)) (.fork (leaf 0x10aa13) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a625449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61dc39863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762d459893) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b616c2984b) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13623445883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1322240c809)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3344684d)) (.fork (leaf 0x1ca1b432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422644a889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1da3ac568ab)) (.fork (leaf 0x16e2cc53897) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722d454839)) (.fork (leaf 0xee1642b817) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61b43582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xfe17c2d857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3946686d)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439863) (leaf 0x132834))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c456831) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c72869)) (.fork (leaf 0x18628c41803) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a23344684d)) (.fork (leaf 0xca18c22825) (leaf 0x12789e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d439855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b21642b855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x85)) (.fork (leaf 0x14227c48821) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x16a25449815) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61cc31853) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x202304588a1)) (.fork (leaf 0xba16c2681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x10c16f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6384f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e43b869) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9fe5a4827f0ae20b565cd81e285572d5445a82ab14c229945b142d39afa364a08ec11d168d0b465268c0114a10b3e3ab874e859b3ea40c28faa859712fc2e742c99dc610fc77242c7968e0ae408f42c5823e2d1a161c3c70b9504665a38b850231026604c8b4685833adc76541839e56060c79642b39f960aca15dcbc50b990ade4018b4c856b12fc2e34297852e3f52159c2971fa50ac652c8a5716c50abe5848b0316c50ab65278b548557293c5aa42a58bb61722151c409176e102a14dcb490ade078214cc9a316c50a5e7e781871fa10a5646c891e85271f143e1816883cf079c5a4429191862d52147cb4f0f0a212a146c96d13e6272a145cb4d0f7a2c343fc428992e205a2143c3370662058a136c34104d90a165788ada850705f43aa87810e9d0a0621e843902e909fe55d81e183c22d2213ecaeb15422caa13dc00915722c245994279923e3004491427795e22bcc202427595c22d5a139c92f125205da138cb510d0224bc47a426f8bee2c6c5a6426d8676058a03dc07b0fb109ae091812502e909a65a685f5012a090a133c5f50b8909961f083df02c5097e5a88b4504be12240b182ed06c5097e5a2848900f203ca12cc3d507a6058a0e6c9570399095e7f89000834f069c7174255834e38b2128c1a71c5509360d38e288497069c713410d821a3502120c10d1a7d08fe0868d3c8477043469d4235821a34e20c6c18d1a6508be0c68d30845b0634697422b831a34b2114c18d1a5506560ca8d14844b0654689421f832a344210ec1951a1d086e0ca8d0c843306dc6594213836e32c2108c1b7195d083e0db8cac841b069464841ad835a3202105c1ad18fd06be0d78c72837306bc638419f98c606e40cf8c54840b06e4628420396861a52100cb3f0d0907765a0831283b72cf41814165967a05920e9c8c1149507462538114839f25b40e6c9f31381072e1ed8162837b226c52d88d0837705ec35e89630d6d06c608c8b46835739044618e42834f388c0008e24834707745a4419b968e0454013811a833301e403a41959a1205f4685418d9a4e34a40b9cb4902e62d343b68b548243345c5cc8d18821b34d40c08d368017002c6778cde801706ec08681b7196a06d465381b1192e06b46438121032a06640cd81a3031a002c7ff8ffd182d002e0058c24831b063461941a3834e30f20cdc1a3189506660cd8c5a832b06546354121835631e2086c1b7036a06940d681af1992332c65b8cb91966328c6528c9919263204639810d033e06646298c55189e310c0908c40821b318c62e810d168d06ee6668cda837306e461f8179188106e60cc8c42836f32a40bf8caa836b06940d88c94834b06d40db81a5033e06646328c6718be314c62a8c4f1886044c62041b7835e31d20dac1ad190506c60d881af035631da0d8c1ad190906be636800318dd06b663d817b18f906ae0ca81a518d106560cd819518b1066e0d1819b1891068e0d381a31875069e0d381ab1ffa3fec60a41ab8016308a0d3c18d186106960ca819f18ad06560cd8195188d066e0d1819b1871068e0d181a51ff63fe460941a5801630820d1c18d185d067e0ca8199188906560cd8195186d066e0cd819f1ff23fdc608419f8016307a0cdc18d185906660ca8c350332066c7fa8ff31819066e0058c1a833306346144195832a06647fb8ff5181d06660058c1c832b30ac0c6cb41184d002e59e8c18801300245eb800a831300245ea800a830f00245e9800a830b00245e8800a830700245e4800a800f00245d8800a800b00145b98006830300145b8800682ff00145b78006800700145b68006800300045b5800282fb00045b4800282f700045b3800282f300045b2800282ef2d0c59f8b5e82eb2d0459e8b5c82d32cfc5a18b5a82c72cf45a08b5882ab2b1c0054153919e001a0a8c8c7000d053e4438002829b220c001414b8eee001a0a4c775000d051e3a28002828b1bc4003413f8dd6001a09ec6b5000504e63548006826f1a9400341358d46001a099c6a1000d04c634f8006825f19d4001412d8ce6000a090c66f0005044e33680028223001c33580048217001c3348004820f001c33380048207001c332800481ff001c331800481df001c330800481bb000c32f800081ab000c32e800081a7000c32d800081a3000c32c8000819f000c32a8000819b0024326800a8197160c00440c989720022063c4b700110316194800481830c9c00240bd864a001205bc321000902be18f8004815b0c7400240ab85c20002054c2db0001029e1698000814b0b3c00440a385960022050c2c70011027e0bf8004813b05f4002409b82ee0012043c175000902160aa80008107054c000408182a20002039c14f000101c60a6800080df052c000406d82920002035c1470001019e0a2800080cb02bc0024063815a0012030c0a90009017e053800480bb0294002405b813e001202cc09d0009015e039800080ab01c4000404f80da0002022c0670009010e03280048083018c002403580be0012017c05d000900ae02d800480530164002402780ae0012012c0550009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xd9e0d58e6c849b38fc126423f9c7a08fa11dce3b04750d4671b822c8357092c1b383511c6a06ac722435186a2394a1b3ce5d1cbd069e70281a68457380c115421d9c0208721a9cdfd041d092e228824b06a637ec1b38e0a86a70d4c70c44519bca11366e784499b72111e6d184459b22110e6bd832d9ace08d610d8d52845333e4102421b86860cb411a82291a3633dc10d432d865a351a1a1cce1066332ec66741b9989e06e212bcc4d0371086612b821906623f9a10cc2191fdd095e12b834306623f921a1c2191fd90b361668fa706863e72166c2cd1f610d561aa8fa506863e6a1aac2cd1f5d0cbe1978fa306863e62197c2cd1f590c9619283491e510c960c18f3684ab09541a48f2684ab060c79a425184a20d24791425183063cc2126c24d04a206ac726425186a2396a126ce5d1ccd08fe11f824d0356392a126c3511cb108fe72e8e64847708ec11f81ab1c9108fe1a88e5684773974731422d845a08ec0d58e4684770d4472a422d9cba39820d3c1a7045a0d9c709422d86a63882115c25504560d9c708422b86a6387a10ec251043a0d9c707421d86a63872107c24d041e0d9c706420f86a6386a105c20b047e06bc68f822c84170cb46a54205840a08ec115821d1a3908161968d488373083c192832f041606e4102835488831d845a544358eb21ed41db442789562d1a0abc17d034205c40ab4425800222ec444442382f61aec35b431d96aa1fa43f28a4a8123000418e407582f602cc048807485972d5c2ed82ca854b0a945ab42cf82fa0b3a1f1c17b00f20f2403a4267867a073a0decb5707c6099a002c005037906ee38287af037510862198b870859107e5a587e117ba1f7a08cc119023902c60bf80b0883317345ab44178b8a2d5a20ac5cf16ad10464008b4c881f1ff45a643ff8fba2d2a1fec7db16950fee3f08b4a87e31ffc5a643ef8ff62d321f5c00711010fa6000888887cf294c5aa43e5949a2d521efca4b16a90f765288b5487b7062431d40f781ee2d121ebc849169d0f4e4228b4e84f727e413d42e580020b921e8c8f916a10f360be8156878306043be43bf82f601d2078c0f1168903ee07d8b4481e703cc5a240f581ea2d1207cc0f916890d8e1b18b50877705e401641e383c62d221b0c36116a1077e0ef8b4880d3000c03443b782fa1d3a123c247169909261248b4c848b09145a6436b86d62d421b4c36916a10d961b28b50876b23c45a843ad83122caa1d5cae116ad0ea656c8b56874f212c5a743a58fb22d2a1d1cae316ad0e8656f8b56873f2b6c5ab4117822e2d1a08ac115168d0e5e2e38b56871b05ec35b421f908e2d3a108c843169d00260048646835f087c0d78cfd19ea33cc5a2812b168d06be1088cdd071a2d146668cd1035e32dc05d8cb885af3b8c16b8ee4868b0d141a58162872b2d240b781eb03cd0e4e5a382b9009604521c8c4c302c5046e08d8b4686ab0d5463042118422339a19bc3371f890e3e19b8fc2871b0844674432f865e3232192c32519390e265a8803b008a0d921c3cb4d012e0ae4121438591e62d421c1cb4b10121f721c0cf9f156e3e821bdce9307423a521bccdcb101a37321bacee313363b921b9c1a50956045a05ecb5106c602f41b243679c120694703435f9bb2376c6e58dcd1b7e2eb46db435d9d2624c474a435b8ff22d321acc36716a10d5e5a280f3171a03c218dcabb16a90afe5a8836b16ee0d9a029c053168d084e4f589c0841b2d4436189e104e60c6c0bb41e583ca2d220dbcb4501f62ddc07b41b58ade06442a041a5968e0afc5a441958f161e340b4418d96961f845f487dc81570214055816282432d343b488070ff9047e4b1895f02d104365a381b1170e047a07ec43b086e2d8206bc9c5180a2702005c12106ae04340c681ad1a4a0654109820d001606940da81b71a0a341c66680fd196e33cc64480d7168903f66488ca506b232dc6798c9901fa2d1a1acccb3194232c46638cd719be33aa106c20d1982333466a4213999a084c66b8ced0016341a1abc32d1a9d04866b08d5f06ae04846a84357835a34841178241044b0cb46a641ad844a0d5c1088ced035a084c66c43579a0608446738cde842306b46668cd4835f067c65e41ad833e0834661419f84220d5c1ac81ad035e0d540cf4359865e323a1abc325193d0d565a38c5d00a6317a1a9ce15000e385a1a8ce4f000a39421a4cb471e3e12ac78e434386863e5c54f8f9486872d447ca85651f2d0cde7e083011f7d0cc67f081891fc508667f480091fd5084e1068cc704320c940da8ca2841b084c198832f04190cc61928ca0865f3224645807f16890cb66a18b4f0f1e35120d5c1ab16a9090e1218b4c86570a244e0432996962bbc3af87d8864f2d240f7804703c10c9664c809919350c8e7468ea11d463a4c74a8e87178239fa190c17702fe05d218fcb5715de1ea4570431d861e0d14172431b913223e218ccb4b0ebe2d2c577885d0fbd0c4e3ef8b4a86230eec4988b50861b1f5c5a54309877a0ecc0ba41cb87ae072a181c5cb16ad02de21480b7085d0c065808b4a80a7014c5a442ff899613240b142f78a8e15445b042e78bb612fc2e842e39ee6297c7ba42a5878e0a92170c9eb13f22d8a16fc9730e0a270216ecb4d0b8616c4121428992e60a2216dcb0b16a90b667e385fb1f910b5e4d389a102ed)) (q (ReplayFast.packedGroup 6 0x8b60dc85930b1208b475744438372164c22143378b2606e419b460b8372164c1988de6846b164c0dc82348437164c0dc821a8453164c0dc8228833f164c0dc819e850f164c0dc82871b81125e0058496892b002c24a446d870211b2166c381059911e61c0847886ab0e041aa434987020d22267cf39099d133679c84cc84ab164412a43258b223c2c19246099e723d02303cf391e8518165a28125006e03ea01ac1c1006a071a301c35f1b3e36a2300ca81150e2d8a2ffc823103e05da2fecb4b0f4620240c645f796aa05dc28788b5055903de07c8b7501ed165645d85948be72d1c05c811a8bdf077c5d181e68bdb3a4c1908e948bd30ce419f81628b633aec16485b08bcf143c16845e59efe3e041718f5f1ecd178e0dc85931aca08d22efc9f3139917764e989c28b9f0a5c23a82b30b9117360ca8a728b97297c5aa4493951229f2005c5930926002c2d38d628017082c00545939a2e110468c438187022d520dcc1b9168916262c4859316a116462c88b448b933f7c10c427596ae2c3413a45c795a60f7a27ec1eb09f915562d4855502e917165868ae48b87222c45883e88b7b33d40958cf282a305441ee45b588fa11da141c1690ed60a0a2bcc57916990136026853580620eea0a9cb5102ee14d444d815307a1145e5a588070a2d0ffe5a588070eba0c4a0aacb55155a05541f3414b874a052c1ff42f385e60bb45178a8916a1162e45d8168811302242c5415182a20f7a0ffcd7703fe35e22d9c5e307b516c67618ed71dd916b65a583fd17ca0ffa0cfcccd033d095e5778b4a8373095c01f81b88b5301f421e82a28b4f35dc0f98d78889f3b8c2278ee48b4b05d427780370391168611282408b3336846d44597824a2d1a2cac89107d102c604580b08b2738c44518e328b233c342478f0e8b1f12845a3458d900a16322abcb4d100e155a2c6c80b16c5162e03b83be8b1338c417e8e328b0f3dac7bf458591822ad4492445788ae05d22c1c46d06920a5c23a8225056609022c0c8b911260fa22bfc80902ed15f635e838c8af71b4c2fa8b4c8af3202436983f08aef2d445448575913e04e61da813907a115ce544856a8ae30e1c0b983de828b0e940a283128ad7143c29a40c3882e17d45a640bf817e030c0b14567863615bc48d4561955e2a0453e455b912e1092124cb510aa600f41b14247848e2e6c1244559842e085427345578ed21042285c5db0a1507260e18b970391155617c84390819050e05e84ef038505060a1814116c1153e1088bed07ad152625080b908ed0b461688b548a8b1e0c3bf8168859f1dfc167454382ee09cc45a89248a6b28dc51a889b0eba05da299c9d113b20ac228bc75d07f9144e44983e8856f0adc5f583f08a23224421241fb8bea17ec1d441f583ea07ec140450f94b629740bb450d80fe2d1216acb4905aa0782285c301073d14263c28a8b14fd141e44a8424872313041c8450596aa2c345a6450389ee13bc03e82a28a030bb417244ff8062030c0c783ba89fb05840e3406f80de01b420b44fb96ae17d420b84f9842e08540b144f783d607bc14044f583260842279c2a107ad13c60b883cc837f06fc5ce81c089df07ac0f7817489db2d4417d855f06c513ae01d81ef038913a601981a90775139e1a6834f02c5139645c83e88917122c4ed8b5089c70b24778427d8f2e1e4c1d3418993b2062442d827c89b72d1407d8b8301e90cbe7bb832e89b33d347b444d79e9a3d8a128cf3d1e260942234cee91df9119675f8ed888c73afc769445f9d323aba22ace6f1d050d4e7378e8886a30d4c1a844539ba2379a228cdd11bd911361438dba889336946dd44479b4a370211ac2351b2500b60168d6e888b35546b74443805a35a21d9cd551ad10d9e1a184691dfd0d0e1a184651dd50d0e12584631da9092e125845f1d81092e11684551d6108b610784531d35083e0d583671d0906ae0d5820f045a092c71c41ab835639c2107c337041e11446ff4337866211346f44331865a11246e9432d850e111c6de4287850e11146d34287846a110c6ca423584360cb46bf421b805a08d46b5419982f6004c12c8198805b08a410d8d56801f003c0068179009a0a1c0164321877a24dc4a083b306410c5e5928698860b18cc18b42638c620c12102c63104c5059e3188166833f067c6718205068633ea114c19f04520cc467242cd859a0cda23cc2cd08f111b6236847889ab3dc47c244d39ee23e0a268cf6f1f05133e7a28f5a899b3d147ac44bd9e120c9225dcee11ded12e676f8ef6896f3b8477a44b59dbe3bd2259ceb71d9912c67478ea4895f3a4475244ad9d223a9a255c24d1cf5069e6f981a6894b37d40d3449f9b92377224ecdc71bb9126e6e48dde892f366c6d844959b3a36ca005c00b1b15124e0058d88833f124c0cf8cbe892732ec66942199fb20862120cfd7043108be7ec8fdc844b3f5c7ee41ad835a35ca105c1ad1ae1002e0d6800b1ae906be1058d58835b124c1128241045e06bc0d68d228927082c6ae44878416356a10ccfdb04310a5e7e68296866f3ef419b44799f760cda1c7cfb9071d11d67db838e859b3e4c166446d9f220b321aacf8f06a90d267c68354865f3e2c19743259e360c9212acf1904a9060e78b818306923c920c1c1831e6511a677384659da2118e75e845f9d5a115674b84539d02) (ReplayFast.packedGroup 6 0x5b63de816d169914ae5d984088a431c1c382816885f30be40af4373822a2e3408b42fd8916274c20440f1969e1c1c07842ab8312057c44f4045806a05f45a7859b0b5616e402286250e0e1c145a3816904ce0a3a154c29108410a3e1f488b9117a1082133c70702fa1c140b48b450312057c44a41b3885e2ee4216418985fa228c5a8415f881a2e0c2034045808a2d2c5774045806a189c5a7859b0b6e16ac2dd85b916961ec40cb8189168a06cc0ae815902be28c451a8bfd16a2154c17e803d055218bc4b089c3091609241b08267008a05d41558b468313065c1b9819712c206244e1815d02be0a3c319437386e605740af8633146228d403f8bfd0b22101a1b9c189079a2b4c0b982d0855702bc21042a989121032147c981146103c606880cf01e22d3a0d9c3cd02e606244b68ad316aa0f944618421168d06261e68ae50a0a2d220b6c1cf1382109c5a3815b812e10ba09dc097168d01fe03f8b448243154c03840f190a215141e940ed8f622bc457240a18f7a2c345724071807a070201cc16b169100d60be8b4f0b3616dc2dd85b901da01c429580350c4a1c1c3828b4502d200e45a7870702fa1c14312864280732d44302848900720a3c5a84039969e0fa41408b4b0f6205b457783cd15ca11040ad8a3114822d5201ac0710a5606cc313860f0c3616dc2dd803500e214ac2db85bb0c7a01c40d980ed0a56183c30d85b70b762d1401c8521168a00e4244817d169e2d242b480fd03ea04ec31f80f10c7602845a587b115de2d1c02381e70a0a2b9201acb510c922d2c001831b02fa2d3c3d882a902e62d242b481d902e214145aa8b4d01fa001c01a8b450a9e188c0c4813b10d627041098b4705560dcc04c840f024215fa01ac035053a2d12154c01d169215a427780fd05522d1a324c281169205ac0ac83cc8c8b22fc1f4464382fa05a45aa88bb0a2519062b480fc85532d2402382a903cd18e65728b47161a0e1a31acaef15c9188e5a788510c75148610381c3053a03f42b48b4880e306cc076860f0c3616dc2d585bb00e214ec29046058e12165c10441e39692078c5bd81e48a432d2c2908207169e1ec40be8623168a00dc5a787b102fa019c0e28b55168e049431a86250e121c1c382820902d22d44577875f1126144c54e860515c918d65a787b10a3e153a311c3cd02a6057c0ae86250e121c1c3828597041205a45778b5115ca224c2898a3114822d52290c639050214841e64605948228e228fc1a5064d1456384859701ed051631781448a1b2d442448248851f0bf444a840484132d1401c848901f103ee244861680e301c40d08b4880e303ec0388b4f079a18e45a587b102a6081e103820901f9054e5a7864107ae18d43174071969e2d2c038885102a501c65a787b100e2019c21c803510aa0f5c0d28b4909de05ac0e2864303c1054e0338b4f0f0a0f4c3de8b4d02ae2d2207dcb4f02a603ec3d88b4a81f7019c0388b4516aa03ec1478b4f168e2d1421c87850a420a04135850d0a2a2ad4323428f96ea0a740e280fd0136082414040fb969e2d1428f8b470e1210e401a8521051e0a0413581a50c8a03ea0a9c15303422d220a9cb4f168e2d143848439079a05640af815d0c7209ac5a580030c0a03dc3d88aef10aa12242458623028a0ffc0a98b508c8f2a4453f4645804a043201ac07100ce00d228fc07100ce2d3c5a5885110aa00d601a81c701360a0228acb510772122401c836482a72a240a941b38b6e16ec28f85150365190e01282808c8306940f2463f90ae03c401c8b448c772d3c56b82890f060f4a290c16b169105b65a787b115de2b940b68280836718f42a98b51153e15345a581b30a4214145a4452180ce05cc5778b4f0f62000c5a48157169a2d542b58521101218ea0d9c3cd03662d240f18047168d18f631c83cd050205ac5a440fb8e12165c07d450580ce055c282463b834a104231ac037168914861938b4681db1484076450d969e1c245a380fd0a1a011c5a4450d821a0aa45a440ed8b6e16ec31d8b4f0c1e186c076819716962d1401b862f040e082407e40ed969e18d428681970c660ca401a863d01da2d1231ec1c503de2d2231dc1970c720f34140816b169105b60b685048c730564140463796162b922cbc597168918ce5a5815f0c6503d65a28855006e03d231ac7b1169518ce1d28aee8c6311040e2462f90a221540e1462d812e045a315c2ed02c506c60d8805b022918a64be807f0811189638382888c3318640cd80b702e9188e1c38b48817702ec5a346219cfe3a7474f835d1cd6115230fcb0d075118665a38123011a046a02ec0f300ba03d230bcb5105f6152c1b1409d838202740e14127824e04a45b043e3812a0f8a15acb570bb60ad2247c47d091e272a114c19f045216f466e461596a20d845de83688807100c5e1840488b7122c213845b1395184e0c081768b230bf45a8458391460fa20d7c5931aca2d246a885a7035e35b46c043818702160a25ec5910979094679c859104a10cbe1c0832e830716440c144878b26121a1a8c58906a106ae2c98589037206ac744423b8b1208ea198c59303720cc46f6423f8b1208fa255c5890955082e2c9820a8c1b164c0d7402d8372164c01641ad8b2606b2125c1b90b12164c1258ed2841f164c2c481b9041d11362c981b908990cb62c981b90659))) (q (q (ReplayFast.packedGroup 6 0x2d5c31383cf0569010602081748d5f2d5c25f82a596ae17d415246ad88a60d42355cb4500fa122407b46a982c2071210dc6a1168e337c2de821a8d4f05a415483e88d4b17d41c346a384521a8665b80bb197119b66d58dbf0cd919063208b4e858717d4161469f8b223a2a34ec163012a10a234dca89146d1a663d687af02d11a5e3c583b6805f00bc0218358804b00ac01283588d2b2d14092867486e32d4417d84ed06e20d82349ce9306123a52348cea106463a4c74a866f1ce624dc0cb868f843a37546f544618176122c23089c28b2705742f4458988522f0c215449f8b6210621bfc38b06fa0d621a1c353093d06e6029837f1235060e32a81830b2616240dc83431e05087632a821c849b195412643518caa0d42115c6550455129632a84a4834f19540d3420f8caa083a116c6550459102e0ba828105ea102a2b2ca9f0aca2d42345c07f071a1edc5a5468986160b92342c48916891a0e55a8a7c8d030e442a585408cff10bc21684270522249233ec09b010e071a33dcf5d16aa0d9c7b584d507020b8c7bf46798baa176431f46778bb20f6a33acb45006e136a142cb5712c20a12339cb5712da0ea22cccdd904ce0de42cc46718bfe2d2a337ce9312823a52336cdd71b3e1122335c9d3139519a67bd82e28ccf2bb431b466593861f0c29046638916274c12446618e0e073a073c0e701d60d8a32fc5211381197614986368cb71dac1db46598e0a06522e2c7a90b89195e04b84a1085119566fc82a11bed06b60d68d651ad9194e75583cb1d51194655a8b548c9f2d2c57783a4833b1d7c44f8a2e809b0674026464d968a122401e83568c9700e4006464994622ff451a4643969206440d146418f662d2a31fc1f103da2d8231eca7d17de29ca0cdcb470942066a304cd51088a36046c185a71ac60eca303cb0d0f522bbc5724557969a2c343d485570afe10422d0c28913810dd67768eef06ea3b3c2314299933a0a620fecf7b06a907de0fb81fd050111d61648ebb06a63a8c75a8ec71db63bc42e481531ed63dfc23c82970b420acc23a83551ef63d9c7a884190b623acc24fce9d06f6188224dc49f0936372c6e68dc31b6e2eb46da44cf95de28ba266c56d0c8112f625e84ce864b0c94267423b864a133210ec21d0475082e1058d84835b06b46c344cf8c0e133a1b3c6071ead09460c18ee91e05093612885890372164c1b3423f847e16241268e7c8bcf08fc73c4591847e39da0c1c1830c110956783825485430a845a245838b0616441f440b1804202c207ccb45024a00e407c45118bce2d52282c96101d9074e0e98b5480e701cc282404d816a0132179c2f105e5030e3d88b570f661e8c06144e996ae2bb456d434192be14420ccc34109d10036006819889b3012c26c4613926e0c244a086128c7725c4289409189820f1417880908bdf17bc5a446398f4e1ae4365838c8c671eb43aa877f076d141e4af8506888b121c222428f8f4e0a3a314caf10741188e0658b608c0b1ec41cf45e596ae0bfc1cb45dd913e2d422e4cf0504a9158e2b183da8b8f1d641db45b792b222fc1c4454f898a131c0b1430796960c1c1d2428f8d7a0a3a251c4a308ed02ee05d8b448a8b2d1c08d8b7b023914d625e84cc89b302d40c7853488db2ad428444699e8e13647c08479052e1724159847506aa3dec7be82e31ebe135a20cc6091e02060a123c24716990f367a38f511eda135423682970b920acc23a85e506910eb657c83ac871322541f4438386ba2d421b6ce9317823a521afc46904a10d6e5a384a700a2047218dcb57072e2f1c20c430d8f1629ca095c12b1689074e55a81d281ef03dc5a2430797e20c32182c0c502e90aae5a68db506f236fc6ea4229968a333411440b184d602c2154c96b12de05a2147c96f0db20e32133cddb06be36d46df4263878e17d4173425792c217720edc2ed06d9065e6e585ff1b9905b65a8835917660d92035cb4505e200e426d404581260efa01cc0b3016a058a01ac5b90b7616ac2cd8627006a2d1401c804500d62d520b5c0bd02d501ae0358257169e05b40be87070e0a099c0cb416d82da019c31c8b48832f10940b4416b871205d2035c44100d6095c5a78ad712c2057c24482f50c52154c5a583a502b200f40ba862f03de2d220a9c6071ea901162dc859b006a2d1401c8045169e16ec2db8b4904ae06840ab83cd169a2d540b587bd014225840af848905ea18a40ba80031696143c1c1812190a221540cb812080732d1401a8b4f0b3616ac2dd85b916a21514147803900d6019c155844102ba05645a58aef145e2a7c1318b4912c2057c4b68b4b002e0aa4056829102ea076c277830702a60c142b781dc855310845a3426396962bbc5a78b4916aa02841c38b4680730a3c5a28045006a189c2cd85b70b5616ec2dc854f169625840af8b4f0a8a065c1e68605032e0f344b0815f169e122c3148b4716aa05cc0cb818912da2b3c5698b51002e0aa421085c7015a0c6c01c81b303ba2ae418a853304c6213c1ad81da8c0b2d540b9819712da2b4c4e28427085e10cc46180ad0b8e0c6c01c8b468a3f214c54c83ac86b7288c1d2403982e6026404b803906b6147c0ba454f8b6e16ec2a78aef1695153e5aa8b4f01422d340ab8b48851f2d3c382817d0e0e05a45a385b90b56166c01a82670c4a0a3a2a2c7b11695) (ReplayFast.packedGroup 6 0x3be47da8db71f0e1ad45a48d65035e169c36f86031bde08ac2c88ccd04522d1c66f87250b7a025c15c860b0cda0d446f5821d1ce60c8c74683430dba12b437184b3071e157c5a38b490f1a1e2c5a5865115fe141c53e86a10a421a6451586bd01ae0e94213862f03ae0dca211c09705720dca085c1110206042c2fb436f9ed61354171871084272d545a580330426194453940f3809e03ca109c65116aa2d445a78b4504260dbc7da8ccd1bc239fc7358d510c1a06b43708d9f1b5a08a430486df1b52099c6f7822b0b222d2c7458725088e1a4436e84950936129425584ad09660de46ea8deb043a39cc74384230abe1cbc35a8b4b15fe1a8453e817b0d7a28ac2f4830705421b12211cb490b4e35945a587a316aa367c7678f4715fe1a8435e851716aa0b8c3d183791cd63d746a88f870e0629f42118b4719be159432985bd0e5e3a7419684710dc6114c76483511db6115425d84e308be08ec378858686df2d445a2821308fe194401e836f0aca29f2109cb4f0ca21ce45398b5516961e8c57f85610d4229f438186bd150e28ac06b821307fa27e42c6470983da1c2239cce6b1aa218340d686e11b3e36b411486090dbe36a41338de11bde08ac2c884950936129425587411cd6354430681ad0dc2367c6d682290c121b7c6d482671bc237bc1158591092a126c25284ab16a20dec25787388e8339fc74584ad0e733be47358d510c1a06b43708d9f1b5a08a430486df1b52099c6f08def045616445a28ccd1f6a2d2c1bc8f871692359439285a7088e2d1c66f8dd50b7a37ac196821d08a639cc1a8832306861b7439c473f862e2484101c05304051cf615083068a631e9429846539d263a543378652868739ac1a18b508e770a442c447398dc612cc1c74737969235942d3832c8e4b35445a48d650b4e1c92310c6e306da188239ace870e551cce1e180fd08651cc66f7822a8e5f2d4401e86f28e5b360436f436f86de0d8a34ec56514f5072e0e5869c8e573a74371436f86de0d82211c6cb08451ca65a385a504d60afa393c9d30a42270a392c3b305a51c8e213846b13951c8601f803d07691c7e0b8838687831da452e875d100e0f0238ec2d31b55077605b84290522077238dc4ef03cd1a8635081948e2b0b4c224438f9eba2d547a382e30e290ace1c782b28e33143c15647159d9e3b2438a47179bd6087238acedb0976138c29a85c909a21c4e0a98f6b0e233dfc1a484788c03025c1c9436b86d62d421eecb5517d62c4c1ee436b86d62de41b443dd950e2d5430082b1160e0f7219bc33706a1161e12a838189a2054c2c383808e1f2ad424945cb9ee6172c7ba470d8a420732378cec51dae0b2477640e7968a14bc296865116aa1bc45a780e713a616543868b4707b202e425085b48e1b270c38281950dc903a65a38097057217d42a2861901d603a404e40e7969e1bc45aa8b450a5e14b45a880e7169a2d1c375866313862d2c381470b8c7e1c2614e81c28e071e8c3828507032a1484298c76b0b8d0afe046854481cf2d1428c852f057e2d445a486f10a6217d43818b47012e0ae40738b4f0ca21422073c2490cc600f422d84611396039c2a247038a5e08b20ccc04b016a0662323c7850c8d1be644f8a890df11bfe3a987670d2d13c610a84f08b8b0c5c343403395e21712007c033001d039e07386fe8e03025c1b946ff968e109c4f9811b04d60c14057842a81cf039c04e46fd93e6272a37dc9d313991be63ae8a388def115422f46f591221912379cb5108fe0d8a378cb4f0c0a2d2a377c373168d18165ab8af10c091bb65a787850f620f4a375c3d908fe1522359cbeb0d6519a63348b548dd3065437244e5912a1392373c35508f11ade35b81748dcb2a2453f466792b6199a36bc2b107cd1ace081810b0cf507f67bf8f6703fa11e2350c89511760fa233dcb550a1e0f9c16888b50ed205da334cb1503a519565aa86d702d1194e49b81768c470b241af435996aa3d747b38668818f0d8c1ac80c70c4508a6350822885b30b6433d446985b211a20c1c6530d661a840c1447585b2194c23a424d8ca61a84359824c879b0b641e645e38d661a842f1438185b20e0222fc65308bd06ae35986a10caa06aa198c6a10d660cc2259c65309650b0632982c0805b1a84016424b8ca61a8435986550495113635086b308990cb635086b30659110e3508442866f1a8435983368c171a84359860a846b1a843598234833f1a840cf42d38d660b4a143c6b30d420a1a24bc6b3092d002e359800b1b3636ca14bc2d9052d0ace16c82b28dc7194c75946e18d66366236fc6b31b2d1b763298eb48db7065453f46d78ed60f7a2e9cb570ba617ac20a45cf96aa2c5446083e6872f2d5c20a8ba9072d15fe403857e845b2d4423f8248841f1acc32986a1041e117c35d822c88f30b6423c85ce8dab2a2c3c28a7480e32a245a88565151601c2368caef16951b3e35986a10886169c169445188a20872362c03d0d891b265ab8aef0c091b1e5dd83608d8b05742af81c08d8319ac5a8430580c6010c18246bf96a2157c1b0462996ae258431446bb86da39fa16cc2d916aa3f1c58c8fc885b30b645a644958d66366424a42679b8a099a0fbc1a507ad07d60fa81f701f91ade406825d16991ad60c98b4889e3057427846b39b1a19046c74603969a36dc6e186028d63)) (q (ReplayFast.packedGroup 6 0x2d2c3d8839f0a160f2413b84091692137c27b81c48d5316cc15140fb81f62d422d9c28109ee1aa22aec55d0b650eb64ea83ac8ea70a4c0fd475192ae19723a4c1a50e910eee05a83ba8dbf258436f474f832213bc0f4474d809a058a2bac57516a1067657f819c8e972d5c3d88284833b2a740ce41f983f205d2333c0930ddd0a3e3d8866683531c1414741a1835206823a4c17303451d1e2d3872c86872d1c02882b906851d165aa8915121a19fa1f7c3ef081e2fdc5a646e18e0e1c1437047438be22d823a0c2b114a906d62a981b486872d1c2538342834306840b146db95121b6a36ecd9f1b521b745a5470b968e02e45a382b9012e128430c47039baa08aa374c56514f919fe1f38beb055914662c8867e890b257c4b182b7832a29ca0c3c2b7169901be03781870ca22d3c4af8963032a29ca0c3c5190dd21c0c3748651169e2d345a587a301ce2d245aa895f12c606542428531030e29fc2908a81150e035c170884f10c60f5a242cb510ada15a45d1852f168a092401e848509221c2c5b046e981ce2d3c328895f12c61ba239ec1f30c5d1ce65ab87bd161a0eaa10dcb45199a086a00dc01b0b4b006400e85a48e5f3a8425946238d5a0de45a5424b8496188a037c0e700dd1c4e5a5844d0e251c7e1ae8e6a8e270de435645dd8bba0ed2388ce7f06ba1bda381c22d16890c1e19e86ea845f01fc1834219845e086237fc08d023911460298566843b0f6437f40e988a203a410e4701845608fa32bc2911182195a37fc4a102b51bd654b8a57146d128e05c84a28de7179c745466593a6199203ac21700e919de14f86768dc7132426582ff0072024c00646e18a2605a21c0c23b07011b7e57680a08c1314d4304415b8bea056a330cb4d0bea085438f44e58cc21392090c3fd0882048236ec4470661145e1ff8517054201fc1ab4655968e02cc32a4241813a05d2116cb51067a08b2112c22504811ace31883a482172d54359810a870309541c046a5853a136a155c2ab0e2d1a860cf83b28cff3a2c337cea10bbd050667a814119e5065e395845f0cde11540cb86ac8ccb199c33288bf0a25191e73486468cdb0f1c07e842e8cbb27cc335465581260472325c0970a89191e1a9835d0e55097612e81748bef004c00a864a894b1eb437f423f894a08fa0d3c1a7047d12ae25284aa852f069c255422f852e08ba112c297044912ce36e84b28be71b7476445df8dba3b1a105c20b0dc106b60d686e0845737c4115457d9b061b7a28acb55163217ec5a644e592da19720d9c1b30cfd131e55a8646871f2564272437f8d4a2d32161c2c316ad088628a8b448163007c05841f78c8208820eac4c7071d073630881d4801f02d40074081817607da039c08100e50596220816480df01bc3288b55169e07342be837e8b2700dc09281ef008e01a21a8c59306a115f63838705061a17da1bfc1cd00de274c2ef4373968e049c2f9426f88821a520ebc2a107a507360e68b4f0c0a2d2a0e6cb4f039a2d5403786510e0a1a820e6cb4f1696073432887af16aa0dca0e6c06f169e07345a88b45007a19445a4837f04de29f42b286f308fe0d8453986b503ad090e10a82170bd1075e3288a7d0aca2d345a581cd08fe2d5446086a10d7a15f43368243168e0264150862f01720ae402e81d70c260454213858484df19440378b4f16962d544608a730f1a09bc32289f313062732137cb55162a195436c857c84872d340bd8243042a17a2121cb4d15fe05ec2be85e9168e02640b882b904861f641378a1b07cd1ade0c7818b02c5182e30583508d4329cc2dbc5b703290dfe5a8803d0ca20dfc2b28a7c8cdb1b342be437d9baa1142198c37d0cd90876198821c8d2b2a2444f8a2e8d2327cc2c246858bb60c6a304c5c907033d745aa8f4705c60e022fbc6f502d1153e2a7839685a70b4c22345939b3e182a2c3cf5d16aa0b8c50e84d11e8e1c4a278c695050112560e38b75038906be0d786de8903182436f445f9d3e1b8a20fca8914f90f6e2c984ea871728ac53e437d81d237521b5cb491aca169c1074213838618c439e41d9939e27ac4e541d58aba175c240829f07b506e609281ef00d101be0378651092505462bf87e90fca05420a5c25105b103a61bc8db6808b01e4022406f81d201bc2508b4680df2d2c5a88213169a2d3c03787b103f62d140748605029600f423f83610ca229cc5a481b90d6a07620dcc6b5007a18bc0eb81d5068612845a3414b96aa159434140e996a22d1401e8b5500de084c5a68b4b169e1ec40fd860515e219445a38b4914fa0c3453982b90aca1ad43c680e916a20e2c1be868506d503a6074836108be076421382df139605a421288bb130206e4492814b072a0c820eccb47169a0ae404b8b4b068600ac0eb81d9038a18c416e8245083e02dc04f86b688bf2d1c15c882d0c5e035c0eb8427068503a65a38b4d0572025c230845b01d20d0c0ec82dc88a7108c5a343438e022d1a114cb5514b622d41f3406f96aa08a45a28b4f04262d2c3288a730d6a1a845a4817b16a200f45ab83d9169a17d432881bb14fa02642b2872f067e0ce423885e909f601bc10a8081068607121c7c18b09e10dce3508a7286870754121432389f6085c05542298ca229cc7358d510c1a06b424a86e11b3e36b424d8b5504262d3c6f081a709562d445a68b45007a) (q (ReplayFast.packedGroup 6 0x1962dd80a3087a009202ccb45016a00c45b081270d4901165a7804512c22bc402c80a116a901663138b49008a258402c8b450cc6270c14680bb0b7216ac2dd87230a550166313804512c22d3c5a381d90a5214745a28b4903221ec400285b90b5616ec307861b01da022405d803904ae035c0e789c3006a2d4421389f913aa023402c803d085e0d5c30a80c90896019414e863f048e2d840f1818500ce163418c8494811303b4313804512c22d3c5a38529168a2bc45a481910f6216e42d585bb011201144b08b4f15e202845aa4089969a0e1c14282b902e22d5419381b716a200f41368615011205d405780c50c6e10820dbc9d30cba1c8c29540ed8c4e01144b08b4f168a2bc45a485b90b5616ec245846108b60a3429580a116a9028e04985f6808b14f45a28b49000a16e42cd85bb02be10f401a8b47005f00e426c804502c5009601a8162800b2d54313861b0c1e16ac2cd85b9004a2d2c0178b4f01460cec054851d0a5214ec5a88b49000a109c4f9842908662d1c04b81f5169a078c586817315de028416889b901d900165a4833b16a21ec40008b4502be10e421e81f5036e2b3c0e38b4903ea10fc21c8b450f6214845a381e302e618cc24a8441010e0edc140826b106a000c01b8327008e0ae40348557126222d400241c7938a122c4ec89d1080a01fc1038b75006e05d40e383a510a2213c27e867d0c92094c0f241b7968a057c5a481f50f62123c4e08b47080a14840f1807f02e618cc24a8441076e20b432740a3979e2d3c2cd85b9004a2d2c017861b0c1e16ec2d58b4502be0b9420981b715a6028c14880011692096c05d85210a561dac55a83de84b72f3c5a7859b0b7200945a5802f0c36183c2dd85ab168a057c5a481f5032206dc56982e505221ec412d8bcf169e166c2dc8025169600bc30d860f0b7616ac00081b712e6065212dc211034a14b40f28173156a0f7a076ca5701d9094e15881a504f5071e220875f038d081e3d8862f074a0ca431841b7968a0b945a781b7081a106c20980a30d122d1c10380bb0aba1b42103caef01422d3410382851691081e5a3843708762d3c3d8828104d6094c103803704b6011c5a4425b822e096c15382f684b7020431781911691094e5a384f10c32069427941b785ca028c2308b4502be104c2ae8aee814710740af8b4480bf2bbc0db402f969616e42cd85ab0b76189c307802f16962bbc0538b4f000216e42d5862707e62d1c21084e516a900be5a382ed16a2029c017843d07da0bb417882e903122d3c02f8b5515de2d4437a80a301da1a6a051cb4903222d3404b8b45050a091c15c8175064e00dc26680a306ad02c6058825304b62d820dbc96d0c6d03b652c8aef169e1ec407680fb0a66271428f82e081f72d3c427886307ad03b6435827a80bf2bbc00085210eb20bca017c42105fa0a32012c02505da16e401280a7005e16ac5a78b5113a625845a38b4b15e21c8c2148097169a02845aa402f8c4e1d445a840258c4e25842dc85ab0b762d3c5a58af1168a00944e9875113861c8c05d855d16a900965a78961168a005c00a8b5104da2d1c5a58af116aa02845a68097007a154c1b1846100be2d240178025058d017e5a78bcf0c4e16ec2dc8b45051e2d2c3d886df169a2bb44b08017000200542d5805f12c22d3c07686df169a16e42d585bb13a62d1c391809702b603ec5a4824700ca06da02fcb5100be09b415086630d12270c2908b470eb22d2404b8313050a0974123405f968a2d3400b801516a209b4124868908c22d1c5a48097050a091c0ba826b00bd15760508b490a572d1c5a6809705720a1430c41b7850a05d202fc05f036d0a3e1478b4a80c70a843264061891a157202cc06100b210ba02dc06300b610ba203c52b080d14e62438b491aca35b43a345279b52180c6e285988a37007c00c808d050210ba270c9f31182246a23cc2a10c820f4a02ecb4516a200f402e814286631a8c2438d6d0e5a36ac143833116950d267bf834908f1137e23e84a289bb1ebc1c640e9865a03a215fcb4702460afa261cdb70c1513065a38cdf0b7a110a1c8ce690e210a8e45d851283ff2d5c144839e83f335dc6bc8b4903fe07e2142cb4d02de0e1a09ecb570f7a187a07dcb0d0a2a2d3404b80b68083072404e804081d72d5429b8b4501f62d3c26384bf168a04f45a78b570a3614e45a587b116921304261853701d60a1415180e10542120c2468b4709b20e440bd83c90126151422d84a912e206541d381a5058a13842f084dd09bd138602385b302be138226fc63f0389136e5ab8b0b0ce50a8e5a284db00722d1a075c13d168a03ac5a7853701f62d545a381250246131c5a48b4f097e2d5c5a285390a6e146c0e481c109b213bc5a584dd07221ec414283c90b660be2141c28102bd04f65a784df097e2d5c5a283cb12e625c40ca8961027a14e428d8b4905062d1429b80fb098e2d52141cb4b0f62075c0e0809d0b4a13742aa413d897e2d5c29b8b550a72146c09e870712c225c41498b490546149c5a682831695181621784271235149e5a384d9072201e41e482210d510a8e5a3853701f62d5429c85270a362d2415c84c709b20c9c1c885b300f20f2415144df968a137c29b80fb098e2d5226fc4bf16ae2d1429c851b09be14dc5a28b4909b22d1a26fc39100f2137c3028b4a89bf) (ReplayFast.packedGroup 6 0x3ac5a48b4b03f61ad400d81ef000629bc538878d0f1601a409f848b091203845a8810d126206941c283d109e600fc2908687029a1cfa09fc03701d62d2c0fd8b570bb61e1435a854d169207bc24a815d006e18c400d8a710f1604fc5a38161006e07bc0348b4b0542000c086820b168e04340d282b909e62d3429089b90afe053c49b8924841706941fd820b09e504fe5ab85db0f0a1ad42a68b4903de12540ae8b4b006e18c400d82a100061e2c5a38161021a069415c84f3169a1484110800100fe01e409f83fb04da15fc5a885c316a908c61ad8093019107ee32081fb054a2d32105c07f0441058606d803905e2100a05fc16103d6125204ac5bd168d00365a7800d13a62bb45aa8961014208c42e085af0b7e095c4e580bb084e14ac5a4400d96aa132c2e084c9017e258410584e7169e003457680a1012a2d32105c4cb099202fc2df800508fa11dc2508b468403082c6bb81ad0c1a35445d28d78807f2d1401f820081d303a45a5423192c21992113c235066103e611a80f8843f2bfc37c40b5816a2d220fdc7a3169d06d619a81b483f3154c37441cb891a19da0e0c5530d39066e5ab82bb082d04565ab83ab18160e7a072c21f169d01d61ea807480c30a7c030404d86960132071c27d1dc50216011801f03f1020e3c681950f16047c1c4402796aa009c55a8b4f14fa15940718b510666009c55a847108de02140418b570bea0c0c5a4846708e611b453986b5168e066c04b82b90cae0454029891b09c203b407284f7050217a40ac84951689039604a82d1077d02165a7847308ce11bc013808301c62d4419980850a2a17d45aa8ab50d060c34539878d05120ba41d18a25084902165a48b470572025c08a8053010a066c0728ab516a90396539878b0f1a0a245aa84e100b602dc0ba82850c0e2d2a071c0270e1e2d52041c02701060cfc5a88b550e1d020e013808306722d445aa870e815718045a340858c962d1a041c0271692119c22e847108de11cc1138b47012e15140428b4f169619040278163015605f4041806d042a0a9c5a280e501c607041038b54838307042b28a74810b07ec5a78b4b0c821e340e5878b0c82021410a82a68397058c0bd8217039507ee5398ab516a9072e3c58195051207fc1d481fb04ee06241f48291131e072a113c32316ad009e5a7834f069a11c4237847304622d24233846f05ca19045a58227047208dc0b78b55047a0b941138b4902e2139c0278191169207bc22e847301ee009c29782d4847b0a0402f842e84632d5c27d855905fe0f8c5a24227969211cc113819b968e0ae40cd422785ca2d2c3208559044e145457783aa844f0b9423784670ab22d2c189864105022bbc16d823d044e0d3c1728b4b08de11c4233833d16a2156418986410462091404a84e7015605f4153823316a90b6e217896d05b60e82119cab50dc908c61408641046208cc217896d15de0e7a189c2e5169206445a585590c82119c237847303d62bbc5a48b47012e0ae40f1811500a62d541cf83ab137617ec32b856685cb0b945a587b100be2d5217ec2b9168d0b965a58aef0f6211cc237846716920b940b882fd0626132c1d58b550bf62c341c38b4686272d2457787b102ae05645a3819b012e0a040ad842f0a2a0eaa17ecb4905722d1a153c78d054d0bde55a86da85d30a243a942e588e6139c1f18b4485c314542fa862885a30fd42174077968a048c03b80f683372d1c04b819a854f071c0ff428f8c8e2d42146cf47051906060c082d6851b3b3c27185b1070107f67a381fc85173d747a983591ece3e04373427d9dca113c22b41fd9ea207f213dc7b115de0eaa0fecb551eba0b8c0fe42719ea23db4234425d88fa01e420241a38aa605b2014c1e50052068a12dcab514e5087e10f8bf30421077e3a48b9d03bd094e0b981a2848f2a2401e8b5080eb01e403a420985923bc2103cab50c79004600b801104ca17d421441c786022bbc1cb4179884e12844e2413f83420eec0b141299126191208dc291118210b2082cb470252126408d40f986621c5a076c42713e610ba039c07f074901965a68097048d01665a282ed05ea00e40ba826b041101163d88634806b2d1c01c816300960432002cb4b000a2d1a012c7070e0a043a002cb4f000a03b402281790e0e2d1401285b90b3616ac2dd8627014601940b1842f006a109c03e89c501ae122c204404596922d545a787b1000a16ac2dd8b45014601140cc816315de05f414480a115ca01cc1c340458b7603b45a28105169206445aa804503122d3c3d880050b72166c2d586270c1e186c0e383f307da10f421d843703ea019401a8059006203e42a385690502078c0f082d5050a021c0b981a5161a1254145841104fa09c409f8510838f2d440c48b4f040e25cc38282df1386109c17e81c7085d081e5aa810f168a2d240be853d005d071e04c868a821f05a41448424820b00140768b49009600942dc85ab0b762d3c31381c70e0e2d14051806502c610bc01a8427020a043c03e89c5091603da0e3cb490096001407680250b7216ac2dd8b45014601940b1842f02fa00d42138105021e0a2403e848f01ed06de5a281eb09de09ac0c2c07d01ed03b65a787b116aa017a064c3450e9902d60f580b4818b0a2430340b582de0792012c08d01260092044cb4702461bfa033c093077d))))) (q (q (q (ReplayFast.packedGroup 6 0x8541104025800e14145a54007968a2d1c03d8b0d169a001c58682e91691001e03a8b4715a6001c2908001004a058c5a4819916a20a8a03dcb0d169a00940038ad30a42000427c8b49006314845a3819916a20a8a012c007161a2d345a38ad30176009410a82170a421c1c00084f9169202ac1a182b9006a109c250845b156a048c4e5838511761a0c2c188e1124a15945a881e90062019a012c007161a2d1c28a852116920e1c55a8173004a22ec34182ad1431019e184836080230f6438540078022001c3ac8b4a80231e2c12d4007961a2d345a38ad5159a02ec5a482b9000e085c1f0806704d22d2c0b9807b105a0eda003cb0b161a2d345a480bb168e001c07e8191057200140be80dd01a6025c5698ad5159a145400882f70d2e2d440b98a430aa609b401e837f05ba28c42a087090b4606242b6856901ce0a7c0af4011969a2d1c5a482b9012e1704264859f0b7e0bfc20d8221002208e400e40fd95aa2b34167875714862a2c51a4011968e02ac0cc8424800f02ec28a8b0d16162b4c3c5817d169a2d1c04b842f000a15341e382e7039601d40088ab514fe1074297853f04da139c5a884c707f62a3421484270952272c14a89d111b2014c15781b3000e03f42168b48883b2d1c5858b0d169a00141e3851505ce004455a8ad30f1629fc18c84c70852109c25089cb11b22494524841c885f1e2c12d442d83e20b52214c54d168e025c5a482b9032202fc30c4425884e1b0220ecb4b0869106e5a384a10a5506f64b081bc85070f1c14142f59d9e16c2120c2f50aa6090209ccebb08ca04e20a2cb4b0c6205121ddc7a3109e0eea1c7c38f0e190da61b4891a84c718843954119800a098a021c971054500ae01580430231105e395845f0d761152209c47f094500460268010853f124414f856283cf17247678325093e0b620f2cb4903ce11440f2429b80a20a6a208c07505fd102628a8b0b033504ae67a812b19e50fee5568a8314fd04460888670857f054c15f43f59ed60d22153cf5d09a20a9a1f9c5270e610e8e1d18b5487db009c375434d81a2033c1a643e9884e1bba0c0c30115de0c6a008c01109f1038e0c080e287cb12b425786bb1d150f266cf8526861f1a8c2408725079100462538097061e0042185c30b0d12030421043b38d460eca1f1c2ed0a190076011801d05050d1644d8a5b06890f7e08f866a87ab1cc46f04239815a08e21e4c6dd0e2e37820afc0fd02bd0f16013854884bf1c14383827283172bbc1c4405d80ba062c0c7825e80e703d403980f6832f0d4c0cb43bf9b8637621acca8906b10b9673f835d0e69065e17281968777218c42643ab85fe06d2189c34706250ea616f82b6874b0bb4124431f961a0c7a1d1c50f04ed0e8655a8a7c87332a2453f435b86b62d521c4c5150bea0eaa0dfc441037d0e1616f810e86b3091c2b2835916a10e065448b51151212241a5833b03e900ee01d81ef03850da609b892486b71da45aa8a5d07c90d66363834a86af01fc1fd431386660c4a1a6c19503e90aee1cc82ba869715941238362868b28dc5f48a32867f1d7c3cd433185fe136c5aa40e99b3e03a2194c78b0a61094e12985c6822b04545ab41f5956a29ca014cb49050200a4023856d03ea17ba191c68516ad0c665a88489007a13b218bc54b0ade1502175c2eb0d110c4e2498b5085fb176c2aa42e9969a05c41bf42e58d761caa0a7ce870e56053c74a42db9b3e111c168c6a30e490afe7b584d306910aee17a8368854f3dac0fe404192c213a201bcb450032007401b80410ce90a6605c80bb138109f608f872684ef19fc5aa427382d222e4353423d968a048c355422996aa2ad41144239887210b211bc3c7073d04565778114846b11f4035410d808e0432118cb4d0ed6196c3e8841084432d1c01a816303d209aa105cb510aa600f405e41fb96a2274c2ee41e99692063c15c804b0729021604285ec83c33d1c76e84bb041218220c2cab514e505e606880cf02c32ad42e6414f8e56065c49b8e92829b1b4c14c8990827f09cc287876914a904e61648eec81d70d1c07540e5834a039208bc9c1139602ec245806a81bf0c0457240d981b2037c202405b968e17d404b82b9016e045c02d817481d70f3c26f4081857201440f4406b968a09ac0c2817480d302d41404049809219045a587a30f621abc5a6404980920f1c1e586c9169501263c28b490d6a153405f8049050229bc3c6878b00d61e145a486b50a9a02fc024828114de29c43c6878b00d20a245ab85db0aaa0be40af848b091203840ba8189076a04e401f8687062e2d1c15f8203084e05e4253891b029e1482034c2810a16155417c80e108b601a2035c0810aaa0be40af848b03121c840df815d168e09ac03540cb8bd61d0a040c3010bb607fa034c2bf02e901265a48049008e2d1a024c5970f0a2d245a580490f621ad42a681ef092a057400d878d0f1601a41e283c7079200d43c6878b05122d2417e8b4d027a2d52034c037169207bc03482890a160a7414f8081034a13cc2908b47057a032c0c4815f01fa0ee45a88892819700945aa408196920784065856d16aa03f40af818905e2043c0bd8034809301240928b4680931e1401b80eb16922d2c0fd86b50a9a07bc24a815d00360a8409f809100920a6c0408231168d04fe5a4813f008e2d1a09fc785006e) (ReplayFast.packedGroup 6 0x197a039c07302e90ed611d83b6868f0d1c26f434f869e13fa101c35102c100fe2ba83b50406171401f43f58d5a065a1f8c2ff09ce13fa156c2ad168d061e5a687a316aa2ad419485cf04ee061c2c543e78c7205a2169c2d3060d0c0639582f4820f2d5455a8a89118203fc08381490eba0c0438c40018e1e08cc000819487cb014c0b985ee87a719442b78924854725ac151412992d604a2064c0750191073e6db81ce82932d544608ab507ce05240e940a5832202920eec1dd0d59061e5aa810b0afe061c04c86cb074619ec5a382910a2a12842c4439f85122bbc0504391833210421c5c7b100bd0e1611583790e050c0628a8a43060228d218acf5d16aa3d1c17180c502a613447da83f484571c7411543059d9e2d541718d9f1e8e3aec18387151ce608140a78edb05ea138c13542d196ae176c2a7422f81760f4a080cf871d763b0c76b8eed08320d9c1e681010716289c11742c58b0e173a115cdb71b7e07741154079891201e408042bf9ce60812042ce6b16a23a1c0a7872b010a1c520e7c71d039d09ae2e4841904c3054c15340659e8e1a8473f8ebb1b3e0b4c1838e73040a12dc29a80650e2a053c7618edd04120e42116c15d021213ac1404205863e0e120eecd9f0e2906fe55a830c82130bec2ed840c80b707ac0f78b470212016a091c19514fa286432241098952126433c410185f6176c20240ad9f6a001c7d9408b968e022c09182c4813704041358109037e0d8405680c1013506fe18280af013506c605d80d701722d120c6cb4b15fe06342d681bf07f9068e0d18b50805706c401541cf9b7e0c1a00ec465003a3bcc12a823b057d07161b181890c89056e6f08b490b4e06bc38e82db060d04ee003839e821f153405f40dd956a138206ac42713e604ec05b4067884e114a011ca730f1a008401189f30552272c4e0848b0e0a1484139841f117229f40c48b51124a1594123806681a305a415488bf0a25029625f82d0813710ac5e3843080cb04ac1074001800222ec31d80dd01a20a242ad822d168900065a780dd01a20a2400389c1084e026c5a480d5168e073c2fa8097021e0004151888f078e146c0ad843b16960114586806516a22d1c0cc8b4480cb13e40ee8065050a0c5414082050006011c2ff83e5014a098204dcb4d01a203741448b4b0c0d007600e8138810f026c04381c485770aec5a840e787e2039c20744138e6237821c1c69307050cf65a8833d06310dd639783fb06e90e16337838507f71aec74343ef87e21d241f741c196a207040b6410d968e049408643f7920e0f4216ec2dd0afa35941d943079b3e2d2c347830706f236dc38a43038c5e1aca0dfc2a1037d0c061808aef06050fce17d85db04b90dbe1b3836e87cb2d1c15c862c87c30fdc20a43918b9204e41c843c58c4e035a0e8c05103a10efe44f89d307a10ede0a983cc872727cc4b789c08723054c20c83cc870f2d3c00387bd042103ce02a80f2833f067c2be8d650d410a5624b8294853f002c17c849b04720a7a039c073169508861108b48870b3a8c2ef43819d4617ca1bacea309650d2e75085f2865b179c1f2431f8bce3a3218bc59107c908ae6eb822a860f375c38b41ad835a36b217cc1ad1b5d002e0d6800a85e7178c22342e98bc61122173c5e31b550b763518444844f1a8c243419f833e1112074c22701d10b4619a831683430bfc0d0400989520022019c96100650a6e14d8b4884f70ccc209411982321aba006c3c3001909a6544834a83d309ec5ab41df95f6147a020c04116ad019628a8064820b04145a7411181fe04420d3cde10d46121c0d6853903d2069c39881df04d10a1e5a38cdf0b7a0a1a167c96b02510806313830683bf35945a48b4719be16f4367417d9bc235941008b4d1b6a05f435181a70a72077a15ec2bd059e1e146f18d6504021a8c29c81e91b5e069c3988d9f0a4d0b3e1498e6b057a2a4453f8ab516a90af66b28201035e07a415e87010d461c9436e42bd835e359410082690d461c92157cd65040206bc0f48de1034e1cc41688268855b1284211429589360a5214fc731034d0a561f981a683bf077c39842938526359410042938016367c6d6849b0956149c351853884ff067c24342699b5e36ac1334239969a36d41bc83be84271e8c3bf87550cb507a60058daf0935077e6d78dc30b3100b65a38cdf0b7a00b20d0cb5716aa0c7a0becdb5169a002c24e849b06f236846d6402b805605d2055c32d015505861c88b50828f39fc7438262820b214437640fd86121afa073cb49034a05cc0ef40df8c8a1482055c6230985001e0038b4680130af42f8861d001101ee05f826a809713bc109403188720be2003c00716962bbc0508625065100962b68008803b11941ba4007800e2d22006c47d0789001e003801d0e0e009403d8b4d0bea0ba404b8285057202ec5a28105000a0f1c03a803502c606842cb81990726012c1408b510952046c31d8571052609fc33c85d1001a00c45a5407b969a17d41c381730e0e0004290829316961d6434b4025969a007401285210e0a2d2c5a28ab5032a29fc03d8435028e2bbc179838080f713e40cc8b51073100c604b85f5050609ac02f8238804b2d1406e800112e200c427c401d969a17d40038ab516920ae401283c70e0a29cc0b08b45107600044b888bb00ea037c2c18571003a)) (q (ReplayFast.packedGroup 6 0x275448589f90fd61fb43a0407f969a2d1c029837f08a60fb403f41038e3a359422140ef968e2d1402d8b510912000c029803d16aa2ad428381f9005e2d341bf82ad08a601fe0b9842701ae04b429086990eb21a5a017caff0f46145c085857f02ee1b0c0c6400380fe00bc09a8d79026633d409881370006040c5aa8ebb168a016c15e8e6b199a089c02980a31aa20b7407782f90e3a099c55a8d65168e337c14382b9070a056c6cf8de1062e39cc15f873701560b040cb8ec302d601d45a88ab503f20e2c3488fb502963e1c083416b878e17d404b81b309ee0a040b783950bde064c0fa407f805e04d46bc813319ea04c40818b551d76016c15e8e6b199a089c5a68db506f201fc7c383290146354416e82f9047203bc38e8dbf0e060c5c160868d0d0635940628cdf089a3ed41be8d9f1bc239cc15f836b07ea3b1409c8edd0412095425d832502d63b3c164846304a20b620b5cab5058903fe76181391dba082412a841909760ed2077cd65076501fe5a2805b16a22d1c03f8ebb168a2d1c6f08ccd044e00bc09a8d79005a1cb417c805b16a2367c29387311cd636a415582bf057a0c5c16080ef01fe194c7398b4d06f2337c0998cf505461ab41a9872b1d863b7425d8b55065236d409b81b50d1a359406284c10d22080477c81fc81472a2c19f407f83321b8a017cb550b4e3aec5a2805b057a39ac666822700a6028c5a38cdf005a16f403a872d1b3e378417c85271b521cc418b82c1005e3aec5a2805b16a20af47358b471bc2333411385a7005a1cb417c8d9f0a4e1cc418b82c11b52028c15c85bd19be3d745aa803d05c61224029838b1f6a2ad423689f31aa207e410d82f3060e39cc15f816b1f0e07d41a6830d032635941ca82a901560a641a98417047a3b0c1c18edd0976041c73f85850dee0c2400e817f06c100be76782c906860ab422984b51cfe3be42138ab508da354410d82f3060e39cc15f8edb1de217241928181078e2d4403f866104da0f8c01741819f0e0d341868737029e0bd420c82d91f6a02b42d0417f85f63d1a083cb51007a12241b881071df207820b5c07505722d4401e848900a606440cc82ff081208a40a481d302ee05cc1f2817f0c860e54297816a829706641d5412196a200f424482fb06322eec35f40a396aa169c75d8b4500b60af47358ccd044e2d346da83790652067476783c705922d1c66f802d0b7a028c3968d9f1bc20be42938da905460aac39886ad065a39cc15f8353082e0b0476d84b705ea138c12a832500fe3e1c236834d1aa20dac06284631f6a052a03fc7a316a200f424481910aa606640d081810a2e2ad4236810b0afe05dc0bf814503d607bc0b5840b04da01fc09085fc833b2d545a68329168a016c0298b15024e2ad41c683a1069a19ec50c82a904e6037c31c4127969a2c543d18b510912064455a86690cf605cc0bf83310af214bc0d2820b0e35041e1e7827a80b72d543878107168a049c0ce8053078e06441568b4708a6109c3358961037a0b0c26484cb00b600bc29282d4833b041c0938b4500a61d44156419b956a1b6a093c107169a2d5436f8aff00a60f1c15a819d168e05045a280a303220f1c15a834f08fa02e417f85e5033617642ea84010be203dc093854703e209bc24a41418a0e2ad419486db019e09f2083c141020e2d545a28053168e114c21382e900860b7c17b42e98bea0f1c0cd84c9099614dc017414185d215bc5a681071df22d5418083eb078e15bc2b6856916aa0b8c5a282b5028213242658525005e2d1a0a0cf471f6a0b2476785a7169a0de475d8ccd044e2d140cd831b0bd617640a08d9f19be00b40d6872d047237841518da908260a7c35682ab065a39d41608205028e12d476d82f509c614d41354301820e05d45aa42e9820e3be475d8ccd044e2d142d382e9026633d46b28b4719be00b4260872d0e3a378417c826705560a7c209832d05820c040ba8b5486033b3c16483c7096a0c0426484cb0a6e00ba180c35d169a0de46da8b55030207f402180a112e60bda174cb5505d211b46a842e985d2132c26483c7168a2d1c29b802e83fb0f1c1648ecf1d762d541718f5d1f6a0ad47a385351b3e134438a86ad1cea081476d8ef10b92054c7b5846d03fa35441804175956a05d41cc42e9969a2d540c082e9008602844b982f685d30f9c1648ecf199a089c16e82f90472169c1ae800b169a0de46da849d020e3be475d8b5505c62d147da83231e8e367c6d48dbf0e0608fc5a38cdf0b7a0ba46f0837d0d5a0cb473a82c1040a12d476d85351de217240a982a71aca0c0620c81ab06010f9e5a68b5500a6064458a83310a1e0e365aa8ab50b9d0cc65a687a30da620241f742a39b6a1c546b2844283bf14cc0ef82b084c30aa41f34107999a089c5aa846d035e0be46a88d650766169c38e826700a62d141a78233025e0d7475d82e3020e0f3c1a38b46820f39fc0838ecf059201247a38b4719be0a1c15685bd04020e145a68db51cd237840d3831707d61c4c34f871105560b047da8e75028e19bc23184b505ea3b6c12882090476095413041078f162d5455a83cf13e623041c582a3055203441b486b10cb21a640bd81070662150c0cd857b0d720e321f5c0010652033c06243b7909e218c40283ea87271c141c9433f90a21e1419f417593e604bc3c582a90b02) (ReplayFast.packedGroup 6 0x33341138d9f035a2d542368d5105ba149c398830f004639a415f8295065a0b045a8835d1cfe39cc743872b1d863b7425d820904661e2c0978ab5092606446b28a89042a085c5d485a70c822d140298b4719be16f415c80ab072a058409c8255064a00041e7834f07e2004432b81c713e6017c15480d106d20b4437080670ad5000611982e300a63be420c836708a6012421382a71f6a0b7c00040678d9a1ae426e4023968a019402982ad168e2d142448b55156a07e401e800300ca085410b80530046066417f826d09f2096428082ed03b60a44124893100ce2492011c065168e0ae45a2803d16aa2ad4029834d03ea0c340c98395011627cc34882a90046045c1de81b8811701fc75d80651bc233341138d9f035a2d542368d5105ba149c398830f0e1e39ac15f8295065a0b045a28b470b7a337c39b8e7f1ce6053c7618edd0976082477c85c9064a2ad4186834d1f0e014c17a84530832109c16c8fb5015a0caa03fc03f16aa2d14001806500a60ab45a382b9156a07e401e8507042a085c3208053013a27cc3a8839312ae1c340d885b7056e1bf42e3808b04da0f94245807e813b2d1c15c8507042a085c5d48ab50c82014c229842701ae06c438286590a42022c15b85c703320bfc13683e509f2099418584ee80ff02f42774065813a3aec113800b1b6a2d341bc849d16aa2ad473f82e30b4e11b46a8830f05ba0be41e48095047e0cb4160807f013a01945aa800300a62d142368ab51b3e3aec1878227169a0de46a882dd012a002c6da849d05f20f2411f832d05820ca42d38641168e086c38a80e313e6230458a86910b9e0da41d181550af221ac43180e7024e24ac0ef40e7962a23044f9834d07420aa4543814c81c72ad40fc847d079e11b41878ebb065239fc76786eb04020b2425a8f870e1e0d340fa8e6b018a064c6f08e73057e3ed40a78edb051a0fcc05f822d0bd101fe5a88e6909260d741f582331ce60afc6b28fb5025e3a1c3958ec31dba082425d80e306522ad44f988c1162a1a44094836900fe04fa071cb45168e16f466f8ebb199a3b3c17a82c9009209547a383251b3e054c6f08183049a134c138407f8a420982036c03d017e0bec07e4065813a3aec5aa846d061e089c5a683791aa20b7404a800b1b6a127417c83c9047e0cb41608ab51cfe0b8c5a28ef901ee000c5a28b5508da2ad477c809d1d760c3c6668227169a0de46a882dd012a002c6da849d05f20f2411f832d05820ca42d3864100a62d1c66f821b0b7a01fc05d805500da27cc4608b1500be05d41b481491f6a39ac09382d700c901b60018b5508da0c3c04e8ebb199a089c5a683791aa20b7404a85a71b6a2d1401e8ab503f2367c38a8de10d5a39d4102800b093a0be41e4823f065a0b040a38ec31dba12ec10485c9064a36a46df82e305ea038c20c819106ce01b41f580f5046501b66f0846d169a0ca46da8ab51cfe39ac07783051f6a03140978a7f08f201b203fcb4700062d145aa846d156a02742448ef91d760c3c6668227169a0de46a882dd012a002c6da849d05f20f2411f832d05820ca42d3864100a608f408580f313e6230458a805f02ea19a41b483a31f6a39ac0b9807f0afe1b4c2bc806501ce06940c8852f03ca082c27740f3968a2d1c2de8b5508da354410d8cdf000600f455a81f91b3e027475d830f199a089c5a6837905ba02540058db5093a0be41e4823f065a0b0473f86f305c6169c76782c9096a038c0c880f306ba0fac1198d650cde3ed402483371db63d1c73a8ef10a6a3a1c2e4872b02a60bd420c82a681e70b2475d846d061e089c5a683791aa20b7404a800b1b6a127417c83c9047e0cb41608ecf096a367c6d48dbf168a12241948ab51cfe39ac15f8edb1de217241928de101de0c147da80ad018a04bc53f847901e601b207bcb511cd2124c0ba835d07d608cc73982bf1d9e3ed40248e871db60b2425a8f470e563bc429a82f50b9210640a982a681eb3ed402482a681df0f1c24480790c2e043c116826c81c73b3c2368d511d760ca41bc8e7f1f0e1c3c1a68e6b018a359473982bf1f6a0cdc7438edb04c6138c0f340658726230466f8b4708da354416e8d9f1b523be47c3834d07421a9c6b28a291bc20192051c50f043d02765a6809b16aa000c5a2803f0c822d3455a81f908da00f423f83290a0e14845a3802f0d1a05a40bd86bd03761bac100818d0fce17a41d084f309ea1b14036409b96aa0ca455a80030c822d1402d803f0a0e07e401e852101ae242c4f589f90136020c1dd82b104ed026e35e81bb031a1fb43f588050e81025617c83c907a901fe5a280e305ae04943ae880701ee03d41ab4071999a2d141b5809480db1594038809d00da05940fb8167044500fe5a88a89113e274c1e8890516a22a240fd8113113e274c284803e801f063c007405b90a62a1c1d64003968a016c5aa80ef0006026c0838b510a0e01fa04dcb4500b62d445aa8003026e2d1402d80ef16aa000c1948133026a0edc3d1813101462d4401e8aff00a61a3455a8507074229cc08f81f902d214840c986bd035206ec181809903d6056c5a38b5108fe163c05c86ef013604720adca87156a076406b83dd121627e436b41378a0e01fa083cb510aa62d1c01e8329026604d41db87a30d1a2ad4283811f02d2148435e81bb040207644e180d7031a))) (q (q (ReplayFast.packedGroup 6 0x26004878503ea2d52004c07316ae00e40048b4516aa1c3c5a8803d156a0f642fa8b47055a0ae404b865709420874006805303f2248421d861d0c220dcc188802702d900e66f08d510c1a337c0cf82f90b4e00e46b286a10e3a099c3988b550e1e39ac15783171df201cc7da8f871eba0b2473f860d19be067c17c8d650d421c741338731168e2d142de8ccd01f21bcc7a38ecf1cd639cc6cf8e8706ea1cdc25a814f0a6a0e0476d84e30b92054c045403980722d445aa870e80d71654393403980722d540048b45004e0c643874039968e01cc0048b5500de00e46db8de1168a16f40398ebb059235443068ccd05ba0be46cf85270e6236a415e8ef90b4e39fc7da8f871d9e337c10d82d3065a023c1608edb096a3bc42e483251eba0dbc20c85b1010e35941a84039968a122417d8b57078e00f40df8ab50abe17d45a38097007210e406a80d10842035c09680af07be0d8201ccb47012e0ae45a2848916ae0f1c2af85f50072190403c80bb04b601ac0c980be80f32d1401e855f01ae03b41f483f9008e19342d9819303ad00e65a382b9168a2d5c0ea85f5054a0a14262803900d501be5a28073059237846a8860d199a0b7417c8d9f0a4e1cc46d482bd1df22d542d38e7f1f6a3e1c76783791aca0b6c347832d00de2d5404d406f9d76023c1608edb096a2d1c66f8ef10b7a17240558325010e16c420c8f5d06dd00265aa800900cb1e1412d400996aa00245a8870e801301cc5a68db516aa35442d382c9013e367c0048ecf1bc2183416e82f904721cc46d482ab1d76023c76d8ef1057a0cb416084b900ca3d1c11d870f1cd639cc1948e7f1f0e35941d98715029e16c412a834d062901965a28b5707b2176c03c870f0632025403f40099bc201940048b4680cb354416e8d9f1b520aac5aa870f1cd639cc57f8b45007a027c23d8b4d0f4636d473f8b4719be086c28b808505923b3c6a8860d05ba0be411c8731057a36a4155832d1cfe1bcc5aa870f1cd639cc1ba84b51e8e3a1c1c08edb09c608ec55a8b4d06520de46da8f8714e61e3403886f104aa0c52004c07316ae027c17d8b4d0f462d540378009168a02e411e84a100e62d5c0e682fb0abe00f423d8ab50e1e2bfc53983610326019438483b1075e02bc054c0cb0e65029e6da8b4d1cfe021c0958712813f2d5404f878504b5027e5aa809f05923b3c5a68b5501363aec0be8de11aa218340d782f904721cc43878e6b062e0b0425a85a71aca0ecc38e82ab011e3b6c7788ef90b920c947398b4509122ad45398193074201cc5ab83c71b6a39fc7da8f871b3e1c540a785b1020210641508367001e0f3204fcb510e1d026e55a81f9037e1e8c283848500b6158415b852103b21af44e08b4513f200f42c6818c812b0ce435b408f9cfe1bcc02b408b9ed613542e5834880072d44544878d0f16047c13e83df000623f4289407380e6026c1a18b4480e72d541038b5500e6064c0c240738f622d54577809d01360e2455a8073011e2d140458b550e1e026c0398094811f023c21e80d0812b1ec45778389013a2ad45a881f9007a2d1c38582b9012e05bc0f580c5092a051404f8613048a093c0b682430e71022e5aa8179156a0c34341870f16a212243d88aef013a026c1c48095011607fc5a3813b0572025c33080751382109c06a85890442029c054826881a3046c30240c584f22484213873a80d72d145a3810d00d503060ea8264813b0f2c11b409b969a2d540454095830a0d343c5828881170ca41a6839e810f39d4743826280ff2d442af80bf05f60c6423e83c30aaa09741ed407396aa01cc4b88973032a061203bcb4d161a25c44b981950f62069407283870c4a08c413a4073968e01cc2508b5500a62d142298b4d0c0d01ce5a28b5500a601cc5aa860680e72d3422984271382001c36440679b9a04446e5406589de2d1405c847f007a157c31880bf00f601ca02fc40301b2036c0e4403f807e2d1401d80530559016602482330679015e337871f057d00ee0008b5716aa1b243d881e9007e062c5a28053168e114c15c8427072a25cc4b883cb0f62017c5a2846d156a065437283a914fe2d442b28247091200ec55a86e516a21ec42e38253094a292429783d30642070201dc62503ae193401d81c300fa0a042778241084202bc1b0403f969a000401f405596ae1ec408a403f96aa008e5ab8b0d03d1004e0ee8e7480070efc5a840018002000c1a18b448007008c5a38001168a03ac0018b5116aa3be40ba8ecf199a089c5a683790b4e2d14016872d012a002c6da849d05f20f2411f80031cd20c5c01f8ebb05820b2425a8b4716a22d546b280230b7a337c19482e308da08cc6a8830f025e01240098e73057e03147a3828f1db63ed429a82f51de2095420c8153054d013e7a98f6d1f6a0a2a011c00316a21c3c5aa40139b3e0cda007c3c7091200f42af8109003616ca001c001168a2d1c00183330dd5000e77c8ccd044e000c5a685a7168a00b4396809500022d1c00785bd19be00f45aa8ab508da026c0fc84891b3e008c0c883ab036a15bc009805700aa013c03b859d080e10140608059036e021c0f14023968a0af4236830f065a3aec1608d5106f62d3419483791b6a33347c3870f069a39ac09080c51aca39cc15f8f471f6a0cdc1a98de10e560dac07f400180fe3aec00180651bc2) (ReplayFast.packedGroup 6 0x2d445aa8049046500565aa80150652141c290401f96ae0f1c1654015968a169c1bc87a3168e00e40348b5716aa00bc01b8015004a39fc6f08d510c1a337c0cf82f90b7a013c13387310de60af419680fb05c63d1c77c8fb51d9e016c0a08ab51aca035c7358ccd13d627e473982b106ea3a1c13b802111fa14d474a872b003e17240a982a708321bc437b8d9f015500965a38009029605ec059809303a2035c072890d0105005601c800916ae00dc0528e7f1bc235443068cdf033e0be45a28d9f0a4e1cc402b8e6b0d3e0af418b819116aa154c55a802f007a1c245a3819906f216f42d38fb501ae01a42138e7306ea008400a8b5505c636d473f8e7313f227ac3d180fb1bc218340cf82f90a4e1cc434f83791df23d74767805b1aca0ac46668071014e09dc378801f11fa095420c8e95064a0d9c12584d11ed60a2a00acb57097e154c0c882b901820e5c01284fb0ba6175c00a833b05de031c3404057805e2d540a04039805e2d545a88140806f00e41648ebb16aa00dc1718f4706f200bc77c8d510c1a002c66f819f05f2126c5a28b470b7a169c7da8de11d9e013c1338731047e01a419682c1096a14d46cf806f00723ed40178ef9006e35442d38cdf168a2d1c2de804f06f201a402b8d9f1e8e0b247678ebb1bc218340cf82f904ce1cc4005849b047e0cb416084b50a6a2d54171834306f636d46b286a10e2a1ab473a82051db63bc42e48153054e10642d8872b199a06aa037ce7f011e3b6c77885c91aca054c15384190b62021c66680aa80b33d1c0178ef905923b3c75d8de10b4e2d145a385bd1aa2337c0cf8ccd05ce086c02581a70c1a0be41338731065a0b0425a85351b3e2d541718fb5068636d415180130d5a081476d8ef10b92054c15384190b62098c6b281aa80af3d1c1648ecf1d7637846a8860d19be067c17c82670e62002c24d823f065a0b0425a853516aa0b8c5a88e6900ae2d541718f4705923b3c75d8d510c1a337c0cf82f904ce002c24d8de10e6208fc7348317058212d429a8379168a169c1a18db5055639cc15f8edb1de217240a982a7083216c414786ad1aca1a846cf871480af39cc026c2e5063e16c400f826a80732d5428380390652148201cc0391cd60de40348e73168a00e415e8e6b1bc235443068cdf033e0be42d38b470b7a1e8c5ab804f04ce1cc418b804d1cfe1a7c1ba8e8701f62d5401b82e31e8e00240178ef91f6a3b3c02d8ab5199a0f146b289eb13f20ac401082770a6a23f474a872b003e17240a982a708321bc437b8d9f015501365aa8329009a141c290404d96ae016c0048b550f4603ec1e289eb13f20ac43a2403996aa00bc0a0403796ae0024307861b168e06445a2810f006e003c5a8803705923b3c0048b4516ae00e46f085a7168e16f46a88cdf033e00bc66682e70436012c75d8e7f0c1a0be413387310de6015c76d8ef106ba069c25882c1096a3be42e483251eba3ed47348e7305ca16c420c83671ed61354145835f08c605846b28058801f176c1e3800f09120bec14e82fd02be0ee42c940398a9a2d1c0c883c70bb600c403d860f0c36014402684a7012219540b1815d092a140c0f881ed09de120c5b0808d007101a66a88cdf033e367c6d48de105b61a3a032c4f9023101666cf80aa809f067c38e8d650d4100de0048b450a7a0c640178b55028100be0048b4716ae2d14313805916aa00bc1718f471bc23544306800b19be067c17c849b00122d1c5ab8b45040239a414b85bd199a0b9c1338731062e086c5a8862707b23d742d38ecf06f200dc75d83470592003402582c1057e39fc6da8e73096a3b6c1ae8d6505ca3bc46cf85b10476093412a818309a2054c0274059801a2d3201bc7a300122d1c5a2820116a22a241a280b907b2189c25089d3113e2bfc2bb87210ae615fc361818d0a4616d2017c00903222d5c5a2810f006e00245a28b5500b200bc3828b57168e2d14004820116a22d541a0819a806f2d342fa8010805f2d1c5a280b9094200240c8810f16ae0f6431384bf018608045a88b55006e274c017806507ae034c06782a1109e214c08f872903761bec108809913d627e453780b7056215d42fa818680cb00241ec8627097e030c5a38b4504022d445aa802f04220d040ca40378a9a02e45ab83d9009211f435882fd08f200da017c009168e2d141008b510c4e274c5aa8ab507b212fc061854d1512227c2bb872102a2063401786c301460832012c5f90049017619380688097367c169402782c60bfc0ac815680132d540328008803f3b3c00f40098012009c1a18b44803f138c00f8eda80433b3c16484b4803f0d2c1fd83808033008400f8019168a02e411a4039819a17ac336402796aa2ad40138039168a11f45a380b900e62d5c1e38ab50012129c199803d04f607e430e86110e1e01741b2829d06ee0e6c1ce80a880732d442494027804e0b247678d510c1a337c0cf82f9047237843988db50b4e086c38e82ab169a0de40098ebb040a3b6c778829f065a0b0425a8b5500120db40398fb51f0e3be42e483251aca2d1c5a285bd199a337c2d38d511d9e367c0d5872b0b6210647ae836e804f00245a68b55168a2d1c0138051094e02e40448ab50e1e2bfc1898b5108fe00f4539850703f2064c0ca80bd0d7a012a013c009169a026c5a88a89113e000c4e983f714e5)) (q (ReplayFast.packedGroup 6 0x3600381f516a9001e0038b5480131c1c15480de800f2d440038335032200f42a98b47001a000c0038009169a0ca43d18b47001e2d443c682a914e22d3458a80510aa600f40c883350ade12240e281950a421b641eb89c107de243418e400f800e00245a68b4716a21e8c117803d03220cd424482bb074e06dc0d2829a801b21441508b510912018c03e8142801706a42db400980060e2c5ab8007168e002430d860f057201445a88199007a0cd42b784890a1a0aec0d1801505da0e741cd8171003e1d3c31f807d08b202c2004cb4700060e2c5ab800716a201d40a540078322000c46089f307162d5c0048b15168e001c0068b51033200f40c888c1057201d400a8171042a079400b802703e60f0429e800b0b09003655a852d01ba0d6c114836900a60cc40bb400b8642068a004cb5100060e2c5ab8b4d168e06643308014800f064400188c113e600ec55a891a800b35941b583511b96373403386f71046194a001c00316aa11b2001ccdf04fe35440cf82f90b4e000c3d8802f0e3a099c005849b1bc21cc411f800f03162d545778009168a0d0c73f8b471d9e0b2404e80111e8e00340038ebb0036000c3d8800f16aa00340088aef013a062c0218021168a00f40048553000606440078343168e025c002803f156a031406888d711ba13dc31884ce80431b244b9819a803739ac18b82c1096a00847d980230d9236dc0e78dbf011e3b6c778823b004a06445a382b9055a1c2c32b89bb0035009677c8304804300245a28b470332000c3d88aef013a003c0c581910686025c15c8005007e008403a8015156a005c0b8821501a2009c014401b80a6159c05a400783321b7c0208007004900360018b5516a2010c00d8f5d16aa0b8c1648ecf001e2d141a18e7f1bc2337c13f8d51033e0be42d380030f6200bc38e82670e6239a434f800b093608fc18b8b5106ba1cbc25a80111e8e00245a380071d7600c476d8ef1047613442de8005001a3be42e481531ed63dfc0198b550006003c5a2834307d62d42019cdb7039e39cc17285b108323d447b38f7b06aa0b3410c82b3065e135c1af8d6508c63334101401b8d9225cc0cd400780820014003800d04ad00465aa80030f622bbc04e800f031600240c88b4506862d1c04b810f0a9a004424480330b5200d4001800f168a00445aa80090322043c019801b0d9225c44b9819a806b0c640368ab50a7a00fc062401196aa000c0078b45001206440878b510022010c00d86c912e6066a019cb45168e00240cc800f00221d2c0ea80148023003c5a280030f621d2c4b089d305c2001c00889c280372d1c0ea8075003500c67348b511cfe0d7428c400f80062d345aa800f006a001c082400f800600245a28031168e00dc15e8cdf04fe2d345aa8f5d06f236d46f08ecf1aa2169c0c88553007a067c17c82390e6200bc38e82ab065a00cc75d82c9058212d401c8e6b1ce60afc76d8ef1008a39fc0078009168a2d545a68037006600e401e8553032203bc011400f9e8e2bbc1718023047613441008d9f001e3be404285c90b62054c20c8f6b1ea23dfc7b38f7b06aa0b3411282b3065e135c1af807108c501165aa8b4d00060114303403996aa2d3401c800312e225cc17b4045800600245a28031168e00dc0cc8b55169a06d402884a7034201dc333403980062c34022403380062d340198b54806f2d540018b4d15de02844b8897303362d4201ac2130f6203c4144813c80632d545a6800900060014011400396aa000c236402f99be3594350401b968e0ae400d40258cc20052010c5510395007e2b78191019205c4040400f8f460f0439e83fe80072d54004819116ae2d145a3802f001e2d3433083430bea025c03a8003033200f42a9848904da00540b181db1262007c55a803b0189000e0048b4516ae2d1c0078661169a0ae400180750036354466f83431bc200bc77c85a70041007e1e382b90bea064404b8ab50a5a01740d9401b878e2d1c0c8854d021e176c018807b006a0bc4141801b03de0434070805e802b01d4244826d074a058a001cb55002a2d140078b4d06862d1c04b8b570bea1984017800903222ad4001819904ca007c0128b57169a14f403a862b0a19009601f80d107220f8200fc50715fe1a540cd875912c601aa00ac00916ae003c5a685f5003e2d140078b4d16ae17d40178b47001214f426c80c116aa2ad40c8810f002a025c15c83e901da011c140401581ae02ec5a382b9021a13640608191021e153425f80970bea0d0c032828105d6034403d8053058d000e5a880030465003e0078f47002a0b2475d8037005e3be46a8860d19be067c17c8b45168e16f42d38de11d9e0094007801506f20162012ce7f00420af46cf85270e6200946f08d510c1a067c17c8d9f0a4e1cc46d48b551cfe0b8c7a382c91d760de477c8fb51d9e0d746b282db09621a3c160808f096a3b6c29a8ef10b92054c15384190b62021c66680aa804b39ac18b82c1096a14d45aa82e31eba13446f08d510c1a337c0cf82f91b3e149c398869f168e3d1c1bc85bd0b4e3ed476780691aca39cc23a8ccd0155008673f8b5505c63d1c1648ebb0c1a002c0cf82f909363ed47678b511cd20d7414b8d6509621a84160871d009612d41338e730a6a1cc4026400f802a2d5c0048037168a06445a3810f00c20f1c16585f1001e) (q (ReplayFast.packedGroup 4 0xd0c0048b470572001405c847d000e2d5400180010e1e2ad45a881f914e600f40c980dd08d611c402980bd06ca0e5401540098012001c5aa8b4d0006002c0fa4009999a089c2d3802d0e5a0be411c8b470b7a337c75d8b4d06f236d40038b5505c6000c7c38009034e1b546f081031aca354439882ab0e261304009832d063e0dd4102800d16a239ac090837b06a63d1c6cf872b0716083c7618fb51dba12ec7ae801c801300145a3801908fa001c5aa8b4d0652000c3878ab516a207e401e800114e61e3423882a90d220d8c1b281890ab6184c0048260801b001c3878b548003000c5aa88c1156a015400089f31235001e00280070006189c02a4007968e000c02a8003000a2d5400083cf068e27cc4608ab512350016002800307262d5416782f6800b000c00380110f161e340028b5516a21224154800d0cb2156c1ac83a0801b0044001878b0f1a0aa44f989c0800b003400380110f0a354430681af05f2180c2d3878d00061e2c1548d651b6e39ac1498e7f13e60e3c4e08ccd168e337c10d8ebb04be16f41158de101d2367c18b80ab1ce6023c00282c1028e3b1409c8edd041212ec00780ad16a900460038a73156a2d52006c007000600345aa878b0f1a0aa41c68393156a048a007cef90b9212f47c3841916aa0d9c1d08a290799) (ReplayFast.packedGroup 0 0x16962d145a48b4f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800840000004000500000000000004000a000000410200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800840000004000500000000000004000a000000410200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800840000004000500000000000004000a000000410200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 58, 85, 87, 102, 156, 158, 174, 202, 207, 219, 226, 229, 235, 250] 0x40008240800840000004000500000000000004000a000000410200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
