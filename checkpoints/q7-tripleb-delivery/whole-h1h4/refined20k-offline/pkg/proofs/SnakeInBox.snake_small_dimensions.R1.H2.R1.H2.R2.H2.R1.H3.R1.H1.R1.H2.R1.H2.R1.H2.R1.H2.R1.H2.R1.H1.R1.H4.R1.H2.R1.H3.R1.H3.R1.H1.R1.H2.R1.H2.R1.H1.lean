import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1111c5)) (.fork (leaf 0x1021842f851) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x13224444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c437851) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x10d1a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da394718c5)) (.fork (leaf 0x10e195) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee39c6b8c7)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3182b) (leaf 0x12589a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1121dd)) (.fork (leaf 0x11018f) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda1ac32863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbcd722e2)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d232463889)) (.fork (leaf 0xe619c31823) (leaf 0x123816))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e634c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc4b837) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b45582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x110197) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11a804)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1da1b43584d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x116a2b)) (.fork (leaf 0x16626c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x19222424809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xc4581300)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd619431823) (leaf 0x122814))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c6985b)) (.fork (leaf 0x15623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1941a825)) (.fork (leaf 0x1722d44a835) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc31853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d2394628a5)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ea3cc728e3)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722dc4c839) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c456891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1762744d81b) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc0d7a2f2)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x124818))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x11518d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x20230440841)) (.fork (leaf 0x17e2dc4b837) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d439835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb7d68236)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c234467851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043f841) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc7d8830e)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619c32863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2844f897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1422741081d)) (.fork (leaf 0x17a2d459835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc31853) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023f47d8dd)) (.fork (leaf 0x15229c52889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1be36c6b8d3)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3446784f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227448821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62744d893) (leaf 0x126645274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11d88a)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b432863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2dc53897) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c470881)) (.fork (leaf 0x1622b45588d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb5d64234)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc35867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x112a23)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846c8a1)) (.fork (leaf 0x16a2644a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3945a8a5)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xda1341680d)) (.fork (leaf 0x1762d459833) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422744d895) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc658523e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c63847)) (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63cc71873)) (.fork (leaf 0x17e27c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f636c698cb)) (.fork (leaf 0x19623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c4784f)) (.fork (leaf 0xda1ac3282d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c62cc51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be35c6785f)) (.fork (leaf 0x12e25449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f22e45a899) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x102a03) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c456831) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc2d7e23c)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be344678cb)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844f891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b23544a855)) (.fork (leaf 0x1ea1d439835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x5602c)) (.fork (leaf 0x1da2f45688d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb9d6c236)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x18622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2cc51833) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc9d8c240)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c851) (leaf 0x121892))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x10f1b3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1d439863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x110a1f)) (.fork (leaf 0x1111a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13e2644b893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1b235c6a8d3)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3446784f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12223c46889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbdd742e6)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2cc4b837) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e470881)) (.fork (leaf 0x10f1ab) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x115197) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb4d62234)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846e8d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f636c5d89b)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11f80e)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2d452895) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61dc39853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb0d5a2b2)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16629c51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a228448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e43b839) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c456891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4d893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11e80c)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xee1a433847) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844f899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xda19426845)) (.fork (leaf 0x16e29c4b837) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc32835) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x4e01c)) (.fork (leaf 0x1622b45288d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c71867)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xb8d6a236)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1161a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2744c895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0x12622c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x120810)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f63746d85b)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x102145) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f63cc6d8d3)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be33c6588f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c22844e821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224446889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235c69897)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10e18d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2dc53837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21d439835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb6d66234)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a2744a893) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17a2ec568ab)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x2022043f879) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc758723e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a232463889)) (.fork (leaf 0xd619c31823) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f63cc59873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c6985b)) (.fork (leaf 0x1962ac45883) (leaf 0x131832))) (.fork (.fork (leaf 0x104147) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722dc53897) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc78881)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb2d5e2ba)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13625c49883) (leaf 0x110619268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021f43a86d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc357f2fc)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 5 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c48821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x10e1dd)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1d42a835) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2744d893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xbbd702de)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1be35c678c7)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235464859)) (.fork (leaf 0x18624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xcad8e240)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842f821) (leaf 0x121812))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3746d85b)) (.fork (leaf 0x15224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x10d1b3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c436851) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10ea1b)) (.fork (leaf 0x1101a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x115195) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1be36c678cb)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3182b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x11218f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7506a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbd5732e4)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31843) (leaf 0x123896))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f470881)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x114197) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb4561234)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1a626c49883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc4d82302)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1c61ac32863) (leaf 0x122894))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be36c6585b)) (.fork (leaf 0x19623445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2e45a835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d22a452889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1d239462865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15629c51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6789f)) (.fork (leaf 0x16228448889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822e45a899) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e43b859) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x1822c456831) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62744d81b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc157b2f4)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1a433863) (leaf 0x124898))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844f899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x11718d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xba15426845)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235462855)) (.fork (leaf 0xea1cc32855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x87)) (.fork (leaf 0x1da2b45582d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb8569236)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f1a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c64859)) (.fork (leaf 0x20220430841) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x114a27)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc8589310)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe619c32863) (leaf 0xce595242))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e2844f88f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1922a444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2cc52835) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc31833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622a453889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c4784f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c4568a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1762744d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbf57723a)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d234464889)) (.fork (leaf 0xea19431825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746d89d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x107607262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x20238460881)) (.fork (leaf 0x17a2b4558a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb6565234)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x202384688a1)) (.fork (leaf 0x1aa2644a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x2022043f87d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3945686d)) (.fork (leaf 0x17a2844e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc6d8623e)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19231c62889)) (.fork (leaf 0xd619c31843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0x19626c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x101147) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc7e881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb255d2b8)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d44c839) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x104a07) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12222408809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc357f23c)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de344678cb)) (.fork (leaf 0x1ce19c31827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19e27c4788b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21d42a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x5702e)) (.fork (leaf 0x1da2b44682d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xba56d236)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2744a815) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3946a8c5)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0x14624c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xca58d240)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce324638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14227c4d897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15226444809) (leaf 0x130830))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722d459835) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1131a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3446788f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224447889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11d80a)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d232462889)) (.fork (leaf 0x1c61cc35863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ee2dc59837) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e460881)) (.fork (leaf 0x1161ab) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb5563234)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1da1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846c8d1)) (.fork (leaf 0x13a2644a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1da394568a5)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3785f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11f88e)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae33c63847)) (.fork (leaf 0xe619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0xe618c29833) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22c454889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb155b2b4)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de37c6788f)) (.fork (leaf 0xda1ac3284d) (leaf 0x12689c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1662ac51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d454839) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e42c839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14620c11803)) (.fork (leaf 0x1622b448831) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11e88c)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1181cb)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4c821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19e2444788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xda17426845) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3646a855)) (.fork (leaf 0xea1cc2a835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x4f01e)) (.fork (leaf 0x1da2c45688d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb956b236)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0x14622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2744681d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x120890)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619431843) (leaf 0xcf597242))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63dc79873)) (.fork (leaf 0x17e2844f81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13623445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x103145) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2d459835) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61d439853) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1d239c728e3)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de33c6588f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc54839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b454831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc05792f0)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca19422825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10f18d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x85)) (.fork (leaf 0x1da2b45588d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644a889) (leaf 0x139842))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11b806)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2b452825) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1722dc5a8b3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0x2022043f861) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2844e81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc758730c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b232463889)) (.fork (leaf 0xe619c31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc53837) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc70881)) (.fork (leaf 0x1762b45588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10d197) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb355f2bc)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16625c49883) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1101b9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x15222414809)) (.fork (leaf 0x16e2d459893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4d81b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc3d802fe)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c6584f)) (.fork (leaf 0xde1b435863) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844e899) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x10f1dd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1942a835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbc5712e0)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469893)) (.fork (leaf 0x10416f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1de39c678c7)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1f23646a899)) (.fork (leaf 0x18628c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xcb58f240)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x204c469439791b62e0446c439594b221f446941d193e2074455d439390be2dfc4314391958a28ac5c68a26871f25ec4be8216871b17fc55a438b88320e26265849e870f13345338abc86f3238c1bc4385925a24a4568438387b60f0c1bdc37d06fe083a1acc359118a0de6473821c86ef180c55a4375957a132c1b9c09104c90d8e206842714960d8a1b8c127025208621b5cb2d0e310d8e3fd89d3133d0d7643d887f042d0d6e1ed8ab486b32b0446081ab11890d5e7a98f6285370a6c6dd4353853636e21a7c29b1b6d0d2e14d8db486930a6c6d94245848a333a1a3c24519990cae1228cca865309146644327848a331a12bc25719810c9612b8cbe8647095c65e432184ae32ea18fc2571971097612e8ca286330974650430b84ba327a184c25d19390c1e12e8c9a860b002c6494301852a30ea17fc29518710bee14a8c3685f30a5461a42f384be3062133c26718110bc61338c0684fb09f45fd429784fa2fe212dcbeb052e096c5ee42ef852e2f62176caaf0ce10ba6559859c85cf2abc2bf42e5956614fa171caaf0a550b66557852885af2ac418c42d3955a0c2a163ca410af21c6215dca59102a270215bcab5007a03ba159c2250ae2221c2b2429b9b5e00046d841cd839a2aea140cab90d8a2d4436142639822304c130c57b1581097664b82271931095e65a8cb702d72aec0b5867d157909566528b0f194d093e6688cd3033b067455d4245998608ac66240cb8ba2032c55f41019906320462a8b0918ad026e0808c6c8017002c63e8c6d0216002c141829518fa026c6158c3b189a002c14a825f18fa026c63f8c6318ca315462b8c4918720a6c614410b987e2c1c620409b98da308457c8c2280170acc04d8295187a0a0c6178281183e099c607810b049e095412b825d048a002c7b08f5f173d002e0058bac848b09145dd425d84c22f1212bc25d17a5095612b8be2849f093c5f9410b84c6300204dc2950506097c133827d18a2314c61f8c41187630ac6168c21183630245fd810b04b609545ed8bdd17ae2f2c04d8bc882172fac5f2810a85670a54141825f18ce31a462a8c570532313461d8c2d053730646088af318250a6662b8c55187e2c046204297852e2f1c1108bc8852f09545e54295986208a4619428384be0a0460e425f85060a5412f825b04aa2fb45f78be717b62f745eb8bcb01322f2214ac27d17f90a0e1338c0a85030a0413e826317fd0a061338c0c84fb2fd40018bf684cf300c1128c0484c7093c12f8bf0849f095c1278be084af097412b8bd084bb098412e8bc284c309841318f5f1eba2e72131c00b175509861228bb884bf093c12d8bde849f095c1278bce84af097412b8bc084bb097412f8f5d1eb62e6a12fc00b175109761228bb684b7093c12a8bcc849f095c1278bbe84af095c12d8f5b1eb22e6212dc00b174d095e1228bb484ab093c5de825504ae3d5c7aa8b9484af002c5d14255848a2ec2127c24f04aa3d647ab8b9684ab002c5d2424f976609165588bae80172ab45d0400980122d3c005424380122d34005423d80122d2c005423580122d24005422d80122cfc005400780122cc40054005800a2b84003422b800a2b7c0034229800a2b740034003800a2b6c003400180022b64001422780022b5c001422580022b54001422180022b4c001421d95662abc566421995622ab45654217955e2acc564420f955a2ac4563420d80162aa400441f580162a8400441f380162a7c00441f180162a7400441ed80162a6c00441e5952a002a0efca9300150756543800a83a729ac00541c793f6002a0e1c9f7001506f64b1800a836f20b400341ad9052001a0d5c825000d06a64118006834f2074003418b9036001a0c0c7f1000505fe3f7800282fb1fb4001417b8fce000a0bcc7e1001505de3ef800a82eb1f6400541738d32001a0b8c697000d05be34a800682db1a4c003415f8d22001a0a8c68f000d0536346800682971a2c00341498d12001a0a3c6550005051632980028287193c001413f8b72001a08dc5b7000d045e2da8006822b16cc00341118b62001a087c5af000d04362d68006821316ac00341078b52001a082c5a7000d03fe2b1800281fb158400140ed8abe000a074c55d0005039e2ab800681cb155400340e38aa6001a06fc551000d03762a7800681b7153400340d98a96001a06bc549000d03562a38006814f151400340a58a3a000a051c51b0005028628b8002813f1454001409d8a26000a04dc50f000502662868002812f001c2858004812b001c2848004811b001c28380048117001c28280048113001c2818004810b001c28080048107000c27f80008103000c27d800080fb000c27c800080f7000c27b800080ef000c27a800080eb139c004407389c20022037c4dd001101b6240800880d71004004406986520012033c32300090196190800480c70c7c002406185e6000202fc2f100010176177800080b70bb4000405982ea001202bc171000901560a6800080a7029c002404781460012022c0a1000900d604e8004805302640024027812a0012012c0630009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xba22c8c16b156619fa17ac00105e9162e4628ac08b0b08b44b64581844e053a203c22d080d15fe115869a8afb089403840ef81de2ad2078c0f1156903d607a8ab48af7088401541cf839e2aea2b1c1b1157115860d98ab8836b06d455c444d889a2b0a223c447158511262248ac28abf089c32d426984d22af2135c26b15790bae00382ea84db09b455e455d889e2b0a2adc6c31571156635e8ab88aaf1b1455c45558d7e2ae22a9c243151915465138ac48a9f002454c454d94462b122a5c79b157d15265168ac48a8f28a456244a189422b12294c2a3157d0a961528abe89d308942b2430b8f3a2afa17dc797157d09f63c98abe8217002427440b3861602cc6458c831902042c0598c8b020232046418c8d0c6231b46388c5b04fa30fc0658c4082172ad409740b38a520bec636810b0a8e14a4059827d18ba310c17c8509049e0bc414b851305de2f545738bd68a8f14a455a8c5718b602cc13e410b98aa316c085827c816730fc0598c408a8b07dc16882a8835f06bc55c44f1958a296c37984f08a7f031c061820e8a7b2ad43d48579071914d640a83948a632aec0b081d903ad14b647d88ff15a1144e2898be885f70bec63a450d8a1a3c9a295c50d1e4914a617d8c76849f093c60a45098a123092012c039004a0cfa28fcd570e9a356228ece6f11d239c228dc33d00ce0cfa28cc0050431145e6ca825d1b2514566b28d671aae35646a58b2f1a8512a639b8abc87c70f0457f83ca87131e9c3ca4305868a2b941a042b786b62ad405e82b685e70dec25442e188e2111214cc0c905510a5647288e115a10a0e43e888101ef0e2456240f3956a03dc57280f284c72af4139826c84bf11dc0c4845084bb0b8455d4257957e0ad414f425587c62b12122c18f053d0576069849681f7088428f40d382ba19bc55c409b910e220c10b400b84aa1454122825704ce32cc12e82f304c6002c12f8283052a324c6408c95187e0a6404d8c41187e320c6408c111826034c2f48ab481373064616809b187e320461080fa813730ec6148c39189e318c04d8c7884c7098c62483050202317a179c30502020bcc6318c7b0016325228ac19319b909566788cef0a2a337c12a8ce08a2b099c6578325068e0c660c98cda84cf0c6428a82fb18f6099c1798c648a2b324417d8c7518da323c6418b0b19010bee1338c6118be0a6413ec25b1889099e12d82631895096e17d85150a2e099c13e851304b5145e1278c168a2b1424613451397ca01445f345119b42001c6d1450f9bb600146ee43f99d3e0fe4750446788ce3bdc4f58ef888cf2ae477b84671df1143679184b91e410c067a182431e890bfe7a580091e990bce1318c4f060214241418c2a84c70bfc131824f05e5098e2848c28849f30441318ab5010e304a0c9ccd1032633441278abf0d42334a0c9cab919a6064c561450b9b9a205c6e7426584ca2af2149cd5705263562284cc210126308a283cc8119061924321821c8a0b385c7158e2d1c3a387c7088b391c11140e42488411395140629185fa89ff0874114821889f721a427d44fd8ae61c62241cab507ba120c1c644fb90de087227cc16b01261cd413244f793422dec4d144f5917e2b02279c36f06ca0862278cac514462e1c515426f84de2af2251c4a3158913be55c818f08be06c2276c6c1157113ae0ce86a1157d12e651f84b91589139e315821c89cb07e40fd820e89c728ec4b78a2c89c303241e244dd88a6116c56744d7902a237226acac308be063422344d38c022ad2268c0f301f21eb401d8ab8817307ec038405180a22aea05ac0b50172083a267c4250846083a262cac1118a2dec46344bf91822b02208c8dd0822234a25ec27504d912ee132826b00ae12de13b8218896719143238ad0895f27544e889cf13a6087431f864115a112ae76e89d71dbd125e1238aef0495122e325864d15a112262b785fa890f1b543688ad0890b1eb43ca44838aea2b02240cd0d1a4511ee6ab827b1ab111e646e8b5b11ad11be561841908de10a2239c8c915810e8620683a088db2b0c20c846388e210a222ec8dd16ba236a14fc29f157d112e31686cb0fc511064e28b7f13910eae0a283aa88731a74219c6630cb510be561844516821122215c477157510a62228ac2884f3c2c11a8f0c883729f454c441796520a7a20ac663042d104e1688122882304340db440f957e0b3c1d643c7902a29641e342a78f5a2afc16782a6880b0b6c09143a78f5a0e9a201c94f072d100657b811c87ff289c5bc8a2c87fb390472b43fb9d5608b475643e99e5a0fa21fac74115790ee61dc8f3687d30ee479a43e793a2273c56843e594aa293456843e3894e2c9c24f42a1957e0a84592829c87c32ae4360815f0d7d0f5e4e18b93138d0f5633b8216877b29641de43d38b7a15921e7c66904390f1e1d488d2877b205446943b99e6208f479943b58dfe1bf410b43a991260ea21d9c79716f21e721d8cab50f5a17042fd40ff81fe085a1d7c94b11b50eb655f821105390eae0a186be8753224410b41d783ae2aea1d3cabf0f7e081414f42d790320b5a153cabf0f7e0a9a1d2ca4f14ae2b421d0cac503fa0e820dbc1b704390e8e1508abe86b30d6456043a1896a12921cfc38f05750a7614e8abe8127024c2cd8abc873b2aec0b4847103990e6e55e816104dd0a9e0fb82a68733) (ReplayFast.packedGroup 6 0x1692350c87510e22b4234dcab50c5215cc1c6448388be2ae433689eb13450d6e1ad83db0c52120a34cc0b70176083a34bc7a70ce21e7a34ac9f108911a4e3fe8ac08d2327c423b885a8d1f117c01d833c8d1b09a4589826a83b307641b7468b93e211220e9c1d315a11a2655c851b0c96158a231c18908c51a1e51d8ac5097207f4251427d84fa2db42d146858ca22aea341c18d041d1a0655a841b090a1494151467f859e0aa233ec46d157519c634f869d042d16ce35a86b71339046e08d813f0b65060e0a981830b0119be34e84328cb72ad42ba8629071919664b88973042d195e0cd818915721e9c275830a8cab115c32844e392e2138a272c20f09ca053a242c9d313aa08720eec19b03122ae427584848363098455a40399572077401c81b08ca702ec2f744e38fee138a328c447163e157216ec2cb05ba2b3a327c7c30f460eca326c02f0176061c2bd4421842a084c107441f8842107c107464b83b2077410c464595720af40a981ae8bdf00c40cf857a8bd7175427445e992ee25e410b45e7901e16ba0c0c931158105f60be818113810d2e75d8e97069517867398e848bbf392c73245db9c96397a2e8ce231c7114466fc8e0c8a1f144428745c59aba35ca2dfcd5d1af116862258d468b0734c46a345179a623532193c3271a45064e0c98cfe8a17339467f4349832633e2190cce519f10bc617885ef1cc10bc617885eb1c990bc617885e91c750bc617885e71c490bc617885171c1d0bc628582f106420d246e2450b8a1637ea178c58305e217846c545838a82177c6ba454189fe176c6af44ff889617446a4444b88961714699444b864e16fc6924327863e0c9c687431f83260c7c67d4193860e064c673438983362afc0c481a107122ae2015c221009600aa003c7b9000e112a1b7c36f10da21dc1b284fe8873089c4bc86fd087114ce3eb85328a1b25842c144db94d21a1226cca850ebd11fe542868288cf2a142d04357950a1502192c4db08fd0c7626d831c861b1364186425b84b60c9214bc25b18e20a5c2338c88860f096c183835718e5109e213850c8a27144c28645f5884e17d231ec5130be918ee76d8ee88c733b6477446379db63b9a31aced91dcd18ce7608ece8c5f3b04766462d9d1e0d4a312ce6b1d01188e7368e7e8c4339ac73f461f9c82396230ece431cad186e70c8e2e8c23386c717460b9c3638c2303c32b1c090a6e6bf829a8c07360414d46019aaa35a22ffcd531ad117f66aa8d6a8bf734ac69e400b8016346a1a3c00b1a310c96638830684b70c9412d8c46864b310c62e42ff9e720bfa18ccf391e7d02ce0598d0285df02cc680400b8166002c682426785de33a2059c5fb06320d1c19280b304ce32c22fdc2ef19d917e61778cea85ff3cf417f43b99e5e0ee2286cf1f0a1917d678e850c8a573c6c29545f19e3214aa213cef5084d144e77984268a133bbc28943fb9dda14221a9ce9d06a50d3e74d834e87f33a641fd83f91d490fee1fd8eb08bdf39242f5ce370bd338842f3ce0b0a2f142c6fb432b9b960caa194cdc906510c8e6e383228a1f370c190450b8692145c2878dc10a163742287c50f1bbd145e6f48dea8537364414d43099b1e0c2217ccd8d05f114466c482f0869317841a485111b0e145c6cb45118a2236922f0cd710bbf356c2edcd450ba334bc2e2cd210b7f342c193ccf7063f064c6714307990e0a5a0c9c46703260c9c18f8ca9190a0c1a0c9c19319a9119e637835798863162127cbd7049d0c065ea824e85ff0d5c17f83011e910bfe17f8f5086af0d5c23383011e8d119e17f8f4e884f109c78484671dfd109e2138f128a27144c78384671df9144e2138f108a13142478284671df514262138f0e86a70d4c1fc8ea886a70fec75a434f869e0fe4753434f87f63aca1a5c34b07f23a8a1a5c3fb1d5d0cae195834b0a1637621a5c50f1bcd0cae6f48df286530ca4195850b1bad0cae2878de4865337a46f8432386460ca42858dd48653143c6f143239bd237ba190c3210646142c6e943238a1e3782190cde91bd90a6e14d83210a2e367a190c5111b590c261a983090a2e3672184c5111b550be61a782f90a2e366a17cc5111b510bc61a582f10a2e3662178c5111b4d0bbe177832b016632b419142ef8326336214bc29706520c841848caa852f064c66b424f85f2142412782f1052e0bbc28945278a4e00f455a456b9e0227c478145659d2a0f7474944cd899a135a25dc4bb157902e611280910171053e113819702c6053a271c001106220443f944df844a15ac2b24071844a01e403844bd87b6120a259c225015602440384433844e10ca257c4e31589129655e81610979106e4e789d1096612ba004c0090835122655a85c709110f4e11283d287170e2c5624445888a2b0a159c5e30dca0aca151cab50bfa2d5c1bb4243957e0a7c58e82a283670f64121845b09bd06c655c81b1161a06ca200c4a515890eae1d58ab88243100409043b387662afa054c229015116f62528ac4893f127c56244a7894e2b122ddc73f157916e639d8abc8b6f1cf455e45b58e722af22d9c0070fc516c63638ab88b5f00043f94235846a27f211ec23d14e516b6002882e8b57090c26f45a98bf62ad22d3c5f9156916962fe8ab48b471e6455f459f8f2a2afa2cec2290b75166e4638ac08b33230c56042e98126))) (q (ReplayFast.packedGroup 6 0x297446c4887819e083a43ac4850cd6267a438c6650abd0f4e2b783d2903b15c440e40cb87e60f32062c0cd0af9030606080c5041d02fe05f80cb156915962b2862e805f02b40c3802e86db0da41b68ace90d314745604029925e2b02013c02700520922079cab500fe03ca3efce7707f31f7c74383f88d1b1eb442040538d1a2af2022c04500a6092201ac035008e092242fcab5071a2d4426948598de21bbc10b485582e20872429c021003e006425b871090a3320c64081309093291c2a9484185f62dd42cf436d9c3a0db470f43699c3e0da470e45e19c3a2ce470f434b8bc20d2a417c92f124d20b60978643156918b636f85950d71174e31685d31882040463687b9015e3154183462d956a315c05f8c410c5920ae2e4856d0dbe2072414c35d0d85209e55e8d410a3e20966a58d6090472ad462b862c8def1f7437b475f8ebe2b02388c3710e2112de13a84b690432b1426581fd0801207e444888d042d2076446859509d114566b385151a82352a257ca59095d206e29180fa852f0a5c38a821c8eaf355c3ab8d58903302ac056820e804b146c0128218902739ec7718e8b1daa0d3c403c7dd1d911a963528580900b15d410e48038bca178c10b48018126234a3facabf0bca1fd23ffc94b11a51ff652e8a2e8feb01f403b87f5157d12a63e384a88ff328ec4b787f083631ea42bc85a8810f021c0d847ed9572117c3f647f58f4e19c42cf47f38dce290451747f1933e2d9c4d247ef8de6296c51747ed807606ba3f5c03701e91fa640985ae8fcf28f45174269957a09b457b82688fcb252c26b477192de296451740ff814605fc07f46b19c1238a46fa85108baf175c358476594b61532273c0ef006a03c2096c62909cd01660d780590ac504ae095812d159d1d5655c866d13d61552369c9eb089118b618387648bf308ac10e430195821d542cc4267860233d455d8ab919c207841338cfd1a2115ae2b586d28a2715ac28945658aca18b21a5c7710aca0d2a1fdc56b07f50fe62b283f88a830c042fc450f8e06143a191c7030645093e180824f0a8235e2194c7030651181e381860685df0c0417747e38602099a0c9c24f0602064a059c30101651686180824f0b4113fe180824f09fd0bc6127870306020bc21a4c24f06020d223f0c24f060215046b943278602093c193431f8602093c18f43078602093c18341018602093c080444b8602093c2258d4c8bf7002c2fd463d8ad618f2213c56b084d17d62b585f48a1315ac28446338ee218ca317c7710c5d0d3e2b2834e86a7159474883528fbf1dc475e47dd8ee23afa3edc5c70b96085a0b3c1670b0106560ca8199041d06960b4826c8347068c0d2820e8eb711ec6b247578eb61d5c10e47d9843a121440589c68faf27c4214416588e205940e6473f94761cfa3eac0b1023d13b655c85b116ce13b20e7c1cf163e075a3e9ce1d06de387a3e8cac308ee067c214475f925e1d7a3e7cd57052235623e6cac50de629742a647c58b1e235a121cabf055e090a3dccc830c6232023dbc48512de11023dac13d027613723d8c96f090a268a3d5c21d100a10423d0cabf03360b3c152479d8ff608723cdcab90a461eec2aa476b9dba1dac76f4799957e0b4405785288f2f093c1808cf5064d1e5622f818f0f27111c5a284488f0720cc4a5892684c31ff413084be81eb2ad40788aef01e9093603f827704991dfe220881507ce27bc4e04347817a0abc12141ad8fee2672005c301068e1dfc679877d035a002a3bfc2ef00151df60f08cde8ee33adc4ba8eb8860332940698ca6849f1dc4127852706011dc655c8301007e093a3b7c74b156906b613380b2834f069c0d688da8ed727944f1821c8ecb320c0978c808b6f06b40d388d4835716dc55e404b809600ba0c5c1ab031623723b1ca5d14ce129a017c02f0af51d8656087fd0ebf15e425f475596ae11ca021c02d008615ea3a8c47108a11d3655f819b05430b541504315862a0bd23a5c93915811d0e019857a8e83039406f85a68e7f25bc2a84701957e0b3c380410d91a61bec46e810d04391cf62cb88d283df341c0f78d08852f355c3a78d5884b733d4190410184b6040414b473b9bfa3842367cd070d9e3422163c7bb058d1ce676e89e51dbd078668381e11a111cde1bc8479072e20342c6821c8ccf2ae433386cf0aad1cbe473858d11b11cb67628ed28e470c6417f47179a5a34d238acd570ea23562088c13f0222162a389c141043104562398115097d080e18b88d284030804101820e8e23023c054470f91ba0434469465d8cba157a386c66d15711c2e2af82168e1313ac55c470785aa0462382ce671cf51c0e6de86931b7d1c060cd829c8c9b01343264317862e0bd237dc80911ba06b443246f98df20de446c43ad85a20eb237ccb5d0b1e1af206ec55501ba155a37bcec90dd33b5477146d987e60f8a369c63d0a120ee42f8831907d20bfa364c66d0ab11b1e3a4821c8d8b34d46a546518ca22b0a361c57109d11b0656184710d591afe086858f099a2af22dbc7490b1e16da35ec379043a202446e46b98ada13a20b6c99d02da269235acabf053a2c6429446b388b2097a355c6ab15851ac62c984e88d5f2ad42bc87bb0b511ab6561819b08511aae0cd847708511aa6560821d06f215dc2cd46a781920b5408f46a582d62702351c0e501be) (q (ReplayFast.packedGroup 6 0x1d6c4b088ed05e10d264b083488fc325843ad87e0864f25843ad8326863f258418f410192c20402240c75b0901112e3ad8961089517ee3ad85fa80171d6c0058d2b1a7d0ee64d383b887d3269c1f449fd933238f24fdc75b1a5127e63ad8d2693ef266471f497f92fe0d124fac5790f52276c06d85a893b71ea429e89db05451d063a0885c93e7255c4f2c53b10b5166e113837a83531d041bc821d0352166a4f1c81513950106020857a894f2b142538b2b0941278653180a893bf0fcc1e049dd87862c141e5497f8e9625fa3a3c3f301920f02363c7470d8d276e01f89d98e960cf24e8c0331231273629f83c082e705340b989c693930f6c34749bf88f635024d7cd631a5a160a4d6ca3b15810a261448ace8b7f16fc17c49ab8bc238224d3cf2914c63caa4cccac11c66220471a42919aa21452146c291051a08622c5cac110f224bc2c5475b9a3a07fc68f46f59586117c3284207957a350c6a7875a83ff081c55f86f503fe2af24cac0bd07b60f0a4aecac107c60f2c55a83dd12b9264e4038ed4931f20c44198216870b0e14239498d93a62692341c1910d0526262e2850e807f149c01f8ab88d6b2afc16880c10d6925fe01f85a892fb274c3f8427f9aae09fc6ac49799a5a11ec69a882492db056c15e824c92d7055c0dc4969835e034c4cf496787e602c41e2496588c211224b1cac3081a195240fc217103e16ba411c38107810c1e4b083071045258661f8c41017d215669b8d4b10a9257e3df8e1492bb15e427a4953825604823dcc6e30dca085a183c30702021ee46364951831e253622f8448929300cc55c852709d925164e38b811391250e069815b133925060cb819f06f524fe0c8818d06f524f6242866909ed091655f82ad157e0814122413382660d9c20347dd87a21f7249dce1d09e6387a49cc2f91ac235da499ce1d0b0e387a495c033041d105e1a6834086132b042bc892a85f323b417c429b91da17f46a8829b1aca181c6bd861b06120ff43df86211c2a159471586351c7e105c2b5450f91da143a498c8ed0611180e4768602925b23b414d492b9582290425f492988ae2b0a48cc0c7009215ea3fec88b0ff919fe156867e8def2b14520887d0aa110be23b842e8c3b37f470b85050c1638fc30e8e530c42399c2b28e7b0c6a228c37b856a92272b14540888b0a991c5e6b285150a3e1c5a488c3870996270a484ca610b2a02a2483c46108ae13da482cac308be063c2234903957e1e8457e87008daf341c36b8d089203387443b8e1e90ab11ec6b0472388c2115c4cd463b81ba21542ab45db91ce041446d45ab896216aa213c9c1171e270a1fcc01700220dea1a5c8ed1da2145c6b08d7705f237f47088e271c7a393c7318e7707f20cac76a863b0b06171428785110ba2176c1a58ec71da63b94284842707721c8c1f4852b07f612ac77048ff94761dc23d1c7a30f5e2b420aec8f302b920164028ac091fb001410e48fb80fe03e202bcabd05a209ac02b8264872b024c1ca48f986f2230c2c7839691ef15e42d348c595020ed43b8435995820d642ba88c2900b20141ac485380fe214a209cac111c62312023cabd011e0b44209804704d523d654087ee91e709e41398ace91e305ac13644df8b12137a477c6eb0dda085a079cab5024e03ca32dc2d10d69134e55a84d316a2196a476cd850582360a059c0b319ea33f2385c5e90e1523ae4cd85d9971e267220ec9d5158212142ba835882cf07e420e816686270c4c17a42fd88ae0bf419e404b8322012a1d0c3a1158917562ea85d9042d23362b784e88153234c5c288d4808b25644a583ca806b25641e080c8804f00d40228027015123260cd82a8882f394c7718e671daa39ec451880687472afc05e82b5157e105c1d148c787ba162a1d6c3ad157d19fe0fb867e873322441cc48c19572149446048c58ff60c02461c379043a203446e48c181ae13b245fc67913891f761ec8ace8f3b2afc15780bd053d134e55a85750c52134a381ca3b090a1ec43fc86690f3918ce55f80c90e99180655f829f16060a922fec6010bfa355c6ac8d4f1a862cbc6a0462f899e127a2d2ca3d1339043e2d2810f0b51158615781df840a0aa20e9c1df03a507663368ab901a619ac0ec856086a70d4c319432386a618ba17cc2f906450bbe1778d14816702cc68b46338fba18ca195c7dd1d950ca619487030656381a443c3291c051efe1948e00869f3a341a742c5819a221a160c2c115720b143df8ab490eb022443a441f802a107a414c08110511c4601087108ecb2b141038764917b0abc05e819b0cfd175e43c85710bad1d5622f8754809702b402547958f2a2b0a0b2c19702c922ee22b8ac28cfb13ac33e446388c62b0a241c45709051a163428ac28bd71b942b885ea8c9f193c55f46558caa2b0a227c9f1089d00be024802e8bf322342eb458790da13cc43b85f8839f073c55d45698dbe15a42c384e884fb09f455f46618dc6198434e855e89c7220c271419d840e06743c2829c85cf021c17342d38d260b4a285c5410a15047e047811e903b1b7c40e48b985a22af245bca590a9122ce5208546916329742a344d784d6298c26b48af958a133c25048ad899e0bd239fcac510fa296439f439194b20e42453c457088d228e745834e913f21fc2c98396912f0ac41558ace883f107c18a489390fa) (ReplayFast.packedGroup 6 0x30610282ad01822a7a2a2cabd08f633843f180b31a5a34e46a18d4f1aca33f455c8a99126235b44bc82ad13f20c842e9854495fb2a04419883115992bee55c86f515752be64fd87d31c552bde561847115752bd64c78293118d1ff65408a3b0ff92bce5618ab9157e09144828423084a0b12578c32109022152577cb7d0f8916762bb858f0b390ad615a8185153d2bb6080832095d716343134ae99c2a2b9e71589fa81ef0dec07b4aa394962852538c0b114e20f0a1b3c4ad02550d1613c83670689161627d8584946706145194a9b94ca399a549c96f11e92a2e5308815084d29b66968d350a2e2a6a410ce691cf508de55e84cb03fa208411b826893ef34b427f8989137e1f82323c21513ed1616323858491b7239c46d436791e60d9c54949f7957a0b6c1ba46f1811a021440242938b8e1bc2144cd571ab20a4c14449d79dba275c76f460386f60f0218ac37d06290ca63018328925b24b419446078c06181a1dcc92d0c0d0c661dc83188c3f27dc30f4a6593ee39524fdc9f71ca50bbe17789fa816702cc4fd49319afa24c24fccd1313f1215642a8abc835306a456049d993b22ad2462c88b1189277e05f89de8c5f18bc56244d1858213424a8ca6515691b8637386e08b5f25c42d745e790f6179a45eca6d158921d64a88ac2885f10bc5614829811a21d2409c0771051107e008841e8e23007c38846dd83ee22f2232c9730db90afe23282be82cb059455d46ef8dde25cc33d866e85db034c17645c59546204a287c5c50a1d1f5609587d490ab350c10388551af635dc4988a8a95cb01e425944a9957a165c2544ae393aa19dc4a24ae1896a128256fc09102311b0e2ca86c291db20544764849926e212256ec9451396298c27c467f830a19fa4cbca4b156a1ea42bc83dd0362131425f89f506f2265c4c3817313961c6446787b90132216a56dc2db09f11f863f0850e93a30f6c4b34187830e27421a0c34115692b663d987a507cd2b5e0a1866b0b21269e30687cb0c120a541cb497f91e6091a20bc9a715490d064bf8340869b2ad41a6897f082d2b566b085be95472a8c42a4ad387ba0cf4019837b147d232e1bc84850aea232a549ca93096d2a961bc8485154a0872566c3b511fd2b2e26686869593001425b42f99496104a127c24f05f12b1e10882d1053106c60d88ab4956f12144e54ab38cf20de2558c0a1042d2abe2c788de854b2afc156820505490f4e2c983d2955b05c44e146e99da23b0c25586e895570c5c0544aa98902145a534c08d14d117162d0847b0b892a9e4ac83c0954b20343fd85ac84cf099c4fc49fd9c5227f2551ca751ac10d861b08218954331b40804135990604d46404a9f85aa0aa209ccc81026f04dc09c48cd919a085a53ac51f1a85274e53a850e9017274c40589ca8fb3025c04580950fb12a461958ed485cb01441724a758a56171236ec6dd14e91ac670e8e1f1202269a06dc0db0b51095e6708ab9157633d40f08a90816b2afc05a82568bc327f42f086b0953b08041544a9b902611ec6b0440189721002546c4811519098e55e82cb04c5231e4638ab4953335ec49842bf87b20afa463c03b118d2a5e68889f8952b389c4fe4a9386c223ca548c32109012a3e104820b041d2a3669b829a95171efc17c861c8ad738ac31089f70aca394c31a8e670ad5091e1238b0d04912a262408d36868b1f741a2452b8902160a1f4c52b07d12a1e71389fd1c9d2a1624289c6904f0a340028296902734dc413456b902615aa4d7c0050a0d209e6a088271a9626ba541cd7705f129ee2408d371a9504e609c8ace8b5712b425142bf857e16aa1a2c34515d20d0a374c635100e1ba42b54a33855a081451942a1957e03241504a758cf621c2056c049015a17ba539c5d5042e14ec07d471385d604ec3894a71805e0dea1abc3570a5d0fae2c6839685870b0c1f585aa94df085c2f5c5930bd529b626184ad0b7929ae28885d094d302141bc858d0805231e1ed833c91730f1446346e1957e07fc37088b905391d9610281f70eca2af2533ce1d0d42387a532c5250c560a8a351c5390d46217252bc959145521b6405886d10b911e6406847885930b2415582a4946b04b415147c591ce1f12378c6f11469295655c89d50cd225140a58280875b03241d64a2396d6288a06dc0db0719294e1f783d10789293e4798268949b172c3ed835d0bcd28fe3a5892f078528e649785a8946b16544664a3385aa0a62518c3790aea13124efc5cf13bd28b643c86f894571d2c49783c48bcf1fdc2f34a298aca18d2513cabf03ee1e82512c209141523fe43e88fe92b7256c2a74a23811602545084a2184e609ba50fc089011a28424c6c7fb131916be3fb88110b5d2856209880494271fdc25f416782a6059a146cd57051a3562508c4851396110440586790439282e0a98580940f1fdc3dc4a058cf21102501c22904392766151803f13b20e32500c2c10545010601680408b4f03542d34035929600d24ffc7f70ebd269e436821c80d71f74567834500d60f324ccc3ef0799258640a88ed92ae1e5e2cb8a61015117c62f883e88c3b26644d3861c8697269c4cc834a853726644d3829a8eb71d6c4b087968ad7269c2b545d193321742127c9610eb6093a30fc9990c3d0ff64cc83fc832725840c945a192c21d6c2d044ff92c21d6c27f42f19332)))) (q (q (ReplayFast.packedGroup 6 0xd5c17244d9811219ac13844b392b202a2245caa7015111fe545867b06b9110e242899e8403080446444179c56187a1fac9890a3e27da0cec0c905aa06721d1cb650a950e7e1ed89dc852f0a5c001828c86cf23645be88d6869f02b41c141b5957206d40c1434d9e2e129c25a86e8827304e464143458b7e29d412743418d06111a0dfce77069d06d60a981bf03690ad605782b4858b2afc162840e863302c406542ff957e063c1d142f9910e3852178c1fd084a133c1bd8ae4842b085425942a589620d9a139cb5d07e9098e29f80ca84af28ec54942459906122c6404167831a059a0d4cabf031e091458182a4813b2b0c55c89c9013903ae10a838a818317942f188030cb202d63fb87e8813b02d404e8ac3157203ac060826312ea108c5a28425081a2aec12b88150b5e2ad43d485791496117c4f881870a7e0be41bd8ad307860f0437889590d22219406c81a9083a19ac57184f70fb6265a138c6db0d8e1c62131cab90dea2aea12bc4771575030667087e3016634b469c80eb15720afc5618c55060e142c55a80b5013a3bac6fa89f104c625d42118b45084a103422185e701822aec12b81e108d611d41a58a9704e635b469a8a6d1aa214544988a830f7e33843f180b3001634b469c85fd1572108c212834b1ada0ee40fe84ab0a3a39142068ec31da225d4741818705b6396c267861d01223c5c24982bb02d609c2060cec31d0627c455c8abd1a821f645458293157619ec33c821708ee11ac23a82211c1228cc1bd8d6d01823c5c2e9426395721bd455d41d98cbe157a075cab5016a02745618ab908be27c42e7892f01d625d45a2840d0886098c2bc87a9036227d41a0803f067a0d342d78ab50b9e24bc0d8803f1496252c40a899710ca2aec20e81d909ed098e0758ac3013a2ad405a85cf125e10944a5892715022d1440a851d19c21f8c059800b1a5a34e42fe8443081a108c4ba8c55060e142c7758df513e22ae472d82631c12216c43280d905e22af46a1847b1a9e35943038abb19ea095c0f0834b0a8a160c54b8d6d0f7e26244bc8a831c2a14446fe860b0a0a384430f89fd0c42299457f8e4484e709cc1a242f194c2287c47c426388ee2aea075cab90dea2aea066c4b91476128205acab915862afc12280cd019e133c482409d95862ae422f89f104c60bc42118b45084a03ac24d8493093202d44e48ab505fe02743d486e70af2292c2e585c70ba20e7c332816b0cf60c6204ec09d0e96277204ecab513ea02721b7ca5913c50c661b5826885ff2afc1628244816b03ac13180b50dce2a0447f40b585e203ac24d8ac3168a110c212842304c602d455c417786320bfa05ac0b5156a27c44638abd0d6903ae5618ab901d6272462a830704c623b455a8f1705e210347618b45084a108c4ba845f13e22aec12b817715a614fa0bbcdf519c21f8c059800b18aa0c1c2858ab903c22a5c69d85fd1a6e354428a86070a3a12ac7688eeb06de2ad42bc8a4b14c22a2c3ec8a1f0cf6061c402837b02ed0dbe55e8e831cb6391442a834b1ad9027655a8579149606c401f809d05b214cc41b84bf0fee20d20bbc5d113e903ae5618ab901d6272455a40eb91da2b0c1788b45088625d41318a4b1572117c4f885790f52173c497817700761a3c18280eb0ebe1fb402c87f701a60dbc23b8aba86df20cc5c187b90e3204441b74177925e23b42e7826315860bc45a289751572117c4f889db036227d401f809d05b214bc23f84d902ee098c5618ab908be24bc2e789f50f5215e41788b4512ea292c4f886db0fb215a20bbc8310f7224bc3d4857914962054465894513962b5c528836b0e32053408b81770eb90dbe40a8173082e0dbc42e80d5014e1812465ca4b13aa12144658991022e13f22b4c6c70e3219ac332821d0ad2263a3ecca230fb123b656182f1157210942118abf058a0912463c82b1516202e33d898e8ba302fc3ed8a3f14250bc655c86f51575098e5618eeb157227c45798af715f625d42118425081a110c7618a9b0936124c24c8abb08ee11ac23a85d105762bf40b582bf04c61cd429f82f10a69098e131834504d1174651d8ab908be37d455e8d4114b623d450f880b1392231c62a80c086970b1433f42f192b20f02060cce10fc602cc0058d2d1a7217f46a78ab903c20c1c2858a970e2e181c69a8507057e3a0c52d8e090a3a20544768c6d19ea095c06089dd14da35b472d87c507a23914498824f0fc21ac414487bf1bfa144430d85d105e2141470889fd07fa39442ef8e7913f618847348e7d069e15941a54a9b95862bec206842508462bdc67087e30166002c6968d390bfa3bac55c8df50a3a2a6c55e8d4308f6353c6b28607153e382457a8d6d15321efc70a860b1576078467a8cfd152e25e45418dfd0a0a384430f89c918aa0c1c12b8583131214444fe8a650c46391457fcf171d86393c7348e7b06461ba41a78e771cb6398a57acab915760b1433f4a9f958611dc55d4a9b95ee3c5c5618afb08861034212842312ea2bcc7758ab908be37d44f88a611516287c33d8abb08ee38240608d6d0ba62bd474145d399c21f8c0598d2d1a7233d467e8ab91576078454b8d351aa2145454c87bf001617f43038e150c16298440a851d1d86396c3e289610d6231b471581010c3e095c3108a6d0aca2a0c3748dfd1146384473d8a951535) (q (ReplayFast.packedGroup 6 0x1d2c23b875d03aa05041f983c1017e1b6455a89dd0e9611dc3ae82dd0d660fb455a87ad133a1bbc530835d0a46043c1f084850a062a921f6cabd094e10b42ae42dd81d61b6455a89dd0e960fcc1e080bf02820b7455a87ad0972229425385a9157a148c377835c85bb12ac76880c91ada1eb462a84770eba147472d8f1718da04042a080b300163a0c761898d04b214942918df5079e0d7412f808d097a045c3778cdf1c8a141c6ac8d4304b61d6c2ff8d3b07723bac42a41d5862a0fb44b18ab50f5a11dc3ae805b14c20fc45308ab50f5a075406688d9151e1f240008317065a27344e285230e520b742d443f188521d240c48317133a1f141e743ed957a129c25c84130de228541e786b3085a113c52a43d38f5a29844e687c50a460f84552884511f10e6e42580fa86a311842ae4315956a11dc4ce818908510b7645a88d684b32ad408783cf04be26720a0c3f30782030c02d83150e9103ae0758a091436283c50c8b7914fa29dc23b8141156a1eb42e083d312a20d44206849904b20b744f38b670da61a041cd899f033613ac3fb85d90c9e269c1518523042e19dc3854351828203ac5048a1b141e286423b855d085211844a0865504b32ad43d685c112a20b741e7414184b2108c21286990281096602d8477085225041f1825906a20bd212cc4770852065c34c814081d703ac4ba840d04b22ad43d685c112a2109423b83f1070225041bd86d307da0a8c293891887e303ac21284230d1d0fb631483cf16f6255c18d43b1890a0f3c27b86870cd20e1c1cd43118622198c55a87ad0b8225442b484f7113a134c242439b86f211e410e4311956a1eb42e0895106ba148c1518629090a0c443f888a111360ec2188c8a5113a0ec212cc0eb084a108c34c81418ba20e0a075c9630282096423b8eeb0d5610a46b6894108ee1ff4761825f19be1f8c059800b18aa0c1c12d8d3b0bfa2ad43d685c112a2147472d875d1e2e3a0c02d825511da0e1c25c84131c8a09442918df507720b7410e876b0d9e197c33487f70aae33d40a5832109020c440758ed1139a2152188cabd10b212a216ec35b0e5e25641e54251956a17043d683e104a105060a0837d06fe1d220ddc16b1289050602d8255070e0f6c1e180b707c60fc41f682c30ba211dc2ae84290e92114c0cb82f50622278c0498597157a07f445e88f309ba0b74137839b057206ec17581410f6a0862075c41f01d60a2a12cc2590702016c23b88f5096a2ad425384a107c62af410589590ec6165c05483170e910f3e24289a3131a0f3a12cc87f0a3a396c23b87fd1d860e0412c85410166002c3ae8f171d06095412f8cdf04b634ec2fe8961157a350c10384a7099612e47688e45095627f41c08961157a129c2588255099207f445e838700b611dc1ed85d107c60f0c1f680b70aba10a43a4845309ba065c17a88f305ba0ae44f1831101261c4c16549fd956a1eb42e0899d0ad2196477586ab0aba148c6b68755153225e41948a83110e37d430e49f58f36085a2b4c98d0ad219a44ea89a28ad32ad42e08251043a148c269835d113615a2389c39b03761c4a4f1c3e307062564555869884b30c1c36c8c5484a32ad43d68a34804f12dc01382188497094412c824a91632b1437988b093b7066c228405b93b6016c25741e783ce08624edc05b158a2de439f437385b60dca459c25d059e176240ec6cf0dae230a165c2cb1441177656286e7116512be562887d095d154e53b8a370aa517663d685c10765174e2ec87228747066c1d1865688df1a641ed83cc86631b9c47f432f92b20e5a18ec2db073908f62f1881c82e303742ab88c302e205bc3668295047a2b4216bc5dd0db61f1c32b428f86ba29ba145c19f0ba5018e0b581cc80bb0a3c145821880b7016c2068477166a157202dc05b00ba11dc02783f300c60b4c187831d06fe250416b805b128211ba16bc2d706aa0cc41978919099e1142284c25b09a31df454b430d9dd61422081c10309a1073e0f381ce80bf1bbc10b405b80b6017c2128419009e11dc18649cd8dde0a4c10b499d8a4a0a8c07184ec865b1a0420d857510bd0c361f9826300c60cb4169830d06a916e61ed826280b7013c23b83f3085215740cb832f066e0d5402d82628b6b16d42dc8b751579266e26184dc932f082c038494d898e130426e48f5896a10342e087ad11db129c2508abd0f8e23623b0ca4b0ec11fa60cf819706f50c6e18d837904420e5c44f858d090a2a9427b8663042e20fc3f4431b8cd227544d0430d85ae0c3418d48d991b213ac21448d983fe0814185402780fe009a463ceeb085218740c488c71505151602f84250a89232e2c988d2918f25e466f825a915706244a6483791560de4334899a834b2af426581a4906b1e9c3dc859e904b2094541425f88be097a161c45b0585096e285825b13f115a6331899c80cf02bc2b4406380c6019c1aa47fd93d6157213ac6f30bd21ff20acc27502b1197633b865c8ebf02b4107475d89d610a23a4c4770fa2174c21446b5833e065c107853f15bd1a3e1f989cc8cbf023404b86690c76266a2e9c197041d05660ac84968ba30134329456983360b542b041e9881a15720f1c2eb03c607a410c45458d320e0a299ca4b0cca21c42bc87a902d60dac136452f9ac224c228ac74909f914464e58b6b138d14163df8ae886af) (ReplayFast.packedGroup 6 0x2b0a240c3c1017d11e655c8ab50076139c3444455860e150467e8a971a6e112c2e2824e87e32b1425a840b0941052604489d502921eda1f5cac3031211ac22a844887bf11ac22441498292267a1a2c4ff06890f4e6a187e0870f255c2c688de86a32464107431b8b1213a2188c3df0edd07be56080710afa2ad4043892f0989079e6838d09157607bc0f3426b957a07f4249826a85f71bcc2a64283958a2964489425983fe090a12bc81513c107de55f82af03ee1e62127c3070a8233f454b8321090229b469684ff049e26fc2df404d83361122015c04d005612ba0eec74b13b900ae4b1802a839f055424b41a783fa2af20b0c5cf03b9018e12e8062828f05840e7412581ba0f3a015c02b009a12ba090c7fb12f90466442825681db0ff431040c7957a07f4029405b8de623fa027c9e9109100ae2548abd07e22ad43d6847708f2016c02782db018e25d4211842504b20fcc29f86b5023228ac09086d30126024418a84cf0056149c151810f0c9208745528845034d031e1f88ab5095220542558479157a07f46a1851d1cb6315418387ad1d86013423b875d0ffa097c4ce8125028e25c44b783ed0fa21114356837b03ba35b40668255018e0e1c2918df50cb220d4076825107a5051e1f88ab5009a1eb472d84a9157a350c23c84770eba049412f899d0ffa07f418a83ed0fa20dec06683cf06a2051c4ee4259870221e43474251929602a20a3c74b1429049655a84770ffa212425581fd0a3a31541838ec3070221e4141887d10fe03344ee82550e960fcc1c38823019235b42cf81250cb2148c3578df507a5049655a874b04be267423b87fd079e096425e85230c8218fc1ae81470efd016e1f88ab508f212a455e81fd0f5a013402d847712a2255c092897508461094128846113d2279c3698b67033613ac3f482fb04ba1f0c3e58295062221e43474311934e13341cb82a313b21a1c049858d09f21adc2f98413083a014c269821c84a30c4418d412587e2255c55a87ad08f22544026847704be04943fe875d156a1eb412886ad05f5049609288e707d5134e13d857e88f311dc05f85cf13be0fcc4a0837f078a10a4267802b067611221d8c56f10bd04961f88ab509522af40fe87ad00b611dc3ae87fd04be11e438183ed0fa20dec0668255018e0e1c29181250cb10c6e18a8379157a0e5c2c6821d07621fec18d837a88f30c541bc8737072e0e1c52c858d08f1094655a87ad07020c445c2887d10fe2e3c32c82550a460e1c15182510c1218343fd880d0b6e16b2254c3f1156a013426984a9125e21e44a58783124e20c44e644a988ee13dc211842507e61a3c29f894106f60f14254802a89ef134c026847709ee2dd40ee842889ef11dc3ae84d30f5a013435582fa89a711dc05f85cf13be0fcc4a0837f078a10a4267802b09530cec22444798b7a12e41e7444f887a3b4213ccabd03fa130c13c826a885b273c3d143ed8026005c1f6431987b60dec18c42df85be042a1f8c3db0ba20fc4212837b0631107e52f895a87e311dc1ed842912820c621f6c4250e910f4e23d8d2d0a8202cc69c8d4f1aca2a643df85fb0bfa0ee47418f170716391476888c687371a641e143558d9e1b5c10e435191ce2ad449788790aea217c083894b072d0cb62ed88e709890c5e3d3866d0aad0c5633489d509ed0b765308379155e2a92131c93d1549080e2bb871883ab15dc13841418f820a5205ac97101690496112859304061d22063c3e10aaa0de44c18300809b01345628b790e7d013623b80c714f229fc5b28921121a24740a08975081a10940928941077e0dec3698221009a15ec05a85270ba22ad43d6832d0912105427b412582821064212842312ea031c48e890d122a24845b28a7f14f211dc0928141084a108c2dc4125956a1eb419688ab04c61b4c1458ab50f5a0cb405a804f07e614fc40a81d5156a1e5c55e82db012202e40928087062d07560ea82dd14c222fa131c40d12ea13dc3348477081a22ac212842312ea02d41318ab50f5a2544269896107622af2131c04f07e614fc131881505ba2af416d86b502321124048833b06290c5e318885e862b00ac26742dd956a1eb41498a6101d619c44ce88c28283031c5408a7914fe2d9448a890d123a11dc1a882dd0eba2ad43d6842903120c5418b8941032e1f442ae804f07e6098c1998355102e2a3c0a084a0862f11dc3ae842903122ad43d6894100b6000418b83d3157a129c0a0c4b904aa0e1c209880511ba1bc40a042dd88ee10a44a083db0631075655e82db0d6905c65478ae08283238433485570d9605c2063c0c70282108c21284990d1d05060638a091436286453e8a7707e611dc3ae855d0852250436c89dd07822ad405f87ad0e962ad418a832d120e19a450a40c787e611dc0638423084a14fc34783c512820dec48c833b0891031e063837d06fe1d22075ca610f89031e23b835101d631b408083f31d061b644ee83c1017e030c0648d6d02823b4440a80c71dd615742148749031200040ea84770852062455a87ad0e960d443ae887f0cb20c54291810f07c22a9441f839a83ab1504059800b19be096c69d85fd156a1eb43a5847706a21d7428e8e5b1e2e12ac18a83d3157a081c2538a99097210b47228329142a3b0c3678df519ea2bc2063c1410db22ad43d683f30782031c06180bf13ba))) (q (ReplayFast.packedGroup 6 0x2ad449785c90761170e080830718da170c62b47e793e21c22141c96f0505060623983dd03011f8651c8ab48fa320544f7885c835b25c40d643ad875a2afa3e6c94b101e234a3decd4f1ac91ed609a882689e71b5c27947b1925e18162bc86048f3b2b0c23b86b28f3325d44f88437139510ee4ba816b087627123cbc4850a211dc618d821c8497282c0a9824a8edf0364432476b929e18a23b2c973129620543b18659131e27ca3b1c88d119503de07b8ac48307058c0c141d98cee076202fc29300bd1d7656286fd05051d464d28b69134116fe2d0847b0b7d16b62d688708e97214436789af03cd17e62b685f88e93229c5614287902a297c4f789ca850b01dc03d898f1296216a0afc15f02de1c6202ec05d050e017414281ea850f07ac14382188e13197c384842882c3066c0b08abe8e7b19b4389473792de07f455f81ff0505158e5b68558838702b462a405990b6070c4314025957200cc02c80250ac50c7655d819f00920c722b3c56715711cbe547842304a91c1e0c887428df71a4c4e446098ca21bd44f5812483d32b0c22b81e88ba727ac2e9459d8d8e0de42ce821c8bef2b145318a610b7a084455e45698b1e239c46f454994c220544e14521958a132456282110b7913ce3678a0303cd0d1e1028346885f085c407881e86bf2b0c2128650867b202405442b786f2202443c852684bf0ab454e41eb88d611d4567418b884a0dea0c0c5990602021c07741518a4214dc07d40cb8056097c55c404d94b2234a014c88b12961cbc4198029124e2a0455f8abb01920132014c90d00510136540874d158500a639788330e0e2b0c0c0815113e22aec014804d019621d422b846101f62ae42908549158100a60a88abb13e220cc383807b00ee060403e8abf03d600a429d8a730df62b0455e803f10662b0c27982290d662ae42908703090a118419e87f8805305440f58abf157627c439788330e0e2b0c0c0802900a203ec01f86fb157a15a455a80b101ea049c2798ac0805305440f5888b157627c4561894b056e14dc014846108be062a15bc88b1296205439788330e0e2b0c3048abd05b6296455f818101f615a455a80b10246049c2798ac083d722ec014415182a207ac29b894b1586222c014845708c2117c0c5cab9031628ec56041eb9576054455f872f10661c1c5618181102a252c42d81eb08be2ae40158ac082a32aec419870715861cbc0c088151296066c06580fb10b6219c0f5803f06be10bc230845f06862ae4419872f00ee25bc0a8819b15750546445807d0d261d9415b8ab50a4603ec55d86710541032e40a894b14b2222c028853b02a217dc06480ca8e0f2b0c3838abf1296205405088330e6e21d43488aba8e6f2ae455d869f0c651c1e4198ac30d3e2ae422f8abb0312028440a894b0d22112237dcabf02322b022b4c5230d662ae2279c81512961a4401f88ff095e07fc38586b310c62ae406f854908c21ff419f82db0926129427945499476252c445818a8053222c1108ac31576182455e8a5912de15a42a4865105e22ad4014456994762b020c5c96f0ad2062a304cabf02322b020f5c85b10ce03ec1af81ea82a3252c4b788331116014429b8abb03360b542b4815108ae118422f8ab90e062b020a8ca590d2a182437d836f0576054410e4609957611c43a8843b039917de06483bb0e0e024c46942b78f3a0abc34f80fb0a4217dc15b8087135a1b2c304472f95862aec2f280bf0e991c562c788e714ba21f457788928e272ae4338855483bf0ab40ef43a194c629841d08abc889b2b0c238841908991c2e56186b30de300ac55c46d3928211b219ec6930679016655c803300b11b2e5608085011a0de443e85988d8711ec38a8abc827f04fc242429f85821ea414f42ef85de341c05987e319c2337c5908d0885b300fc16c42e3956a00f417145338dc614ca1c2c385158104960928ab8869b0d345624201817a08021a2c345049d1ade4ce8ab888ab22a441b4237846e2b12060c87901810c9e193845486a30a2c1a8417182e22b1235ac7491585136604b84d88b8b1eb42e243c992960f2218ec31d157501360268ac287db0fb456142cb85962af20a3c14715751ace4558ac28d5b21fc36145bb812a1bc223ec9f108f90ffe1ff8ac484e72af413985ba8d57210455f46898f7a013a0fdc1fb15c90a4e43f82928bd721fc2f5401d803a00640f346458046007c0f345678076191218dc5670635197e561842916361572327c1ff09722834250464192de22da31fcab50f5a036a318c28b08d90bee17d8ac483171ec42428a590cd21fc40c5821c8c53298439e460d9486291c5684609879e2b022f9ca5911b9176e49486508bb32afc33888348a530b043d685288b8b0b045134145828a2ac21e4c95901620f222dcc189157107ae01f833e83b7076c0f5828084030abc10045b794c2163c05445ad82d607322d2cac51502222c4588b910f99167e3738a3d0aa1164e264899a8b132b0c0cb8425088915fe5618457081a19422bdc8ad041d15a64a58a59102a222c387431385822b644b442f79586118422340f185ee0c4a01bcab5006e04a4078452792961172091c8010245142637387e68a0713e44e044f7925e0982274c66d0b49139e51e888b0ee10e1614a838489a7150455d8cf519fa1422254cd35040e354438b449788ea) (q (ReplayFast.packedGroup 6 0x16c3c0878b11fe2b0202dc81500b62ad42e78a59017e2b0c560887d0286028c074849b093228ec2408a3f12b22aec3598187013a05b426740e982862b0c0748aba82db098420f40a3828605b40518ac1102a016c55a85cf14b2126c24c84930dde120455e843912b22aec56d80a882db2b0c0748aba8287028c1138ac300b62ad45b08ab9028612641fc837f087205b455d803f06a1050e02d8ab50b8e172c1c780a30dfa2ae432e8ac1010621f440a85cf16c2296424089590be61c3c461852515722b342768a7714fa1b4436a829481472b0443e8143102a016c55a85c70b960e3c5b085cf14b202fc10b80010fee28ec18088e711c2239417482ed00b62ad42e585c7042e2b0c22f83ab09320dfc05143ab9586016c55a85c70b962b0443e821708be28ec3fb85cf14b202fc2408a3f097e021c1d5849b0416028a1d5c95908be205420f80a3099e061c55d42ed95721fe424288c10a4a2aec27680e705da2b0c24c849d06fe1b4c4a08651024618244e0885d01a605ac4ac8581078a0cec1a842ed890228fc4ac87d1090e27a42a942e992c62aea173c46107c105b656183ab0d1a2aea0acc0a70b4d050e02d8ab513be12641fc837f0d6a2aea086c1fd02b1016e561805b08ae2b0c02d840d0ca22aea060c3db0789028e0008683088d027e2b1810c80b72b0c02d8a81013e089c06080a308c2194455d40a38d1e2b0c02d8a81013e089c05f8ac1018225bc3c58a1d03b2286c3b6881514b20f6c1c183c5078600444ac81230be62aec1bc86f50da6028c06e41058ca60e0a074c45f0ca1028e0a18426813f205452c805b14360b9c46980e90e1e0414540876d0f1628244b78ac30d1e02fc56083db07861b241fc8123013e1fdc0b689a50f56028c06f8abb01ce1bd427640a38146217435a8aba8147035c05384ed0dea2aea04fc2170146027c41b885a85cf016c54080bf12b20f6c1e241059586118402d8a81020a2b0c55d8425032e0bda082c0c10ca22aea060c4230932172202dcac3020a118402d849b0d09016e56088ff0dfa03043c0876700b62af452c810515861a3c05f82e71586118402d8abd108a2aea173c3f5157104164b7881515861a3c52c80bf158221f43f9805b11fe28ec55e81ff0dfe1bf43b38781131a03041fa8ab9057a17844a1816d11d60bb4339867508ce1434082808505ce2ae400086830fd90b9e2ea87db05d20b9c29a86fb12b20f741e2410590fa08741bc86cb020a235a1faca3b10fa25bc40a83db0d920f141e18959092a0fe4054870f02462aec1fa80d30c110fd655d828b0da6139422284270ca6072c27c41238fae0a2c55d40c195fa030208ec11d12b2048a1e9c3f507a51b2624c83c28d1f1a3c009800d017e0e0a347cac110fa296405f861101260dfc4cb451990a204d428c8506839b01240e6410b88ea042a346c4610ca11a1e26a8ab88c3b21c433289b11345185e08484848bc31a4c4e445dd958611c4359403d807a00ec2aa41ad949606b22cfc597129e234a2a5c54b16ca0c2a057cabf015e1d322b1c76f10b512ee0f08aba88b3178454a444d817e173c14e443f9312083e00e86d7104d00b6016820e88572a8412d441f818620042be438594b2167a1a6c5630ab5097e16a825e863b2b0c0c4844c8627109450542d1957e173c34642a9956a173c0d8427b99063204428882d1265092e230845f15721eec36441918e9e09ec55e4167958a21f42ee4025804a212c62a83070a8202cc005883f1a7617f41038d43157a21543d4897912620ca4160816715860aa46b68a83110e2b0472d819109563b0c28e8eeb1da23c5c7228df50c39064656187a9158a0b0420684b505a206441254167957a2b140fe8ac30716059c18e837a85a32b0c562840d08b2111a106ceeb15862b140fe8f1707161ba4206834c8227108c34740259d062b0455e8855158a2b0c0128ac3158a07f41c5841905a100961068ac5158624fc1898ac5158624fc74183b706fe0efc55e885503fa1eb416083850922133c21f8041157a00943a18021011e044c25d4385958a2b0c49f845f088d0c4e22f8448841b219c2158425084614fc20f8ac3081a108c2128975158221e449787b30f4a1eb422f8449013a1a4c3e58a6314a21a1c1c28261041a02e44958312885721e44a78ac504aa298c26682570c2e10ac4f78a7f12b510ae470881515861ecc3d2829507ce27b44e587650856197a3e5c81510f21f943cc89cf0529107e4f787cb14fe107a433c18915750b4649f845f088d0aa656281fd05a2063c06482a890ab2af456282c1157e0844561818f0c01212e55e8ac3158a117c55d88459586062401782f1088d210656088410139092e56281fd094216f449f824b06f50d1e1a38abe907f2b0c41f82668df72b0451d86fa90831a4c25f483f8f5a18cc55d483787b6259a093c12711f51bee37d84be906b00ec22f83db0a351f263418448875f12a454c438791ce0e1a139c093075d050655e82730f920502417c7a50f662b4240fc9651585203e55c852309d91ffe04c82848c2320543ff450992de1422305c60b0c2226ac70a4321860e0c82313c59712ae189a406cac308be113226cc7a90af2292c26c460394c609522b5c1870c05088e3df861b1c2a0ff42b541af843e088c0d7480990f220ba3f4ccfd152d17261ed839a8763) (ReplayFast.packedGroup 6 0x2b0451d817f12f62044000805b02da2aec2ea8083157a046c56083a902fe204400083a50a06217402886530842057447085f282bb2aec08d896302f62b043fc89cf0baa020c55e8a3b12f60e64230845b08a6174c27485c9073e02c452983f7091e05720b6cab90312117c37a86b3101a0fac1af848d0936126423a809d07362ad415182c10f5206cc0b6822d126a23cc123416d82da273c1b7416d89320e6c55a805b05461ecc3d2849b14760f940b640d1957e0844068424784c2091a281c9590b910ea651d817b12f62044000883910e621bc1cc845f157207f4068805b074a296422f8ab90bfe1a641a743a5956a1714151439992f62044000835f0ca2126c249849908320e6c55a80d100b60a8c3d287b305b60e94281839881a31c0455f89030f420344500411b8b5e2b02041c11b010601f41d4411b82362aec319411b94b6175455d897b1022000402d8ac10fee0eac51d8a7d14ee15fc30485f7156a0c043058ab514761eb43fc89cf08361a04151852d0b661f0408d460b95721bd4359849b093202740b6c53f030e0f0451f84cf12b205b2304c42506be1a1c2ffc4250afe174c0698013032e094410481230d4917de34c834e8bab138c560439b87b60e6a2e4c0b1018116be43e85ae8b8700ac3268ab88b7f068455d40399572062422f80388b73117c22845b595da14aa2d3c4f30a5515465738551135638422ccc40d08a10c1e18389f919ea0c822cbc9590789090655f80c905aa0a72077c23f048203ba09fca630aee04fc46a45818c2e15da2bec94b013d15de53184cb1395156e4ea848506f215dc19b450188f6142222aca970efa040221ec52b0efa12721f1c58d11b50eae51d887d0fdd0cde5608a4b0b310bd6561865108c61b042308201157d094656184710b11071e2cb8abe828301dc4c789e480e32b0c4b78ac500e21b4c55d407184a201c44b78ac512ea165455e84cb04a901c6561897500e211c455d40718cbe2b044b8897300e22b0c4b78ac512ea2aec3608abf1006196417a8ab90ffa1c244dd89bd137226d45c7802b10f21ffc142894b131e14dc432857f04aa1f9404f84cb08aa19a41f083ab0f060bb43d78769038e050217acac312de2b143698aba80e32b0c4b78ac512ea01c455e84cb15761b4c12a407184a20bd40388aba85eb165432c407184420f8c55f8ac312de2b14128809312e625c44ba86d308c611b432889dd1572065c1888255087a0cdc17a857b0a7e2a3c038857d156a021c259c7db0f5a14021f1c9750d822aea1d5c66902de156a18bc31715710a06278820684a32b041288ac312de2b14259837d13ba0c4400b80110b0225d42ae84610cbe2ae438485a7157e26ec4dc8973015225641f18481156a1eb418985b915722b0c4b78ac5137a26e44ba8669050205bc2da84cb075603da2dcc37906ce0d74291810f154a20e442180fa89672b0c4b78ac504a216044ba8429137626e455d84b30b5b0a2c4a080c30781169e4ba86c11575165e33882d084a326ec4dc82511581160e44686108b032b0c2388aba8a13350429543419586117c1a0443785ee10dc40f41f5957a350c23d81f39a9614ba0f8cdf515ce15443e98e110c8a09fc6fe8a89104907b653e81f303e207b40fa83e50a11040608089f919ea2bb225dc467151212ec66f418f8bf6063a0d7c4df09e217f410381ae8aa725cc2d64193890e064a2a8ce2d13f51506716861e8a6b221c3054517910e385a286c7bf0c15142e6b1893089ff358c54142ef85de34ea005c2ef001502ce0598d3889e302cc69d44df8166002a269c75b0a2d12763ad858288cf1d6c69b4307860e142a217c3070a810406080850a87a711844f8855c864f0c9c2df4149811a05221d1c1a10745028e0518ac2875f263c21743ab8e5e2b121a2c32706890c4e35b8ab4831b063418943698c822b121b2c8890f990a0e1418ac4856f025c15b434d94b217da15ac87f09bd07664b981d8830707e40c14267929e1d8a05ac87b0169097e36f86ac84b71d54328420195721e9c39e418f8bfa063a0d7ca991259063e1d7892c80c3018467087e301660804303825f00c22ae410083b91ada00ec561818f08be06bc12d425f9a5a34e413384a884b72ae455d82b48403018467087e30166099c1b4406180c233d41774199957a350c23d85fe80c3002c03083ab08ce0eac696834d0772181c6b7819907562b0c36e8aba833335041b282011585018669c85fd0772181c6b78d6d0952097c6b68d6f087201841e98ac280c32b1403081991575018605e83db15020f144ac806119be096c0808c6d0b2e14d4560425f8872097c562896f09e22b0212fcac300ce2aea030c3db017a2a0456183c3120a063c030825f1575066601881991231121e080854088cf2af42338ac284032aec36d8067158a121c0338ac505aa02b436d8a8109a6040418385c318da315c10087c7000220ac34b4487932a297444a8a3d12de15421a6c3ab069a2b0c233c6dd15750eae6b683b906d20eac269810118da25845604439957a350c23d87bc87eb2af46a0851f0f790f4e0338aba8757350c55e800b08f617fa1b4c00b1a7617f21b2cd3b1a9e1c5a1a6cd41157a002c2ff85fd0a3e34b469c42ed869a2ae2174c8150be5050e01585b880bb387470f836906ca0172074c4ff07a5028e22f87c880b7))))) (q (q (q (ReplayFast.packedGroup 6 0xcf44ac895c82eb2af4140814715321f4c286895f07fa2b9c3108e670aca39ec451820c82c3069c6fa8cf500160eb42438cfd08aa0bbc2fe8ac3008a066c6b683b903122ae433687a90b7e23040cf8197163e396c12e8ac11c8a15e4525851d02861c641b584131c1205d41388abd05022a64286895f07fa18841bd89631d8606ec5608a4b0af2062455c85bf0f5205840b7858b14fe29e418b89e7052906ee741856503a606ec42b88471c3e2b9c7338e7b114608340ed83bc83a72b0452584130af22ae43368ac30f5215743fe81d3062e1e6c0d689730cb2057c3ed877083b7024c13541a7958601140c48ab90f5216fc4608b1f04ba10642ae87fd0eaa0c5c3368ac1096615e452585ed06d6057c209859d034e06920c2c7290e56234a0b7cac1125e12ca022c1e51586011437a8425084605bc67a83ad090e33f422a8eeb12c60aa40f086b3074a1e7470487a900c6076c1c0839b13e23a0c2558ed11d86396c177825d00a22b04722851d10fa3c5c14d8cf5075a121c67e845515863bac4b182a902de01140f086b30dea0e943ce8e090f52018c0ed8ac110fa3c5c28e8a4b0af23914212842307020e6c62a881513e23a0c2558ed11d8637d472d82ef00160974028866d02421c6413881850eae05cc55e8d6d0a0e14c41a487d315190a6e6708aed151206c403d8ae3030a35b418d8df519ea002c298847b05350c6e23f8abc83cb2b144b783a9158106c643d83810fb60d741108099099e06c40618a3e83b727c456081bb0af2292c04e869307ca0cda031c4250846035405381870a7e062c1c18ac1147e23da022c16f1d060aa44b18ac31dd637d472d8cf5075a1ea440a806303b60e040228423084a10441cd8c5503ad076e03182a9157205bc56187a9063610440dd41d792ea2ae43368cdf1d86002c2438cfd08aa0bbc2fe87a9158239142bc8a4b0a3a21f401583630e323c5c704827102e62af46a18281043a141c303822908ce07d4286895f07fa18842b286e9114639ec7338ae70aa224ec6fe8645064d01164b18ac3088a0bdc23a846b15821ea455c866d07d20e0440a825d00a215e4525887d10fe21ec24782550e3219c41b989730dde05ac55e81d7098604fc0ed87dd008906ee4ba88150cda09743d48ac10af2292c1b182710e320dac55e817502e607f410e823506f2042449a893706ce298c0f2826d07ce06ea208c4250846014406a80a711821de429f8ac1020a0a8a18dc815157219b44b18ac30f52194417b83e903a625cc5c789710fb6140c2b686b90c5a0c6c0498abd1582292c209871906d607f410e814d1222014a0e9c66d158215e45258907062a0f3c38c89cf083a0de40ba8109126a24dc1b381d3072d018e55c866d12c61ea402889f10fae1a54031881f12ea0dcc1f48411091e2b02208c857102a2b0c5608907062a1042247c1ad10fe140a0b7c16f10f22b020b7c2a902de205435983a513e2173c5608579125e292c420866d091d05be0b78879158105be15485cf157220540b780510f5209743bd890d1182074427489750cda123a281cab90ce227d2274c7a905ee0c5c259cac1046a15e4525815e83a327c40e8881f0cce08d2208c9a9082108d65518ac082df0aa440a8ab90cda173c0b78975046a252c2e7884f124e24bc5604235846a242c24742359296173c493892f158105be40a894b157219b43d487d705ee0fa4259890b107a19b4560857914961a2438c84c5142a10740ba816f11ca23840a6823515a2079421344b38b9e249c4978ac0891f1ea456085791496053c50a81730e3112363878ab685371f4c14d41f39a6a07ca09fc581027d106e056839981aa0e621fdc9a313aa180c20843e981ae029c2ac43e590520de21e5c4770e150eb6636861885b3026416c43ab8a2e15421d4cac514b21bda170c3a915790aa6561841905c104be49785cf0f5204bc15443a983fa14ca0a7c0d5014e053a16cc0a705b10e964ba86f48733029c1bb437587d23bac1fd42d986ae0b621b9c9730cdd06160c2825d0192077a101cf1700b63c5202bc21100ad031e04b80890ae20acc138836b0126031a088cac10222080a184c4c30fb901f603d807d09650b164b783aa84e721f4517426188322a12123c37904e508b655e8d4308f6274a097c12f0f6106f66a581b388f624e20bfc373157905ee1df8e8282db21440f3415d958611dc32f414f8f5218120a4c8231171046e52f854e81a324fc3c9400f801e10840a7408392ae18a2027cabb12f6204400085d50106013c56087f71476034429f8a590c110346560887d102225ec4b18a3b0fee2af416d800114b218241a78ab506020de40fe81490c6205a41ba404f81062af42ea8abb010a034456089ef13e200043fb89630b121acc55c87f90236013c1cd849912821f5a027cab50b8a2ad402d868114ee013a08dcabf03360b12068c083157a175455d8811023605fc0bd8ac1147603445608a3b023605ec0bf8083157a175455d897b1022000407280d510ba256428181bd156a0c042d683ad08da057424c82f706de23944aa89cf083620bc53b884882bb00040bd897b10220f0429f8a590c11034606880a701be21744ac8503156a149455c86f50d660fac246849b093211d404e83cb06220f441ec830904c225fa068cac101062af455d80d1157617540418abd0236) (q (ReplayFast.packedGroup 6 0x1cfa031cac1018e0a4c0638ac31582258c525809b0f5201445308815022e02fc2e5865900c6172c40a8a610db6292c2bc87a90dde19b43ed8a4d06ba1c64427884d02fa1c74469406395721bd4359830102ea018c4f88799147e11fc20e411795862b04063881514c2136436d809b01ee1ea432b81170356046c4ac884304d62a9208dc0a9027e1bd41d286b300c6046a09fc6db149615e43d48ab90dde19b409f8ab90cda27c4427881f03e904fe38c871d1515046e4f88a10818f2af45618ac112c603dc3d48815018e089437285c710260ad432b809305b6046c0d886f482372af45258579157219b40fe836b00a609bc531816b084e27c43eb881f12ea0fa41e740c795862b044b18a4b01361ea406385cb0cb2046c37187810f720d7418087f7157223040a2411b92c6031c2e58659017e2b0c5608815157a292c2bc809b0f52046c37a86b30602061c0318423084a27c410b84cf084215ac332809112b20dac38c813f00a5046e06385c118da121c55e82db12c6172c32c82031582074440a851d1cb6382452584ab1d863bac2bc8e4501363a0c6fa8ed10f522ae466f866d020207f438c814f018e1704636848709be258c3d48ac1157206646fa8cdf02020a043038a4b0af219b438c85cb0cb2048455e82db040602fc56181d1102a147472d8e091d863bac722809b1d0603dc3c687910336158410688c10d1231540b98507043a0c7c3a9875902de257c28683fd0c42159437488a31cf6399c5738e1f14ce210c08d414f9ada053c70f8901107a210c42381d7149a04fc29941b1830e133a063cabd15862b044b18a4b01361ea408b86e3018e14ec29c81a70cb20d7418087f7028a2ae2063cabd022e2b0c560896301361ea4636825b090e2af408b86e71e2e031c6b68ac10a3a396c56181d11c12258c2558ec31dd6391404d8e831bea3b4455c8cdf0cda04040a78e1f107a02d419b8941044505162ad87f0822f031c5618ac1102a258c04d80f70f520c2c0508659022e2d4c29c81d715721bd4359830113e20514130835b07c622044ee411795862b044b185790f52045c37a8301030e19c40c581b0822f028456180f70cae2b044b185790f522ae433681d707d20e6420d82f105ed031e561819b1582258c04d87a9022e1e1412d80c6822f03245618211059e23240cd8ac112c615e404d87a9055e0e6408b80c90142075c33f8ab8822f19fc08b425b8dea061c180818b066d031e56087a91572230433682230fee21ec2ad8971018d088e3718ac30f720cdc281822103160bda0d8c2d90375045e40a8a4b0af21ea455c866d0e32083408b897512e225cc17b8502822f04840b98379043a045c08484bd03620f141c0832e841b2ae4336805113e2213c40f855303eb02d428141d78cb22b0434e8671018e0d743fb855a82c3350c0b08abc836f0e5c26684f8835f119c3be8a8882df121c140816503c2337c23381f4829f0a040d78a99044504be363820c822b1e6422440c794961fdc3f8409b83ae06f456285cf01ee1ea455e812f01422b0c5608579125e053c2718a4b0f7205bc56084e30f72292c4978579158616fc3d4869d0cda19c404d81110e32121408a814d018e20545318427088225d43f341159582292c561821d06c61fec223811508e606dc391416f95721bd435984250846210448e834b0b4504be55e81bd158a173c3d4805102de088404c853b158215e409787e1016210140488ac3099e096a11ac2610aee065a0e8c3cb158505be3d485cf01ee05bc18587b909c62b020b7c3171586066c0648abd059e1e2440a81bd158a173c48e890d0f5201445608579029e292c0b782350b7612fc335867f0e32155c0e8814d05ee260413043178f5203dc2e7879f0dca1b8c18b8ac08637213c41881451515070e0e1830685c3014c170826e837b1b9c54084e6832f05ac0bf4165951207d207bc05104ba01140ff86db0dce2af4561819702ca0e740cf8ac5083203da0cbcac1158601143738ac50db62af43b987750dca1b8c3d48317037a0c9c18087b9066e08841be837b0316065a0dec0450dc61b943ba877315820c5c7418ac30dce2b1428e8e5b0db60eb467a848719fa11543bb8d6d035e0a0454c8df50a1a3c5c6a18abd1572337c0158aed1c12257c77589631d8639141fe86210aca1ba44518e7b1cce07c418d81bc86030e94525887b0fee1bd4180882900c60de219bc5790f521ee404c81ba864f0114373896315890c6e3678a7a862f252c4c7880885c305ac488429b9a9606ca135c5790f52053c1cc80b11455083627e821c83cb164426d854283bb024c12b41bb873e06ea0edc5a115a9075e2e78ac1149621e449784d90826053c40241d39bfa0eaa0decabd1bea257c2a881b31bf906ee0ee85a883630f0c51f83db10bd069e29d828e832f054c0074175817e1f6c383859a82c32a240de4045808a1cfc560414395122aa2022c161158601140c48ab90cda066c6b687a90b7e23040cb8b1f1dd637d472d83ad19ea121c67e845504ba014456085791496050c43c888110fa2e1438c8e091d06258c761817512ea10642118363073609c440a8c550362075c0ec82e110ae0874084825682eb2b0c7418ab90cda2b0452587190a3a39146fa8cf500160bbc2fe83b91cb609743fe8255062e298c0af81751582292c363871b0ff6) (ReplayFast.packedGroup 6 0xfbc1fb8879102a000416d811d1582292c55c802b073e15fc33686510ba61a4c23081bd008a129c271887907b60f2440a80010f4e02c40d0803d01ba0d0c1fd897310060e2448689210222218c2c3823f024d047622287d7050a08340fe82a5117a0954479823f09ba298c17581c5023903de056837b044e2b0455c802b03160dfc1be8123008a10844a0881500020b6c0de83bb09c60a142238445051e085c22d845308ea22f402c82b2808b2b0407b8abd008a053c0b3c5c30196109418c40f7957a011456080f7029f2b1452e816681ef2b0455e80f70312000440a8a6107b606ac1d2803b08be04fc19f869510f2252c0fa8877091903de55e8ab9008a2b0416280ad01ee0f6c55c866d0f4e292c0388471083219f43fe803d01ba02ac09282fd029e05c207bc13f00ce06ba022cabd008a1b6c560873f01ee1b642e1837f06fa062c35a40f7957a2b0402280f7027f205436d873f000202c453083db015a0e7c2cb888106fe0df40c5894102462a2c42e867905ee1be41a080e701be2ae433682ec81ef01145608abd0db61cfc369839e815702540ea405981261f52022c92114f2247453f8abd0b4a245449280450ba20fb418c40458b4a205402281ab0d66031c348404594c2169405880ad0c22024c022818b132e133a022ca610b4a205438787e515721e9c36d80590ca2118455c866d0f4e15fc1ed86db00e211c409f867d0f82011406e8393090a02aa02cc0c700b2216c3eb83a30f820a54560400181ee00020b4cabd02d2191a055c66d0ffa00f44d18751148a292434986a10685011602280aa841b175c32c84e30bb619444f5866d0f4e205452588790bae0a3c48381210ce2157c4d883870c75082e0738558840714e4315862683eb21745c1886083cf1a7c40d40c780c6031a0f2c425001d06c66fa873a835f19b436d87f50f4e292c27186ef1006176413e857104060aca0d3c5a71311029e2178cfd014e0d240d7829a832309ec2874175842e19c440d40558d9e1b5c02a41059906192464040e193ba183c188885e81b337fc708845881af35640c88d568047008c010893a8113021404486b0812f025404b86b08037006400d893a818f2ad40008ac501ae2254063839e81af0004562896f0709031e56286e7050502866fa81d2800302840fe8000815702840fe800180022b044b08abc814f1344183405591fa079a000c00103fa0282000cab501422af400080b115860d3c02a8ac10dea031a000cac1157a08f443c894b01561e9c56180d7156a028455e80d9158602b411e8419014e2a3c00081b105e9035e37784e3042e19c404c85370eaa08344ba8650814f035c053817481b32b0c0568ac30416133c37a40ab8142087c55a8ac31572062422f83db016211e2050cab500a22b0452580a11586258c32980ab157219b406c853b0bd6196407084610ca20d7c0c584230735038640a85eb16a614ec29c81ad062a0f3c3dc81a70ce20de42c6861d11a9036655a8ac10142014456186530156031c55e8ab90cda1e9c4b18a4b01620e7c16d81050da6062c4a0881502c60bdc1f481ad03ca06c4531871304da1b942b8836a818f2ae433687a71586014432983db01620e7c2cb837f06fa0e04369818b12822054530812305ee117421383e9156502ae56186f50a8a2722050c0e10a72038406b80a715822ad40508ab500a22b0c05681890156038429b8ac109c62b0c22f831d01b208f410b8465102a252c18d80c70d6502ae55e82db0a6207d40558091080a20d41b841f59586133c37a40a195721e9c33683e909da2b0c23080a10d3a02b42718217044a133c328417595721e9c27684eb055103865608ac309c6038429d87b902ea25d420c8879034e29a43328363043a19dc571837313e21acc55c41759582138c070853b0f722d4c0fa8abd10f21bd455c87a70bd6069c32c86710cc219741bc8403036e18540ba40e183ea2af456084e315862ad402880ad05b6084455c87a70cda08542118425099e20641128091080a19c40d885b10eaa051c1b883db06f6038428d421584222ae433687a71586088c2df8b1f03621ff42aa40e181c20852111c1f504222ae433687a71582205455e82db09c611144f882230ce206c417b855484472af452586e50ae20acc2f182b506d6024c24282e084232ad40fa8abd05b62b0c056805103121bd42118425099e206404884050a6220d41b841f5958225840fa8ac31582138c1088ab90f4e21e411e894b0ce208340d889750eaa1942108cac11586117c0c4887914c220544a58569090a0452106c81514c215a42428a110882211c33c82dc84071c6c38c41f595860aa40c48ab90cda1e9c2df841908e20b5c0d887fd0aa907965618ab90cda1e9c328846103621d5417680a10fce1a7408b82e503ca109a08ac1150ca1075e06b80a709d906c604c835705c506ae238841902b906660d78d4a82fb29842ca858282eb0b3c2a5415d831216e20a7c40b128211c422b845081ef2b044b18a4b00c601c407b814f158610642bc87a905521bd42df8ab9118219b40908270829f2b0c20c805b157a05a411b40f781ee018c561813f055207fc36d86e712820e2c55e41459572337c36785b4827f2b0c32b82a882372b1452c86f6822705741f68112822f052c55640c793e211dc43240639582018c04dcac50dce))) (q (ReplayFast.packedGroup 6 0xfce4ac894b018102ae33687a701550f4e4ba83d285430a8455d42f985f22b0a1f4cac308a611a42ae424b8a4a092a1f3c94b14590f960ba84ab06190f7e76183c88797396c13f43c99da212ac1c843ad8c0e09fa1d5c7bb0a2909fe286827e85432b0c0cd800105410ea628e882084b7337c3f18ab901422b9c49c8023012e096c36243a390fa17ca13fc0ed03a609fa1d0c94b102a2a2c405856286c7186c2868023012e13cc0b2431b82fe133a0fac3e903e9046e562896f0dc2046a185cac5005221f4520836906360c2a06fc815156a036c52b80de85f310343a441418cda292c56187fb06c60504328402d805a0d42148ce0905f20a421cecac10af202fc3ed8a2b06ad069e01180970036069a1cccc6d19ea315466f83211572029c55d42ed89060452135cab5125e0bb2107ca9904d5066649c820f03310e360f586b287172b0c22f81890d290dd609082e30439035655a87ad0b9e24bc292848905460354022434b842e00fc24442b3956a1eb42928313091219c2115ca4b04560e941e7427f8e0a0e42135c0a104fe0aca0eace451d86036473181d51146264c186838d02ee0dd4770872d04d5002e00582ef84220bba18cc34b15790a361da832e84172b0c229820a83670c4c47c4199828606cc28484fe8037008c00d828c8187004c061856a82b30d240cc40e582b21d0206fc39910ba037c072431198aa33d41088ab506b61d2c0a142ed8b9a0c620a2ccf518aa337c19081451575026e7048c55085e0c1c27882090c362a6413d809a852338241c58df50e75029e6a18abd18aa084455a81610622029a123c51d052108ae55a892f05da1aec357405792962af443c822b048e0de426680568323315406c8191150d036670480d8833300f40cc439191460d4c31a819302ee264c1868174842310bc1088aba831b3b8c0c6430d9dc60c320c9ceeb03250e367758512838b105c0e2438b8a821882148c5410c45026e04d829087132a241484195832a2afa0b7c03d02dd0bb62e782ec85530aa4562438594b20e820f2c01703c90d6e01e8cf5069212ec1ad8aba86ef0ca4104435f9532063c104435b95521df407b41db98aa0c1c1908a891a962b9c050827b03b50c6618c8ab486af2b045258a12869f1064065434395822ad449788790b9e036c50a42b7856e2b021a0cac11496220c4ff433d91c2251c49a8584866f0d74197c7db11990cae55a8ac10af212fc03e8a06808b263c022428598aa337c1908d431a5a0a12193cac30812195218ecac5112225dc1ff431b942e1bb437588ef0fee0eba18cc5230d5d00f601e8aba807300e410c431794c20b8a0b6c9f1103d05160a2800502d909fe13f893886231914367851886172b144b7839086032b0c20c846315750a3e562828f0a990bf65628a5912de28ec43e83fe851f2e442a3401d98da007414742f5956a15cc321838c85db2afc05f865a85d70b54226419585aa065414e42e5817e170438042e19582239c17042e393aa2812089c113158501563e7805485c315d427a42dd9a5a337c6a0849d157a2ae421f89f685830b043d6860085b30df41bf8abf032a0902142c989050a00140a2409f92b20fcc04f42d7956a17043d6895085930b2455f42859a5a2af46a1847b05ad051666f8c55156a051414242d782da2622154c40d094d0476421811c80ab1b0c02a41359a5a31b40808d351a82352c55e8c55085e02cc2548ab50a5e142c154849c826334b463681011a6a352c62a8131127213fc002828d026a1272098c1011a6a315455a8d4b127213fc06b8284823f04c408f42b794620872068c45f01a10ace7048a9912be0284573893901ae1f4a157c52f0a02142a06cc0d91c9d09ce2f48272855304143da42a5820a209a14dc7dd1332225a147c13501d10396072837683cf12ac0f342858a0e1272136c3ef09c109ae3ef886884c3263c2be420785de081a111c87904450976561845307bd088e530822284b713cc3f4423d83d61662108c211060d05b6295816d087908de322893a8467066c154420b88d6276a0fac20b03e9088e40a894b0ad1087e43c857c8417037c10542158e621ccc4694083902a020a108c77d0fd100f6080877d0079083612e811083bb3b140ee42099bea1432101c32b0c6d079e403863683bb201c76b41d59cd239f20e2ce670c4906be26f85fc8017002c2fe41a18bf617f20c9cf170c79063678b85f482eb3c5c2f840e18c2603820b8c97504c102ae04280aa82cf18c4561405d803601720a0c4570ba5015e02b8abc80f701ec0a0414f8da62b0a09fc09b089504762e581e680fb01f455a41118a962afa07bc09b09a503be104818c8117022c15b40c78b7e1a2a04dc30708cd01be3e385c1040501163ed817480030004561403d83262a5a007c3fd0c4500065608001158a1b9c39f4001958200042f0802f0312292c05889c907b600ec22f85dd02ce0cfc0638815074a1a54007885d10da216c43b86f5081a1514414887912161aa2007c94b0b2d0006560809b00022b0455c802b015a062c1be80b107b603dc2cb804506f6003c0b1842105b61b4c09f823304de07741344001815a01141788ac115720e7c27181bd07b619b43d380b1008a129c328846100021b8c37286710a0600f4077400195822ae4015839f0ca2114c0de8045094e01bc1ed80b1079a) (q (ReplayFast.packedGroup 6 0x292c55a8579102a1cd439084270e320e2c38640a787ea2a644af8ae70e0a228c4c9818d02ee0c340ba406f98aa08440058ed100c6011472d8abf1ada016c6fa8ac109563b0c28e8e451d0610bc1408a9906ee03b42b2863500de080c7048d6d18aa10bc10882811532257c6a18abd156a018c55f85c118da3914573820f04f6056204ec063156a171c5608a4b0af202fc5618045102a2564240882314560f140a4894106fa0dfc1ce8357097e233c11383510ad600fc19d8201130e0452031cac300c62aec319406380c60bf4560406380c62aea04dc51d1d8612ac03ace83001e28a4037ce83032605dc0ba830d1326228c72d870480c72b0c03181ab157219f420c8ac1156a1ea44b1865108c2292c038866d06261e6c4d183cf035a26cc3dc8433056a085a031cc5519ea0bbc5608a4b1da22ad42bc8ac30f52080c40a806f15822b0c022881500c60e2c37a8409084601d45308a8b030e14fc39a818b091501d656180450dea108c20486b3156a2b043d48075030e14fc2678421031628fc1e080910d3614f417a8959020e101412b81c902fd01d656186f5084610241d2820307162ad456085790f5220540c3853f099e108406f84850469018e5608a4b156a15e43d48ab90cda05040318a6104be1b6c26c83ab04e21c6419e863f06261d1438f89370d3e19643bf406399ea018c63682db18aa337c1908ab5158215e455c81fd158601140a089631d8608440058df514963b4428e8e451d06080c40a8e09085e0a04303836300ea35b4064819b158e11ec529825d1cb603b404d808d11ce141c0a4816f12b20fdc4af83a3112e0f242618705094a2be204dcac10a3a080c7048c5504222ad46fa800b085e0a04303832106c639140228e5b01da2b0c0cd8d430282258c7618a4b09561ea4741881506aa05944af81db0e0a0e4452c887d12de0cc453b81ed0d020bb203accf500c62ad45608ab90cda12ac768851d1c8a01d4046822911ce026c52c86e710fa0b1c08483668137080c7048df518aa10bc67a821105022a644af89631d86396c04d40758406382455a8df518aa10bc10882811532257c55c800b0c0e337c1908363158239140318c6d014e028439d82471a862b0c022814112c63b0c2558ed10af214743d4835501ae064404481050a4a0ea428782a3037629ac07185df0496028c24c865080df2af46a083f514c201bc22f818907160e9437a8409030e04543ec84230a7e062c06f8a3f04e212144c882e080df2ad46fa8c550016181c56084d90db6097c28f8211149612ac28e8e45158601143d48e830406382455c8cdf0cda05040558321025e141c1aa86b114f601bc189861b0a5e31b4338895f0b42076c0278ad5001e396c03a406385b6315466f8321156a1ea45608579157207f456181410cda08440058df51496018c72282031c1210bc2f582d704e20a04303836301b6121410e80d71ada066c563822f013a25d44b8865905ee19c43cd40db92ae2ad42bc8045102a04b4070838107c5035e1018e0918aa10bc5258ab50af219b43d48045028209c41408a9912be258c7618ed10a3a3a0c1aa821d02c2035c39d80a1048e15940f388a31cb61c1206bc66d156a296437387b7029a0b1a022c045046e2aea022cac106162aec5618045157e08cc5618045035201145608ab50af221e449784c511c6239c67a8c551572337c3dd835504d60c8406d848506f2035c1018e09156a37d46b78c5519ea0bbc10883891532257c00583771da22aec5618abf033608141648ac1149612ac28e8e45081e289c16782b1045e08fc04e897512de19642508521117a20ac0bd836d1cb6058457381c500e9035e55e882b0cb20c5a04ec81515860c5c241869503e101165608ab50af221e449784c511ce292c1a0876115762b0c40a87a90686036c33584d913aa15fc55e809d03fa09ac195822b0e320dac0a68373008a0b5419b819b0466024c46889c304de10ec3eb4045956a2b042bc87a914960d0c335892f10f22aec3b0809d06560dac26c8abd03fa15fc7618d6d008a19f410681a4808b080c7048ab51bea315467a82111582292c3d48579068613641038a9912be002c1bb8cdf125e21e419584c511ce238c1aa8d43157a035c0de84ab157614747228ed100c601142fc8c6d0732076c39d8e5b001e064416940459582292c55a87a90af20d0c1a08879125e19c4022832b03b1027655c809d0d650a2e55a86ef008908de55a85cf017e1d3456141f1928a15dc478409b99be3154217830709e206bc6fa83b918da026c0768cf5064238246a1839903e21cec38280a31cc6064411b8a86839b108c55d84cf05160732169c70507f904b604a808d156a04b4575420384062b0c3198aba84072b040e88aba83cf3b0c39c840283bb3b0c70480a10e0a228c39d8a871cc61f7c0ee81e703260f940bb41d393121c1406c83fc837f0a8455f8001157503461d488a3132618e40c9817702ea275c18640a3864606fa03ac1d30e761c1454388a31cc6080a036c37d06fe2b0c1ed803b08be272441a80d108161024051833f05a61a64036830f01820c9403a847c88172b0c206893f0e91080e3ef820281a3034456143fd8646398c0dfc635037e0ff2204cac3084a13521fdc2a1157e000455d420386a62a4410183fa880718d41fec99307f7064c186817502ed) (ReplayFast.packedGroup 6 0x2afc55a8ac1102a007452c805b10fa28ec4b7806f030e0e2c15d836f02d62754077837b0dea108c24d84cf0a7e01141128a3f02320b1433d8113018629f42dd8a15009e256404f833d042e061456c80a5076501be55f8ac1003a25bc51d805b14b22b0c55a8ab90f5a00ac027857f024201bc14982e30ce20c4c38a821c80df002c2558ed115862afc560801d157200ac027857f1d8628ec04e8e830a3a31542178d2d0166337c1838d6d09520d7c7228a99157a029c6a181310142003c2b2863518da11ec67a8e5b050a0752022c493063500f60c1837a805b2af416d81fd15862ad40128485043a00b42bb8413084a1002012cabd03fa121410e8ac903e10076560851d1da235b455f800b095631542178d2d01662ad40e8857f1d8620540128a61052633d410884a906be2a6400e838101ae39143e28e5b12c22ae466f80ed18da1eb4377832106220664050870501460c8c731863501b2064c0bb8175061a264c4518e8309c6252c29380d5038e19c410b881d11ca0de453c8a7f101e03a43668244803b35b462a842f001634b40598abf158207440128a6119ea08442548a9906be2b0c2bf8ec30a3a3b4455a896118da007455f8ac1004a25846368d6d18aa10bc0058d2d0166074467a821109522a641af857f1d86382428e8ed1095611ec722804503a22ad41498815044600f44a584e310f22ad449785cf03fa0a4c530881515862ae415987ad0dde0a2c33882170442026403e8087083e22bc26784b90ca20b9c1ac404580ea028449c835b04f62b9c6fa895e803b3504362801d156a2b0455f8025052629840e888151586173c497887909c6088c0228ab905661eb4377828b038e19c410b8a7f0132203c151817900de0c5c08b83d307c1007674189dd1c8a0f441ec801d0d6607841f583a5071611d414482e30fb224e42838e5b01420d24076852b0aca2624048401d9a8231b462a842f001634b40598cf5042212a454c835f09562ad466f81450262028400785650c6a064c0bb8175061a264c451882101b20b744c4801d0549024606c80d080df2ad45528a15043a13ec435860c808b205401ec3a507160e843cb40258afe3b0c55f8ac103a214747688d6d001631542178d2d0166068455e8d43087211ec54c83771cb6009401e80d71c8a03b4022403d9ada3b44560851d157e0744012806f18da3154217800b1a5a02cc0d0843915320ddc55e82db03fa11ec6a18815158615fc76184ab156a00f455f81d11296002c2718879156a24bc72d8c55085e34b405981a1087235b454c8377157a07f423d8d43102a2b0c2bf8ec30a3a1eb472280ed008a1bd420481870716108c29f84cf044a02e404881ef010e239c471807d01ca05c41ea82b6807b277472283d107b201d405081311272337c36286b307d60e941c5803d08ea23cc6418c81020a07c4416848480df31b472d8c55085e002c69680b3034210e454c8377157a0b6c6a18ac30afe3b0c2558ab919c21bd435981e107d60afc0c3813108ea133c72280a1052202443828279014604e4731831f045a0362022ce4518da14746b6800b095634b466f813101421c140518e6301b205144c4402595822af47228c55085e002c69680b3034210e46b68a9906ee11ec6a1857f1d86147476884ab01b62afc56081d112ae2ad42e08abd05b607f440a8ac3125e21e45348025158221e45348abf157a07f440a8ed115860b5c24280450dea0e940c3838b099e15dc0cb89c6808b2afc62a842f001634b405981a1087207446b68a9906ee14747228e5b01da2af423d8d430afe3b0c70484ab19be0c1c362893901421c1403780a3008a398a012cab90dea0e940c380250716133c3518171091a02440b58a6304c9036e03a80a112721b1467a821081af2b0c37a8187031502ae25a82a8814f2ad451d887d0826074440a8a59070e2b0c027896f03fa15fc3d682d70e061edc242821d13d6052c33b836f0ca2031c1c584931166203c27c828c813b00a4462406f8afe3b0c28e84ab01b20ea40518e5b1cc5018e55a8889111a24740e3404599be2ae46b6800b1a5a315467a8321034e06c4543400b9586018c05f8ac100de2b0c55d86331586002c20c847103562ae432a8063156a172c0058ac100e2292c33687fd134606b44d987db0f720dca005cac100c602fc561806f1576002c561840d0ca9002e0058abb14662ae40318ac30c661e1c55a85cb0b8e1e4405f819b040a0a7c7688ac10af2027452586590cda1a240908719008a19b40318ab50b96171c32c8ac1149615e440a8a6109b202ac138874501520cf438e877e808b2b0c55d819b008a09745608a4b156a15e403180bf040a0a7c319878714662ae42e585c70cb204842e08c6d05aa232411f82ab0476337c02d878d157a0794053837d06fe0dec1a880491292057c2838ac11bea3154217830709e206bc1408607157a12ac761851d1c8a01141018e09158633d4190836300ea051c3e9816f0a09029e24089dd09460fdc184406f958a046c43e8a41014e2b1452c8ab50b8e172c03740a7957e066c55d406f871e0ffa005cabb1586002c206865480172afc04e8cf51ada2ad46fa8c5500160ee417784ab1d86018c55f805b0f52011472d8ed1158214747228e8304062054704806f14c21b6c2db84d901521ac430d80ed0aca18d40538a611582)))) (q (q (ReplayFast.packedGroup 6 0x2ae414c8809056611b412e8a81004a25d40198963092e0fdc16f881f14c62ae44a58879062a1af2019c0e1095a037c2518abd14c60c5c1f340259586066c12e820505aa0a642508445095a11d407040079586019c55d4005957601ac01a838101a22b04561801d000a00940c580cf0086001c0194025800a00d41be80d115822b0c00e8205008e2ae422f82ad02ba06d44b08318800f2ad41d38ac3081a25d4102881512ae25841f18abd059e0b942078951090a0a1c024802502e205cc18a81b713ce27a414a87c3000d01264f8883b103e098a019c0cf15720ab43a1803303be070427740479586007410580d105ee0014035803506fe0e041be8ac1040a2ad4064819505aa0b0416b80cb05320be4214881512ae25843eb82b1055611d41f18abd0e06010445e8973159e294c4858765131e0d342448239007e2464272400580d600d41bf837d01a22b04561801d040a2ad4064819514660b5455c8299058200ac158825d000a1f5c2148475008e25bc51d82bb092a013c02d809d02d6294c024896f102a1c5416287970f1e0c4a024ca4f1579011e56180d1000a10a423a82f91d8609740058d2d18aa10bc059801d1466337c18384a9040a0b5414c82ab05622b040648c6d00d63b4472d851d1c8a06bc255804715860344002842908ea2b0400e8205006a0df41bf80c9032a1f5c17b825d05f20b5414c82ab05622ad45198ab9102a01ac1c08e451242242c49180850f060eec1db80d7008219642b782930762131455e805711d2047c45e8acf026e04cc1b08406808f3a0c52981eb051222f46a086c5028a2b5409a8df507590106560801d102a28cc55c83150f2e00b2002cac301a20be4761800b1a5a315421780b3003a28cc66f830709522b04102803506fa0dfc0648195157200ac7048c6d00d6396c28e8e45035e25d424c800513e220ec40f8e1f19ea0c541908df5062201541bb895f01da2b9c38283c91d06242c04280d715490016561803503160124248849912ea034417c8ec3001634b462a842f016600745198cdf060e12a4560820506fa0dfc0648195157200ac70482d518da01ac76883810a3a39140d784ab156a00142718e831bea0104696842f01660c1c25481af0c0e20547688e5b0a3a12ac3ec80eb062e33d41aa8507064204fc127805504fd010602380a5094a0ddc4af893b00e9001656180350316088400e8a33157208141be837f019206545608ab500be2ad40688ac3006a062c48c803f0092007406480410442124424c82f91d86002c6968c55085e02cc5198cdf060e12a4560820506fa0dfc0ca8ab905820b54636806b1da20e0472281af157a350c02380a5094a11ec362837704320014046810501ae12744978ad50142026a046cc55085e002c69680b3035e2b0c00e8a3319be0c1c2548ac115720ddc4ba881505aa3b441028ab500e6087424281710cd22b8c56e814b065e06742d8407595ce01d2039c00b1a5a315418386c508f62b0428e8e4509562ad404680910a3201d424e8ad5014101ae01a814f157500d60688ac1158600741028abb048228cc16a8ab90532205401a825d00d61bbc55e80e301c209e41ca80de80d7034455d8ac304ba007411982f91582391455a80c9147e08141208a3315720b5429480d705320aac158881500e611845b382f7103e1a544ba847501b2036c03580ff06ba148c03e810f1142110a039c0d105f200745608e45156a032451f8abb040a09045198ab901ae01cc43e8a3b0b761c0a039c0d115762b0c12e82f9003a2b047228ab5019228fc102824114662ae416a852901ae0a6415582b1005600d4072891b131e0894244856f076200fc262891906f222bc267862f062a12b43eb84470852298c12b8073026e1d9426e809307de1a9a072c0d115762b0c12e801d04660be45608e45156a032451f8205048228cc55c82d501ae00d440a82990782294c1fb8897095a128425189750986095c18a8abd0b1e1e5c41d8aa481c70fdc264810a81c30aac064829a81bf007410284ad0986128a06dc4b9130a128c531811480d72b0451f841d0fe204543498a630b5601aa06ccac110fa28ec20e836e81af2b0c55c802b01aa3154217800b1a5a02cc0d78cdf060e12a455a810505ae31b407b86d719ea0c84157837706520d14050851d040a12ac17c82331d863b4406b84ab09c63a0c6fa83ca81af0acc175807481ab2ae4561804f00b60aca068cac3003a066c55d4085810a0242061cac514ba0bea05ccac511321bfc2a640a5957a11ec6a18d2d090e02cc21c80a4814f2ae422f85668003000400540a5820207ca04fcaed02850156696852f00aa0aba04cc19f008500061508001157d018e55a8ab90a4a075c27680e70725007600e8063029e2aea031cabf003a0c040318abb157219f455a87ad00b62b0c20c807108e215fc3fe8ac110fa28ec1898315142a0f7449789dc812b08c413440639ada3154217800b1a5a02cc67a821109522a6400e8ac3157606ac66f8321083211c455c87fd157e19f40c78e5b00e215fc0a7855d1d86095453184cb157a350436281990a6a2b04722851d069e0c5403180ed1d0615944ee83331bea38740ee4063956a2afc55c87ad0b9e018c1688915036502465608879156a24bc037c08d012a0ada00ec01d157501165608ab506f22b2c50a401d9586) (q (ReplayFast.packedGroup 6 0x298455e8abb015a0bc2005cac100162aea013c1290fd5002e48f8923124a02fc00c8ab90016066c55f85e50bc6067c1ed891f124a02fc00c8ab9051e009c2718941042e18441e686ef06e6024c1f78abd02d607f417882cb093e164c328400b851e0d1c2f185e50056196405684e30c22085c3388815003e024c0ec857d132e002a016c2cd083200b400a80f1115e086c0f1402d82ce2a3c0b482750941009e51d8272803f248c1bd8ac1044e179c4014019957600640018abf0082001456282ff157a02f44b7802d006500660018abf000a222c562400380062aea008c4f701f1001e05883db020611ba001c019157a000c562801f122a009c0038011123a01045628a61102a1bd42678079083d001e0c4837b0316053c512842902d6001a013c041005d00460088a8e803f007c43c8ac0803f000c56281ab00322af45308003158a001402082bd0162009c22f83db00762054093801f05a2031c3ce8025084d009e15e8189106a117c1ed803b01e600dc325896b0431000e22f804107b600ec41a8019157a0af40c480b1024e192c0dc85a5135a000a00cc01903fe07f41414019804e055c00c804115820bf40108003097200f405d8099106a0862013c03f0081000e0208ac10bc221e40ad815302ae034c15e818911d60bdc4ba8423133e1a644ea804506f2000c41a82188043138c54080291599007e15e8189003e055c3f6401f906a00e200cc04100020af40c48019003e0084126896d004e034c0a984b9006a12c425685e111d60bdc020803508461a64020807f057a0f6c01d80f9027a04ec1c6404580760602021c27700fe0b6c047871111d2117426b4035958a2a0401a8ac4807b000415e8ac5008622bc267803c80872b1403c837f016e265c12482530945010600e804108be2b14445802912de29641ff8a8101721d741d7898b102a2aec0c4811480832aec319401d800a007201fc03b106a0fec15e845f0dba06240dc864b049a07f439b8ac4806b222c1b44033958a29742a680c304b100460088015005a2b1426786f5157500b65408b8d157e1e5443a896f14b20ab44f88abb144e1e7455e82bb102a00960be86790cf60982007c9f10889002e26787d6800f27c45454005800e2ad45618005040a2b04012837d07020dfc0d1800f00662ae455d82d905aa01140058485007e05ac023802d090a205453082930a2219e432c8aa5023a1af2016c02d12de0dba016c00715760b545618abd01c600941be837f03460e040078033040a0b64022800b04ba121414c82b1102a032455a8ab9074e001456080b5006a0bdc4ba818b03e200b44798ae307de28ac0214035800e00d455d82d51586038c012837d06fe068c1c0800f0066081416c8045001609744b1803f053220540648ab515720e9c0028ac1016a01044ba8973136e22f43ed889714a6087c4a58669022e20243c78556808f27c40e687d680170114768800700162aec16a8205004a20546968c55085e02cc0198cdf060e12a456180c9156a003c1c08ac1035e1b0c47380eb00de2af46a18a2b0d8a2564297870f07c60e8c2668377070a31b42528ec300e5011655d8233158500fe0078007090a2b0c012837d06fe068c102800b006a2aec16a829905b220547048d2d18aa10bc059803319be0c1c25480c9156a2ae41d38ac10a3a001405a81af1da201141108919007e011c55c80810cc625cc389816d138d011e10b804305260f744978a2b157a350c6fa826d07ee11ec362852f06ee257c0238e45095627c434a87d703d20cd424c8ec31c3a01d2023c17107ae082c45e8896808b2b0c012837d06fe068c1028abb05aa0a6440a818b024615242138abd069a08e4272404384420d2c48c4035958600941be837f034603241028043053a00d455d404385aa2aea019ca331575003e019800f157500ce55c8a331575003e36b8007158600941be837f0346032455a83a7020a022472d8e451582147400280b518aa10bc0058d2d016606bc1028a3305b200ac66f82d7060e33d463684a906420c44127805501420ddc0078705006624bc5158e831bea2564451806306a61a7c3c78963159a0772019c007158214740128e5b1c8a2b0c10282d90056002c62a8a3319be2ad467a83211a5a10bc059830709520b5c636831100aa1b5c082824f01421c140d78377001e0df41bf81a3000a02d406a82b305d63a0c4b1814f07bd00960038005158202d41028ac3156a032451f80330e8e0f0455d8959033628cc12082d5157214a401282b30f1a018a012c007158600cc55d819b040a0b5414c82ab14662ae406483c112b20f0c1ec8a53156a2b0451f8043004a2af40238a3b10fa25bc1de8045083a024c334831504f2241c11e4047804a2af40648007158600cc1e08abb0336081416a829907ee037c12e80e0804b010c0038ac300662aec5198ab901922ad410282d50a52066c1208815078225645608a3f000a02d43778a61052602a433882170126088403e8523010e0f840628379099e0e8c0124043800e2b0c0198abb0336081416a8299055628cc55c881501920f044ac83c307b2294c55a8ac1147e118417b881f086e1a544b1897503d6036425680df01b6128c55e8a630b6e0dd201acac1158628cc3784033800e02145618ab51582032451f8005016a081455d894b033628cc12082d5089a) (ReplayFast.packedGroup 5 0x2ae2003cac5003e106412a84cb157a298c00c8ab9068e19f4002800b07ce02c40038ac5003e106412a84cb157a0d1c1ed80b1079a0fbc722808b0032001400a801701e20a5c0088001158a0d1c28e8e5b003e106412a84cb157a298c1f380891c8a006455c802b1c1237d40028d2d011603c414b8017002a0f6c05883cd07de018430d80ed015a131c260867d0586002c59383271d8600bc2bd865107d20ce44a6812b057203d409380f90f5a0b442928293005a075c49080fa80230fc40668ec31bea01845628001083209542658abd14c60f9c0448ab90056382430d851d1cb603b46968879015a00bc2bd84c709821064161865107d20ce44a6812b0572004407a400782ce004c112899700f2024c00383650d560374490866302a2085a017c51d1cb62b142658abd14c60f9c0448e091ada337c3f180b31a821ef454c895f15ce1c1443c8817089e10d42cf8edd18da040436289390e762a1c73180a2804b01c418a401f958a250417c8ac5029e2b14161801f00322ae41a38ac10056252c4a0837d077e0eec447881504ba0094562894104ba20541618ac112960dfc1be83bb02fa2af40fe803112ea10a445e8475015a0dec272816305b600bc531825704ce0162018cac5128200c45628ac10a3a391472d801919be1f8c0008d2d016606bc0be843915720d1c01580051ada2a641bb80ed1c1237d44af8abd08f6350c25588151da23b0c4a5894106fe0df41df888f13e200cc4f88abd03fa20541618ac11282022402e848d14c6014c049839711ce0de4242831503e20bdc0e585ef031500ce57387050146398c543873b12721b140808307038631b462b82f109ca227c53482a705ee034c471831503ea0872018c429031602b2012c033044220cc547837b0316162400784750d2201ec0288031004a2af2019cac5042e089c1bd80ac804b2a2c5308024806322f44a9402f958a2af40fe80950b79007e56088310169002e0178ac5000a2afc00f8abd0bca002c42c84e3158100be00f8abd001607fc05f86f304862aea013c7250e4e234a00fc91f121e245c40a801f065a2b0200fc02703ee006455c800b01fa179432c802f0f021d9c4918abb015a0bc400f86510c9e2b0423080b5082a0492013c02f001607dc0df85cf03fe247c48b80bf081a009c22b83db096a1034181851b060a00c40328069086205541bd81fb0af5009e1ed8027158212d408684b706e2086401980f510a600c447484cd05e500be00581f70bca2b141da8a59063a28ec560400b801600bc52c8ac4806707e40e7402f9246002c0028abf158200bc531805b016a09544018abb06fa0dfc113875e805f))) (q (q (ReplayFast.packedGroup 4 0x13c014817d042e00643778ab880172aec005800d003a02c405683828017004400980170246084c55d8ac110fa003400e800b12de02c41cf82db018212544ac8815057613e40264011801a0074211842509320e6a006c005157e0084560400b9576002c560801d00420d1a005c01d00160fe41cf400b82ce001e00e800d002602dc1c14001800e2b14000801f00162af405584ab068e006455c8df500c200146b68cdf0fc634b405984391532143476181fd08f6350c40a894b1da2396c5608879005614747048011001602b45628abd05e1004612a8a6304ae1afc722881d01da004449c820f0e761c140518e63150e24cc021401199be1f8c3628cf50fd1002e40a894b003e2b1453080ad0016108c21284cf0d32265c04980a91581002e56283471296001c40a801f000a002c00c8ab904aa2b0443c8011004e0854266890904ae09f447288e109c619c439a8a7f022200545454011800e007c562834712962b04111851d00322ae401588791c8a298440a82c307b6350405883cd1cb61dac40e83f707de31b4008401593da1e8a008c01919be1f8c0008d2d01662b140028d6d020212a41af80ed15321b147688ab9095633d4328896315da114c76181990a560a2405081d2800f2b1400c8ab9083211c43fe8ac1000e2b041938019004a) (ReplayFast.packedGroup 3 0x34b46fa80611c1200146b684ab00122a644af820901da2aec000814f1d063b442b28635032605dc0ba830d1326228c3828ae70142008c04b801b127213cc0058d4319ea096a005c08318da33d4080809e80131f8c05984390952020c2154007958600740038abb015e2b040158ab90032001c55d80af158200ac55c804b0db20fb41bd400780262b04002801d001a02c455d80ad07e6001c1cf84cf07062504008801d014e21f455f800b157a297402d804f077a0ba4007896f0ce2239447082bb06de1ca4004842d0765004e00e80b100162af404080770b2a0fcc1e34011816202b41288382801b00140058abd157e)) (q (ReplayFast.packedGroup 2 0x2b0c55d81ff03360902002c0051581000600084ae800b000439f4003800a00065618abb003a000400e89d1003a001c0014001800e0002002cb791589000e5628005157e002400183db073e1024538806c8013002455d8001073d0026562800912c62aea004cec3158a2b0428e8e5b1c8a0e0466f8ab907f6) (ReplayFast.packedGroup 0 0x180011581000e0028003157e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a000809000000040000000000004000000085024000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a000809000000040000000000004000000085024000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a000809000000040000000000004000000085024000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 74, 77, 84, 86, 91, 122, 174, 204, 207, 215, 229, 231, 234] 0x4a000809000000040000000000004000000085024000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
