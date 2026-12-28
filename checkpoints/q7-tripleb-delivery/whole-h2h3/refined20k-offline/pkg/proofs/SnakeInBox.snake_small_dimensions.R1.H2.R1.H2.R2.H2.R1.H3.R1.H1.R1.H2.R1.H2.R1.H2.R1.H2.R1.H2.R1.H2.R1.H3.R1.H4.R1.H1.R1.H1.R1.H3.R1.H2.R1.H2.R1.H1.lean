import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x10f1c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12789e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e638c698b3)) (.fork (leaf 0x16228448889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3545a895)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x15222414809)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc6d8623e)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x110a1f)) (.fork (leaf 0x17627c4e89b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ea1d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb6565234)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ec35863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xd5da4246)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61cc31853) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234466851)) (.fork (leaf 0xe21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be2844f89b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ca1b432825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x6704e)) (.fork (leaf 0x1422744d895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1cc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbf57723a)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227448821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232463889)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2644a893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c2344678cd)) (.fork (leaf 0xd219c32829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea39462865)) (.fork (leaf 0x20220438841) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca1b434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x85)) (.fork (leaf 0x1762744d81b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3746689d)) (.fork (leaf 0xea1942a835) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba56d236)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3282d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844f89d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2444788b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xd95ab248)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d63346584b)) (.fork (leaf 0xe619431843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb255d2b8)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0xf61b43582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1941a825)) (.fork (leaf 0x1be27c4d81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13623c45883) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744d81d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc357f23c)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1de1bc35867) (leaf 0x110619430))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x11518f) (leaf 0x144681286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdf5b736c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc217c2d81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16625449883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61d439833) (leaf 0x114621440))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17e2ec4f89b)) (leaf 0x15e2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1341680d)) (.fork (leaf 0x17a2744a81d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da39471865)) (.fork (leaf 0x2022043f841) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x101153) (leaf 0xc8589310)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca19431825) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62744d893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d42a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb8569236)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c69853)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1722d41c835)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15a2744680d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x124898)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d6334658c3)) (.fork (leaf 0xce19431823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea3cc728e3)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a432849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2844f81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x122894)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de3446784f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744d895) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021e43b859) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc157b2f4)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c698c7)) (.fork (leaf 0xe21bc3382f) (leaf 0x134838))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x1c629451883) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4688b1)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdd5b3364)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b234464889)) (.fork (leaf 0x1021842f859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1a233c668cb)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e234467891)) (.fork (leaf 0x1d21c434867) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x121812)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219422825) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x5602c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21dc39837) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbd5732e4)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21b43282d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdb5af24a)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b633c6588b)) (.fork (leaf 0xd619c31823) (leaf 0x12a824))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb4561234)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x106605262))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x620bc1682b)) (.fork (leaf 0x17e27c4781f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2444688b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x123896)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c6384f)) (.fork (leaf 0xee19c31847) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x14620c11803)) (.fork (leaf 0x17a2844e88d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc4d82302)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a224447889) (leaf 0x145683504))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe05b9370)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae324638c3)) (.fork (leaf 0x10c15d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e638c59873)) (.fork (leaf 0x12e25449883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x14227c4e89b)) (leaf 0x3483905a0a814a28842024)))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2544681d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc758730c)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1d432863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13e2744d81b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21d432855) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11b806)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xca13422843) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xd65a5348)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e3346584b)) (.fork (leaf 0xe619c32863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e234466851)) (.fork (leaf 0xf21a432849) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2844f88f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcf597242)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3446788f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x6b056)) (.fork (leaf 0x1422744d81d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc05792f0)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x101147) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844e821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4780f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdcdb2362)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232462889)) (.fork (leaf 0xfe17c2781f) (leaf 0x128820))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744a893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61dc39853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8c5)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c66891)) (.fork (leaf 0xe21a433849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba15422815) (leaf 0xcb58f240)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1a432825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x87)) (.fork (leaf 0x1b627c4d893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ea1d432835) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbc5712e0)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac2682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xba16c2684b)) (.fork (leaf 0x1822844f899) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12581a)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22644a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21d439835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb355f2bc)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61b43584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xde19c17827)) (.fork (leaf 0x13e25c4781f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13a2444688b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1a433827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x11620c05803)) (.fork (leaf 0x1422744a88d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc3d802fe)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3646b897)) (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14224447889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdfdb836e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae33c63847)) (.fork (leaf 0xbe16c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16625c49883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da394568a5)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a433865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3b472865)) (.fork (leaf 0x2022043c871) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x120890)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3346284d)) (.fork (leaf 0xda1a432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e470881)) (.fork (leaf 0x1b62744d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb956b236)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b435865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e23bc758af)) (.fork (leaf 0x19a2b44680d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xd85a9248)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b63346588b)) (.fork (leaf 0xd619431843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb155b2b4)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda19416825)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x11e23445883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd159b244)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19e32c6388f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2402803004003004)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021e434859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e88c)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e440879)) (.fork (leaf 0x1c629c51883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x143856))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdedb624c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e334658c3)) (.fork (leaf 0x1021842e821) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61ec39833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233464851)) (.fork (leaf 0xf21a433829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4d897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcd593242)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ca1a432825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11d80a)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b43282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844e899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x13e23c4580f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdbdb035e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d636c658c3)) (.fork (leaf 0xe619c31823) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13e2744d893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xea1cc32855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb5563234)) (leaf 0x1de2fc5788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xde1ac1782b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2744688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd4da2246)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de37c6784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12222408809)) (.fork (leaf 0x1422744681d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021f43685d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11f88e)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1de1bc3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16224446889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe0dba372)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e324638c3)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e638c69873)) (.fork (leaf 0x1a22c448889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1de1bc2782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be35c4f897)) (leaf 0x1ca2b452825)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x19222424809)) (.fork (leaf 0x17a2744a88d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc758723e)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a32c6284d)) (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0xea1cc2a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb6d66234)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69853)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd5da4346)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e3346588b)) (.fork (leaf 0xd619c32863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1be36c6b8d3)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466891)) (.fork (leaf 0xe21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2844f897) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ca19422825) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e89b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbfd782ee)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc35867) (leaf 0x10de14426))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x20238440861)) (.fork (leaf 0x1822844e821) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1161ef)) (.fork (leaf 0x15e27c4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdcdb224a)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232463889)) (.fork (leaf 0x1be17c2d81f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x13683c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ba354668c5)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a433865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea39452865)) (.fork (leaf 0x20220430841) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xcad8e240)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1a432845) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7)) (.fork (leaf 0x17627c4d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbbd702de)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1b43582d) (leaf 0x133836))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c4e821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e27c4888f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd9dac248)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b633c658c3)) (.fork (leaf 0xe619431823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21d439865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb2d5e2ba)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd259d338)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1bc34867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2744d81d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x116a2b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc357f2fc)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x12223c46889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdfdb824c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 5 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae31c61847)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13625c49883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x17a2d4568a5)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a433865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2744681d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ca38c52865)) (.fork (leaf 0x2022043e841) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x120810)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3446688d)) (.fork (leaf 0xea1b434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023fc70881)) (.fork (leaf 0x1762744d88b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d432855) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b435865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e899) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19a2744680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d636c668cb)) (.fork (leaf 0xe61ac32863) (leaf 0x129822))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13225c4a889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b634c6585b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb0d5a2b2)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7a0d416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1922a444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd0d9a244)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2744d895) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43a839) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e80c)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c440871)) (.fork (leaf 0x16629c51883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12681c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842e851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec39853) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac668cb)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433849) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121892)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca1a432845) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x5702e)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbdd742e6)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce12423843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdbdb024a)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d633c6588b)) (.fork (leaf 0xe619c31843) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb4d62234)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xda1ac1682b)) (.fork (leaf 0x1be27c4781f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xd45a1246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de37c6788f)) (.fork (leaf 0xce18c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d6394718c3)) (.fork (leaf 0x102a03) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11f80e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c63897)) (.fork (leaf 0xde19c2782f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14224446889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe0dba24c)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae33c648c7)) (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e634c59873)) (.fork (leaf 0x13625449883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17a2ec4e89b)) (leaf 0x10f1a5)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13e84c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xc7d8830e)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca19431845) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762744d893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23746689d)) (.fork (leaf 0xf21d432835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ac2582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca15422843) (leaf 0xee1cc1b833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141852))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x124818)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b6334658c3)) (.fork (leaf 0xce19431843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1da3ac728e3)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233448851)) (.fork (leaf 0xf21a432829) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1422741081d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15226444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3446788f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc0d7a2f2)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be3646b8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee1cc33863)) (.fork (leaf 0x16629451883) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c4778b1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232462889)) (.fork (leaf 0x1be17c2781f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xf61cc31833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1be35c678c7)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233c66851)) (.fork (leaf 0xe21a433829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xea1541a815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3b47586b)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xcbd9031e)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1d434865) (leaf 0x12c828))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x4f01e)) (.fork (leaf 0x17627c4d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf21dc39867) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbcd722e2)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0xe21b43284d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x102145) (leaf 0xbe16c2784b)) (.fork (leaf 0x1c22844f899) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac6786f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12589a)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d636c678cb)) (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722844c889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1d439865) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11a804)) (leaf 0x1de2fc578a7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469893)) (.fork (leaf 0x1d61b43582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xee19c1b827)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2444688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x123816)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c6388f)) (.fork (leaf 0xee1a433847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x12620c09803)) (.fork (leaf 0x17a2844e895) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc4581300)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3345688d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16224447889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe05b924c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19231c62889)) (.fork (leaf 0x1be17c2d84f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39833) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17a2ec5a8b3)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xd219c32849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea394628a5)) (.fork (leaf 0x2022043c841) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc9d8c240)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1a432825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1d42a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb9d6c236)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f89d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2444788b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xd619431823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722644b889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61b435863) (leaf 0x131832))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4d88f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13623445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be33c6584f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x640a813024043084)) (.fork (leaf 0x13a26c4681d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc2d7e23c)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3d479873)) (.fork (leaf 0x11318f) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdf5b724c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021842c851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xe618c29833) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1b235c6a8d3)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234466891)) (.fork (leaf 0x1d21e434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4d88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d638c6586b)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de344678c7)) (.fork (leaf 0x1ca1b432845) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11d88a)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1942682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba16c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1101ef)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdc5b124a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1c61cc33863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2744d88b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c6689d)) (.fork (leaf 0xea1cc32835) (leaf 0x139842))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xb5d64234)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xd55a3246)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1322240c809)) (.fork (leaf 0x17a2844e81d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f42e83d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc658523e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12781e)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x390c0c38e4486af27544d5434f9d920d3a1aac4350a490d462158526865b0cb4769434f865a3b4219fc33f14c50d364b68a64869710941a0434990e2219c42943478cd219dc36143438c7a183a1a0ca670ac20be219fc39f159e0e8219ec9d513490cee73c84931cf50ce675e85531d7d0cde4458afd11110cd64288b19109d0cc648e8a72865b3b340ce8ece86532b841f043258f0a1e0c0bb431f918e0c7a191ca570f92190435e431f918a05da0eec1dd14b50c5e448889314e50c3651b8a3914e50c2e4048880860711ac567846c85f3299c10782f885fb29944828b2511fd0bee3d18a5e8297052c53142f98a7e14b217bc8cb02ed0bd64ea82f39042269205ac0b514b90bc62948a6685df0c0c17e816480e7119c2378073091e05e2176ca5b02e613bc0e942eb82e611f2174ca670efe289450541d783ae296a173c895111e05ea172c43505c7158429242d792160b5a170c3f507b60b661c0838302c9052e0a588df05af243c0bd42d594ba1584059825c8593048c092817885732b243c842b7946a289429642b5915622bc0bb42b394ba099c55b82628297298c46d814b11bd0ac61bc837502c907d618381f4855f3bbc77f41ed83da352a156c1ed1a910aae0f68d46855307b46a242a583da350a0d4c1a918c50a8e0d48c60853f06a462f429983523172143c1a918b506b60d68c54850706b46294281835a314213fc1ad189d09f60d68c4c836306c461b427b836230d213cc1b1186509d60d88c3084b706c4617424f8016309a126c1eb17a108d60f58bce846307ac5e6422d83d62f2a111c1b3175d071e0e38b9e83f3071c5ce41cb83962e420f7c1cb171d06be5c081ef035e2dca0fbc1ef16dd07d61f683da83e7046452b41ed9a7e00046a041d383a6296a016ca57022a00b408d41cd930626140bb41c5974e2ea4055c6210156298a0dac62914c906c66158181185906b66248c4b02eb05d452e41a998ae061462c41a78ca2297a07fcc17182a2a9c5f540e797fe03fc600400b801630445ff8c010346002c0e881eb1822039c5e08bd117c6002c0f581b31822039c6098bf717f22fac5ef8bcf03e62efa0d1cbd5154a2f5a073cc0117fe2edc54d8bb8801707d407381eb17a607445e281cd176a071c5d281a9034e06b40d881b50346002c77e8efb1669002e0058b428347068c5a841b5836a2d6a0d8c1b116d106b60d68b78834f069c5c441a9838a2e5a073c1eb03a206cc0e381cb17ce2fa45ea8bd717a22f045e18bb717722ec45cf8b9103da06bc0d48b7116e62db45b080e716bd07b65c08b7b16fa04040f641f583d607440d98bfb17fa2fac0f88be317a22f0c0f9cbaf174e2a545d441f197d62f545508bd683df07bc5ae817d16bd07be0d48b6083db1aac52b41eb978e060c5e441d1836607345d941b383a207ac0d981af03522e0c5c28b7d16e22dcc5b68b6101c62d7a0f5c1cb172507460e38ba0839b07340e581c5172907360e38ba283972e2c0018b8c838f2e640bf8b9a838b069c0d98b86834f06b40d38b76835b06c40d68b66836306d40d88b58836b06d40e28efb1df22cca0e2c00b168106d60d18b4e8367069c0d78b74834f06b40d38b64835b06c40d68b56836306c40d98ef91dee2cc20d9c00b167d06c60d18b4c835f069c0d48b62834f06b40d38b54835b06b40d78ef71dea2cba0d7c00b167906b60d18b4a8353069c5a981a9035a3bcc7788b2a835b002c59c41a983462d1a0d3c1a703523bd47798b2c8353002c59d41a79692068e5298b448017293c59b400980122bc400541a180122bbc005419d80122bb4005418980122bac005418780122b8c005400780122b2c0054005800a2a0c0034185800a2a040034183800a29fc0034003800a29f40034001800229ec0014181800229e4001417f800229dc001417d800229d4001417b94aa2944537417994a6293c536417794a229545354165949e294c534414f93ca002a0a5c817000d05264088006828f1f7c00141458e1a001a095c6ed0005044e3758002822318b4003410f8c1a000a085c6050005041630180068207180400340f98bf6001a07bc5f5000d03c62f9800681d716c400140e78b5e000a071c5ad0005038600385ab0009037e00385a90009037600385a70009032600385a50009031e00385a100090316001859f0001030e001859d00010306001859b000102fe0018599000102f60018597000102ee0018595000102e60048591001502de004858f0015025e004858d00150246004858b0015023e0048589001502362bf8008811715b400440898ad60022043c41d0011021617c800481030bcc002407f85da001203ec2eb000901ee173800480f30abc0004077830e001203ac185000901ce0c1800480e305ec002406f828e0002036c0c9000901ae062800480b3030c002405781820012029c0bf0009014605e8004809f02ec002404781720012020c0b7000900f6044800080770204002403780fa0012019c079000900c603b8004805f01cc002402d80e20012015c06f000900a60188000804f00bc0004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x125469e4275855a09d426b8d2c84eb125469d422d855608b426b8d2a845b125469c41f9855207e426b8d2883f3125469b41f783ee0a7c0698c41050107de6328c6a83df07bc14c827f04ea30fa0f7cc6518d10716116845f038a07e40f781f7092d169e4b48a6483a314fc2aa855103a101c60388a5c880305fc0598400829b06040cb816d02990fee1f88a6314420fea2d2c17f0c26183a0d0c1a11485161e0c0842902aa0532049c17f019a02cc049444d82fe113220ac26d02b2105420243bf89220efa004c009149113ce51d82eb14b90d1e1a38a5685cb0b9453341bd89e6002420585770b0d047e52b8037005e047a0c5c185092205a40f0815b031506ee52c81bb155606f2296c7d3001227644b78a488a53299c2968ae10a51046608c811c8b471e7c52f40cb8306032a2d0c74714b5167e2968a668a4b1494533452f8a5e299a1cdc39b14c5167600087e68b37001440d4581834216022ccc7a114bd165e3ce8a5e8b2b23845314593920e29922c8c8dd14c50aee00082ba8b1f237c531458d830e25da2c5c18102990e7e1cf8a6287470e8c5314421830e10821d0c3a114c516260bf80928b0b05f401a41d983b2296a282c185031506260c4850483ab075452d41c1838229622c1c1bb14b1020e0018082836f06dc52c457f837a29620dfc1bf14b115f60c086ee84c3098452e426384c6297212fc25f14b909961328a5c8af70684521456f941e299a2b6ca0914cd15ae3d18a5e8ad328445334563941a299a2afca0b14cd045e08b8a56822b045452b45278a4e299a2aec6c314ad15660bf860e8aaf1af452b45538d8a295a2a4c6bf14ad144e3d28a5e84f31b0452b42318f3e297a0e5c79b14bd068e0048586809b013452c40d384f2034c60f80ff182a305c61086d3180230145f781cb17aa069c5eb40d38a2608c46008bff034608c45ff851301a6072c5f88bd9045a117c0e281f903de125c0fb8b6b150e2db20d1cbeb17de068c0e540d397aa034c5eb45459c060eac70245418f3a297a0dcc1b914b114e6188831902c914ce06d80d902c9077652d816703c20772295c42f02c9046e08d8a568a43269c58d89a0892f125c5bf42318462302219cc3391d85145619c8ec08a2708c460541c5838a2eaa22fc45f1775140e1218ab1048d140627b84e714e10fee53183fb09fb1fec471435d9b620d746d944f99c06244470244f185620fc41f044e58ec2081c0bd84db800a05e226bcd25035a348a25cccf919aa337225acdb1112e36ca255c3d9153e0f8a254ca67133a282a253c7c90f3512760b9848489370b64298449994ba099412e8485009e0f52034c0690bca295a0edc1db14b50b8e50f8a1914e50a9e4ea83e91341093e168855108cd08d6486890914e5088e45688b103e30b8c53341eb859a123c23541d1941a22b453141b394ba09ac13241b189ea064426441ad94be06b415387cd14b506b63e88a5683530eb44888a6281fb05f42d940e7891a0c0a005c499093606a40d681c7188e06c411a8223001606cc0e881eb184e30546148bd503e2039c5eb8c170cc22ea2073cbaf1786039c5eb8bd5182e30545db8bb901fa1a7452b40e797a22efc5e78be517ee039c606422384462f7c12780ff17e508d612780ff046a2fdc607800b1851126e6328c6e89333204639427b98ca31b20e3c27b093208c460781c7046a2fe224ccc25046230245ff8c011846305c5548c148463071c5fa8bf303e2072e0d78bda838f06bc1118be0835f08c424c849b038e072c24b81ae893707145d6449988be2ef224bc49714ae2dec2f28b7c892f2dec0348b7c892b34c40038d32891335ac0028d6c882735e44128d7a869b0d3452b8e37082638e21a6ce37069a38e223dce93137e3a5219cc3391d7e150475e43398672299a23ccedf03423b82126cee700123ba211ac22317ca093422f81d11781088e11a8479038a088a23cc45f177d11de5328d5d101a357a12ec25d14b9118e211807288c3296c0f2805b03ad117e5db80b51771116e60a8c170dc21b7c0bd4459885a0b1c238445380020c1416282ba889f269c58e89a2889b22ec30b860e888f39e424c8e7a820b296c3a38145020a05ea222ca6308862c84470444391b2298a0a2ca5b077a05143a3444194ce28245908a0e84cf099c52e441f92f625f40bb441d94ae1b04088841b8d9a05ea20cc20b041a059220bc28d14b1105654b8244881f29640c88a5902b207840df440584da0564123440381f6012c52c4401841a024a1f4c835107605da034c5e700d2296a1ebc4d1085a119a1eac48f092205e21e9c443088205921e5ca6311be2c54470411194ae1b0408886bc8793236c53143c78a7a10ac298407184ba098c03883c584de05e21e1c9b51052268a1e0c241152209121dfc15b06050ef63a28a5a877312440ad846a876f12440ad846c876b121c55a848085ef233417b40398072296219ccebd1d7e0ce45138a628757248448d817a874b20a44c189a2873b1f243cf43998aa20e6a1c9cab303b10e464808a64871f327c65a438d99d209cc675438b92c624c208ec11d14ad0e264718a62870f10ac17c437d8a8e09121b5ca5b03ba2ad40eb4367862e214a1b1cea703123aa21b0c11f14ad0d7e0bd87f511c5046652b8a99023106d61ee8adf07b102d605a81b514ad0d6e6ea8de886b3)) (q (ReplayFast.packedGroup 6 0xfc2c2471b8d9e1b4453945d594c61ff430f83c887132bfc1c4441d94ae05ec2ea841c8e33296c4ea85e102911c5e27784c88df326d437c471593aa296a389c9b903411c46163870e8e1327542f088808d8f05dc38486c68e1f0b7c15d407780ee05e2386c5610a6102560578094801328e4004470b816a0972383c33b1cfd152e05386f483df39b473e41af8a96160207fc1af01fe07ba22ec45d09091c166c78da483d332640f48c9a8e0729640bc8635008a160a35ac8950d691c0661d816118711b1e0e686c68dff159c2b085628903120456884848dfb397c73646f9937e1bbc52c46f799321d8464d46f582be08fa379c53f0a611bc64c186ec8ddf057c236400993a20022376c7ef0b391bae27f8a5a84ef097c242848d07aa122c13b8a708b27299443c89cf046a164a374c315061e0592373c0b101951b964428b17110d1b8e2ea88848dc300dc07d46dd99321d7464d46db80b6075236cce6b067617f47388e7f0d791b5e6a682d31a9d1b566a687fd1a9d1aee24686ba8d9b15f40bb46c782ee1bcc2be46c59bf6384204ac0950b111b0e2068a568cb3019432c46c185ce05ec403888a835306a40bc46bf9d3a13fc74f46bd8c0a117c19685c504f60d3c15146bb891629c235cc3df15ae0f6a35bccc719b91ad635a8b170bae275444346b58bae275444246b38c32156230ec48b09d2121230ac6150ab10d7e531814b05ae18741af46b185ae05ec3fa85948abb295c36586250ab91abe53187fb14660f22356c6270ab11aae06a80d702c91aa61308ab304c51a9e07e81768d47086410b86288d43272c4d789a88b0729642c18aad03811a7e2de80fc882f105c2cc469d832605920a4c881110a0524082469b94c615440af839b047e0b1c20c46978852109c0b2469382ca1064340443f930e10fc533468782a605bc2c5468182a606342c5467593aa2682337c19114b114ae0d68598872729640f280490375075e52d839303ad10b6216852a8cd70a5414e8a708cd3057c26f82d1049e2b94232466385860aea32cc03f01ae063c2c2465582b606fa328c219042e0592321c1ad039518f60b6858a8c7710f421d81648c73296426f815f0c6f06dc55c81b88c6b07840f281788c67029c1cd46318a7a14c2317ca59009207942bf462d94ce28844bc855e8c57194c2ac462986360c740b2462192fe26040bb461392fe1846404859c8c1f375c6f0460d9cba39ba154ce531c5e0aa2305ce091c3518266ee8df88c0f37746f945cd9b6e37322dfc1f91b4116ee6c58da0892b362c6d34477892a11da2dcccef1a0516de6778d0888f711ec66c45b5998633622d9ccc319bd0bbe1778cb484b7096c64845b198ee32422d7c25b191516b663b8c8a89af12242df8e0a8913104c2dd8df48827104c2dc8dde88270a942db8dce854b09fc26b8db884ff07e42448da283f3104c0fc827f054a3552209c4131b1907e62d581f90b6a346a2d5c5a90b6634122d4c4e50b6233c2272c47b0b5e336a23dc47b0b5a331223dc2ef0b5632da177c2870b523282143c25b050e323212dc27d04b631e201ac00f001a05f403182ef006911e63ae81ff09c90d8e52f87c90cae1e6a1a1c8c70c2a05fc3c08627068506be0d785cc83df06bc60281ef08f6307213ec1af04fa11e4603433986c60ce22e0c5c10671171e1b185c68c0b17042e346039cee3a12300ce751d0917fe73b8e828bfb39d474145fb9cb239a22fcce591ccd17de71382ac8beb380470b45f39bfe385a2f8ce011c2917be6ff8e148bdb37546f545eb9b5a370a2f4cdaf1b85179e6d78dc48bcb0a7c6cb41ed9a1e07b22f1cd1103d917766728cfa8ba7339c67e45d1997a333a005c00b1959173e0058caa8b9b301413e41af8b9a06bc5ee45cd97b22fc2126ced704990a8e76a824c85073b5c76d427b9daa3b6a069c0d3192907de0698c928017034c0058c96838f07dc63d40d38b9a09ec151828301a6071c62245cd83ee31fa2e4c1f718f9093676c824c865b3b2c19643399d760ce22e3ceb90671145675b85148b8b3ad428a43639d220d8a2e0ce8f06c5125e746849688bf3a2c24b43599d12117a156ce3505590aae71982aa869b38c41ac834d1c790d661ac8e488b7f37c42ddcddb0b73372c2dbcdb509af367c244c4131b110a7e6ad829e8533356414c42819aae0a0223bcd5304fd104e15284130912354423b8d60891312246b74413882635f20f6cd2103d909d668f8274845b347411644959a3207e2152c5b5054a125468b84d71a4d125624a8d348b6b34042d9cced0b63335c2d7ccc10b5b32cc2d5cc9d0b533224143c25b18e909f660d81ee84b711ec2d4828704fa30f460c825a8b533194633447b980611e65ec8bec838b2db40e242af96d60712126c2af049a11e4772424d849a3bb2157c2af08f611e4771447b849a3baa1b1c3631d4a11ec74d436386c63aba24bc4971d4611ec74c449786c63ab222fc45f1d4211ec74b445f86c63aaa156c2ad069a3902156c3591c990aae155834d1c7d0aae1ac8e4a85530aa41a68e3a85530d64723429f853e0aa423b8d68855312246bb429f8826361214cc299053e11dc6b3429f891235d214cc4131b050a06140829908ee359214cc4891ae50a062098d8084ff09fc14084771ac50a062448d7084ff104c6bf41ed83da09fc26b8d2e84ff) (q (ReplayFast.packedGroup 6 0x299a32bca5b0322074a329c6530cae05da43ac1e703c629c2439c979064a284a40cc6170ab120460bc83c5014a014e02988111032032a438cc730b6229646518ca503d232142d6486d881a1ba40da486b902a21a67068e0f09f237bc3034331922a0cc2406c80d14c9219e4648a6490cb091454b82468743298c1d08a970745174e2e98cd519c1218e49c88b51261218632986570399217e0d385968c8b295c5ff864501fd215e2ed86e48bf736c44528db284ef09dc52e45f988d606fc0dc803307a90ab615685fa85030ab42fc422d845a0a020fbc1f7194d1e360698ca88bf71e342fd434d8f1a399214fc34d1c12388214cc2990daa0a7c6cc4843853236523c7c2991b250d361a6878e85573894155483d8ace2972375c9db0dd50a361468a589017004c41e47698186202a0a1c0c102851d8e32087628e230c3c1ba87108c67298c2a886328a27297c3e485128cab195452c471f819e1c7a3a9c1970ea51bc621387108d9f20a4378462b8c821f1c36782788c27231430946198ef218643154687831a1a1a24ec56109390c4618888428e3b20bc3b4449f80c21c72223ce791cf6111c24f47578eae298a004c965001116c62e485b08237295c058811a90a728942b1484f886e10e40b248498ef6157a2e1c5c310ad211e5108a66908b08f40af8a58908710dc38748419c460aaa174ca67130a0ba241fc5e1077920f631d870e907325e45108568906722b453348318df615f23b4c5d90ed10476031811c886310c42198164905b10341f245f78bee17e238ec0cf031e1c72413c28705de0e3c0f48c8487630ec453284f914c5206e52b811b151a0d8240cc041009e090a40bce0d102b1e3c70f834c8d53007c00b8a5d078a02c4354413182621b4c52b48138d522972408c05900da090a029c05300d6090a373c01f003a005c1e286e68763380c1d88e04901f305c60a81310e96295a20dc41b0d91202e20f87f30b3920166d88add1b65182e30582a8838329640e08a89037d200e1f68a629003297c0e58b070ad51ace248816b0901050e15a86b2827f1aec09f814307a91ffe11f805704891ff666e8cf28ff3154405382488fef01140f281c28dcf0b2437343c584da0f123f6c3770a8614c23f5c47d00fe12123f4c9cd13a608d23f3ca670ac2083c29447e5917a23040bb44638aa20b3c23147e385860cba24fc49f14e11f86100820514e1033606680cf02c91f7e7088e7f1c4639c415587dd8f1a398a3edc61b02f51f66277847c8faf13bc24247d5805e05e23e9c115153a045a3e8c6170fe605da3e6c05d02311f0e3d8861f0d211efe3bd8a2514251e963d28a5a8f7b02d430a47b994ba099454c826083b3296c0ec8a8b03b51ede0a987b5851208fa148c291047d1ebe019802b03b11eae03e81788f4b016c3d1c29b03a51e8601b80310afd011e0f9804702291e7e25a8dba8d9715842b3856e8d73295c08d8119016201741ea420787e20dec35c41ff9932326c0ff820702f1106e365841a8f3b178413c4127824e04a4538435194ce14f41a8479b899e093a3ccc06b00a608f23cbc53f0e191e564a3895114e51cbe5318a250ba91b6616985cf0b390e2653183890b211afe52f864f0a81144e3208512838f1c046438a5b14b231cc0f481c7191e328a157c2af0db11af615786bc8b830abc2e045f78e5e17da154c6bf0e5e0aa21acc2af06b10d36397834c8b931c042e444778daa11da0fcc7010daa07140fc8da685031b5414045a98e0207142d48d0885331b5414c45e58daa17920fbc70103ed1e4e38081c684b70714380825a81a71c040694413838a1b5438084131be509fe38086d5038a09fa2dfc1c50e021b542df447b8e02071423d44e58e0207142724489838a1b543808488854b071438086d5054a37322d7c1c50e0216ba2d5c701038a16aa3c8c1c50e0216a468142ef8e02071417742878e020714143427d8e02071413e40ff8e02071407f45d180161742302c2af0c090ce615783388b8f0abc2e34497855e125a22fc2af08bd17ee35f85fa8bf31afc2fc42ab8e5e0aaa156c72f1c520ab23c7c6bf1ca91e3635f8e568f17191c32581768af725442bd42d38ffa0b4c53144eb8aca13ac20882a10aee068a3c4c6470c9607323c3c1710b151dd625b89bf13491d8e3d887628ee7297c1b187c902ee194c0e5477182f20f5416784688edf06e401981be894f129c52f476d82f20f5416684688ed705cc132475594c605dc3aa87ef07911da631f869e8ecf0e3467b4765935a26cc53947638f921e9a3abc5911626163a3aac8b9117605da3a9c4ef02de074a3a8ca5701a2046a3a7ca5900960a2431c474d835a297410782b2860b0c1418481648e97305c3698c148c8b2f543228bd68e93257449847478ffa0e5c05583c88153029c05483c88e8b028413782468e7705cc0ed454b8aa2152a399ca5f046215ac32b83248e630d746d2872d9b0e363a395c32d0b8a0d3c39645cf903a208c0bb400b8e02173c3988c850dae1cac005473183ee002a36bc1e918e11afe727843f1ca10abe74f86bf0e2907160e285cb055d1b5636a86d714c51cbe71689531c551cb676e824c8e57071c06946b18d62298a394c4ed09911c9e276847c8e4b296401f84d10e47057c0dc44ff89fe13bc4d2465583c21952390c4ff09de26a238fc0630e3b) (ReplayFast.packedGroup 6 0x33ca38fc6eb12f21482322c64504fa1c7c5f54141828204fa14ac1cd0a4106ce52e829503651ac6685827487e715c41f986b0924f057c49349c1994625ba4dec9a5164e26824d3c41f134d26ee2128946936f11e464d49b19b7625ca1b6c36d116d26a62d6838e842b084c10a8164933b37846fb499b9586097a35ecdbf0bde25b42fb8de50bfa37ec35e499584822aac1214993871e3322461c8c3134922861c785b48bf736c46d985fb114229ca4c8c359128314541a74261928209824c7cdbb12e6378221cca2108711f7e3d888e28d7b1f7c35e498d841e29724c5c043037126266fb8816930f288450949819a0e08b2124c3c5049104ee09d8a7092ff153453846b185161ac24bbc53f02be137c21884668b5716ac23b497589be251a4afc65302ee176c07e463d842e18f249ac939105624c2497c65311a124560bb86198c4e1862468c7c9094e2c3c118488b87f21602443c5bb0b991f4e3e98a569093299c512884886a3299c1bb835090a302c40bc482782ae162a3f9ca5f11fe23aa34ac2110b2d03e607c86948ec31904327895e8ebb177c07e471992a624f41ee46118fe61842357c4970e5515a630f86ae8acf252c3fd88508abb26d441089aa8aaf22a42ae44398ff60f22089c75d0ec205ea081ca570206044c468415382a610e220ec5670ac215a2087ca570f92107203ac28d00e9040e52b896714b617842ab810f07d21c6207bc0f702061682282c16b0a091e364cf855e8f03057c26b471994b617844b381110e311d564a5875480ab1dfc3c08754807300e402a45bf8b7e1732326c82b0c991a3e07b868e8e03221c57d888a8dab176c34f45c58b8a0d3a26bc5551442119a1bdc28d0b2d0aa64978915104d07161bd8915125e1e3415486d5038a1c0426b8e1a855f24d415746bd926a1af22e6c37b0b9907e649789150f1a07e22d4c915125e16a22f6c37b0bd90d6e1bd835a84b7245412d441386f62454497878d082509fe48a892f04fd16fe48a892f0b7d11ee48a892f08f5139648a892f09c912261bd892f122a1e3424445af922a16ba2d5c915125e16aa3c8c915125e1e42177c915125e0bba143c915050d03fe48a80fe871f24bc1c745d1925e1742005c92f001632f4668432d926a0cb21a7c935069d25ce1bd8dd092e324bc65d496f925e32e24b6c37b1ba525ae2aa853f0abd25a614281e3037d0d5e4da897910420d5a357c94b0d5d157641b855c92cb0b9c372405580aa1612297ca670a5e2b1c293495f94ae10341ec495987b62a8c1f148798bae21e201ac1650a66010c01a49558162045a4a8c1550b15253602180db0069252602188d2928f057c29f8466825b0a5c096811a8e13259c384416382c6162a4a1c53307b1157649e864f0e91107652b864112ce157420e42a5925e0dec48a827f0b9a2014152472b926a171c3954159871a334a03aca5902b2070403a8244800f001c53845b78b6e08b24a0c175077924ee5338a23109124de4da8979134523260af88c8900b366c40249359d8a20f4763437b9b8e0dec6e38a65116237221bdca6306f6372225ccce3097124ce52b83d5008e102420886ba8d331a5457a86988d87069c32086c3036918f60aa863c925f32bc1088cb08ecf297466a8ce10ecd08461088a5c88d711bc558846a925b0f1428148dd9cda383446e49298fba39c234ec1950d39105620a8928925716e423b4929878a05e40528246924f14fc122474582be1d12492c42b0a7e1bba3a2c2890e890f7e1f08adb07bd248e4568a649243103406883dc923b103406883e09007219c45f88ad10060f8248dc1570299246648a8a5717fe1d2c1434267878a099a13ec27d122b2f540d38bd69227332466e87da921717844b3888c920f1e3c6d4444394c6252c30f844286a314f42158351158e14ba377c4d10ddd2416414882f02ed240e0af887a920302ac11f48ff8eee1de40bb48fd82ba090213ec27d01fe1d2c60047d194c60e243e883ca91f7065c0cc82d8880f101c1f583dc91f306540c982d891e70b340f58ab108dd19362ef864c91df05e416780728c9b193434f48eb94be1ec42a048e394be1dec2a048e1845a33cc68348df80ea05e246ec8151cbd235e46b856c80b30e6c02c83a291b705c42c3422d8f1a08b223bc78d08ed09d63c682748bc71e342f141ed8f1a07b213fc78d04fd16fe3c685be854b1e3415248d98aa2057c232c46515ca119a46bcb110ad123564ea89aa91a7036c030858484a3095c128850291a3296c2f083bc919f25f441848cd82ba124423648cb89f237ba464c551047d230e4df8989087e119a460c5d9110522f652d85e10f9205123edc38d19e51ac629d85808193032406f86b08297298c3ed814a8dcf028437348b784e209ac5384015802a004416c48b58dd60baa311c0b11035169631185a491672974136816b0f71229e3d487c50ad522964d789cd1355228e3bf878102ed227e72f81ee895b1bac25689a6913b13ec175489b8aaa14f42b7478d9a2a0a3468940d38f1a034c44c8c8e81a7034c65348999932326c6438ac11909220e325869e90ff190452b45078aaa141c2b74439841610e43c3487b814e0a2411f877d958608f216dc3eb14e10aee16d82ba86ab1dec3be8a5d14ce15841bb857906a90bae2b082ea90f3273c44c888290ef065438f4387870e)))) (q (q (ReplayFast.packedGroup 6 0x1e0c1bd47238e462962392ca5905121c920ebc1e500be075a389c7bb14361c4a2d9c4dd035d13961898142871f32fc52e8cd5071a104a116ce6b1cc239b4740891482b309f42e48c8f138216b41c785b3197e139411681590b6d02fe48280bf02ed2a1e0f7849685e315841784a2b87aa0b74243415d82ba124423444a594ce288425244cd903e28aa147ca5100a50a0e2668573051e0a0a542ce5f1cfe24523dac15f0f691296310855e8783055c1e044a189421294093436790420d9a541ca4b14ad2a06192855e94ff0d6c2f740af815e204a53ec19114f718d40ef4a7990ee05921afca2506bd149e10a852692ab060c1ea4053878a014c0bc413794ae255409b491b8416246a2a4c5531612152253bc1650832246a3ebc1730fad294e529816500ca0bb253ac78b0b2d214e533877b10a529be040807b14dd20e641c8a66853b026c12341bd8aca0a740de4a6f82e6120a536c33b1cf929ae14d82ec922b1cac24b81ef9cd60cec0f742b5856a2452529c19914a51a1e52e829b14c1084e1098686884304a42104a6982d21f5a029c0a100a5298652e8561104f05cc12e476b94ba15843b547fd998e1ff44c04197832e084c0b788268c47295c091862294ab05a4248848094a309b45284943881a250a529c19702c929460ae83c0949f28cc37d88310c3e1ec40ba82b904c9293652b81230235292e2cb8b090ad529263d8864f0b2d291e6798274948b062c0bc4a43887e26824bac78f12e9276632589d8826f04dc0bc4a4194062682221cb1f088528fe6df85ec947b1fec4a348c391862682443cd9b096a221a1f5c3eb0d7528ee4a585bd0669052e51d814a8ebf0b5c3af823494771fd41c4472385121c8a51ac78b11d5222e268815f0aa211c2141c54d11150936141824c9463196c4b0452584221dec29247ed841e1fb209cc139182d279602589e4945f177c441438b8cb60e2a4f4ce0d055520b6068882c92df210c6d4461b9c1e0aaa049c2190125175e303829e8b2b0b9c36085d70dc914ee29d896e8547186c2ca41538326054a13dc27b05451afe52f877b0f621afa3adc6170791043e52b88bd021d03de07b817a8eb31d643ad8a7293b3252c2de87c292031554480461192f618424e1c7b10a2526de07f85ac92eb36a44b8cdbf115511e66f6860688370b640f840059932326c36e81ff180211e400285e112ce189432087c9083525be29a812691470aac156470b89761c2a435cd8712d9215e304886a8b6732fc66385b3138513fe40486ce825720843758521130626140e6812b09fe215a1decdfd1c2104ae52d87c90e12178440483bd0256228a101cc990406326a4b6c495136212d21a7ce7d069d25a6212853f0fcd1c7e3bd878911d51c2e38f842514b214fc4f0847508e6297c37589c7105e20a4290898d0a520a5419288010f1211340d6870a927b29742b0820f0fce08cc3dc465d8cba28aa3c8ccbf09ca24ac0ac87908e3f1bac290843f0e3e297429f87e6925f29744a4816505ab086416a43718a861f9a1b6c8b706e20db2038c01f016201c216aca5d05360b52063c0dd018e052a468c42512e91b564db8c98822732640898c9a865324f419445e3904618fc36a42998bc60a620f6c1ed053117962f185e4865b07b42f24283865a0a0a13dc32d04f517b64b685ec917325b46f348ab92da37920fbc1f712e1034e069897084eb343413a487d994a25ba2c9c9d910fa164a451c92f14bd1d860d3876080ab2c4402a46c791461b1a405c2110b2d100e14684028ed327a452f44398872298a361c8d114bd184645586108287193c36140e192d22962064c0e1019102fe05f8768817702ec0a146d98022202a231c01f0036118a31ec0c3018a1b6229bc4230322134438b4433886618f2270c5710a6d0fce27083f28ad315a453144ad937e12b2388c4270e211d4e3a98a5a8d9f22e4367462b8c56295a4ffc9ff14b9244e4898a5c8b73011409281e500b6020a23bc5b908ed28b652d8a5712ce178448588bd02220b9a515c9390e9128a652b81270ea11f3652b81250f99289e0598164943b026c04945278a7e149a507ce111bda37ea090c0b3024125261848948941b027c2004a0b831e28260c681648f231e4423b4949831e2522503c1ad1001255652b813112a908ae52e820f0456099238cc383140d0fde12e804f04c90ca61fb83290e31281e16c84310c79280667985b6825b04b452b49ff99aa244a1b6c36d078916a66f68df6845b16a411649fd8a7e10c4293496192c224d24f7c09b0deb14fc37a490f886214ba2cac90f0b29212e1c785b28b7311ec1c685b889ff20844af884b09fd27b652c844b08aa27ae0df8a850afd071e0e3896e90e321c44b749739b7a25ca4f4c64111a1279e53381cd10910abe3ee82ae93cb0fd419742a594b6321c0f482a493c7300407f47c193721f042bd4515982e04dc60a434f86720d64196851505060d3c12649e188de2ab423449df8f8e166229bc4dd0a6e0fe4149858093bb012c26f83f5060a0cba09dc7b10f16165a09ccc15027204ea4edc81902ed221618b888493af289453346918d2211da31ec18d0c79273e14d81148fb71f6c52e49cd869a39c2348c8a10b7103e607c8690935331cc52c8a5b190e07a44d4479f92e61e7a4e4cda51361271e4de89a5137e26ea4e1ca5d071a) (q (ReplayFast.packedGroup 6 0xcfc0d485770a6e0ecc0d1405787de0f9c43a404180ae010412f405180da014412f41a987de0f9c35d40a389a2298c1f880a3067e0e9c43a8293035d067616789e081cf3a1c52d81910ef605cc27781db035a2002045c8c514ba296c0b98075104222b45318e870116254c52c819101ce25e44da855d0dd60d2419281c1115a298c59288c514ba01d40458a5901ce25e44a989b5104215741a48325139627443898e8714b606441f383ef02e6219c0d48b070f5a190c17681ab033a285443a856f0d9615dc21a87ec835701a418b8a7306ce255c33c888911d216320d4ca5b14ba06440d482ed0386079c52e815309d601842cb8875116e069c2ad8a0d04be099431480b1086e06aa0e1ca4b14ad070650381da83572b0431a40e787ce0fbc52d81731d0e1544268815f01ce07940f188d908c629dc5648395078a13ac42289951505039e743815f09a2154452d819109de108c07381db0dde122c335408b811629620a0c55b04bd022e52e8a5b02e605044628a5d14b60a340d48e87032222fc43381c101162af42f1806914ae074c25e84bb12b1022e0d58e8709a222b4531855115560a2c1468191118a297445f8867063e0c940c089151496069c52b83df141a234c54582c708b2022c1d041419d0e29744568a630aa2057c083815f09a2296c0c8817309de05040c5810083833a1c52d819103b612f425d8536835306b414d873314ad062e136818a8283296c0f287af038504360af85510efa2322083c26f15890406211817907aa0b3c44540858af215843f6407d9c0a0ec40d440758202295c462807514b6297c32084a70e3a0c9203ac8c5115a219c592810114ae041c0868979038205f453182d11d0e133c18383ed14ba297c04282110ef615441d0839b00b202ac04f842d110e198c03e8141037601d20a0ca5f02821cca042ca5f14c60b44267866f1136292c1cd83a300b22964544828d009219540bc815f013e021422c8886838322b4083810114ba2c9443388c51d0e25e452b830714c60fb453182d11d0e133c52f83251136292c337839b0746016452c8a89051a027c0248043110e103c21687ab0cc506ee0c88a58828318fc55e86a50d3101d603a8a78821b298c16883ed0c65041e52f88c5115a298c1688e87099e040452b88bf07da219c32081410aa21304261839b03ea027c216817d004a0c945448596820322fc743830710ce22b453183ed12b213040a088bf1d0e0c1c43388ad14c60fb44ac84c505a215441cd8107044e086c1ab810d0202200a083c8bf115a298c1f6855110ce0b4402c839b07423a1c1838959098a12cc2608107043e11c40428077038105065318e870f36057c52c40778ede01da083c8c7118a22fc743830710ce22b453183ed12b2297c26284b3098215cc2bb8a5d020e3a1c52f84c5096613042b98577060e298c1f68a5d02820db415981810a66296416186630fc601241d0807d0789050674384c51d0e0d5c080410790062834083836d05663a1c1838a6307da0604136826f14c62964473832f03760b2c3ea8140820f041c0a048e794c6010c0248165078a0b0c331807d07410ace0bb814100d22af20a0ce8706ae29ac52d410194ba296c14d8a6b02020aca086c1411d0d041e08681070565050652e8a5b053629ac08382b2827f298c1688632827b04fc0a0813d07a9166e473859a959f295c2068067008d0d26325869f0b7a0d22565c1810ea605dc3c580690d3d2b2621186bb060506be2b981ae8b0315cc2c04ac78c52059421b8ac092cb27544b24241814a0902562c0a504792b0615f82ba90ab2bd442a4abf9d0e14dc52c4abd905e220a55dc2c708d128c64548a308367297410781b29573297c3d888ff149509a6036805104d12ad60ed802f03a52ace1188b0f0395247652c828902be1c8c55c81b683ab2ae40ea426787e2247204ec26714b9024e04e8092956318ec557c2dd11392ab66fe85f50bee17f4302824d0b8a117c73f8e710fba21042d48e12955315542a1856e954f0a6c52e491f936a268a48bca5f0c8223aa209c917123e29ca116ce6b069a39c411641c58826182c0e284f91bb128ae5158178857b0af415d407382f20b340394a6d93fe2602306c9410c1a29b41ac4a6982f20f545344aa59c1e2052551c29b0c450dce018802b022d0dbe146809f0d3a1dba1b6c26d04de0db41b7837302f12a8652d863502f205a40ec4a9f80d2220253cc39302f114e629c8a7882cf07840b381da83af296c0c884f503ad218e3e287cb04690f5e0af83d68b67207c43142f185e2299a1ffc3ff0b65021e1cf808701952a7614682110b2d27ae52c84d102be18d40c889ea9537295c0b2853300c6011a282c3d502f20f14282495f87d2257a4ffc27d0b92323c4e089fe8e57117c395440182be064c0ca8abb0562154454d819503260ac41cb82c708021a7254dc46707ae10b42998a0c880314cc200482d87e220b254bc7790ab12a5652c81e5008a160a057ca5d08320f1405745c3912a170a4e7ca570166273a4f5c9eb14b12a4e07480ed03712a3e04d87b4951b10641224a8b8822102443a48d382ca18a44694a7788460f543774887885a29da1b4cd87110d06261b4818883ff07fc52c426594ba059420c817104c921163d88551014a0a344224a8994b20a340af81b8932b08443bd8994922b) (ReplayFast.packedGroup 6 0xa6c03081dc8c6f299c29e842505e118662b084250d6518462e786ec8bbf266c12e45d9902a11e623c8e0e8b6708443bd84c08b3720d4308457d915a25e44c3456f884a06760bc83d50339157e1698a3c8a9707342ed8abc8a930ddc416452792c616ca27ac4d1077d133652d84ef0e75131e42a885889830a242a544bd83221c5a120c55104810aa61548a5889772334566815c8927208c34f41d18a7e0744533448782ee1764353412b8256297a238c0d30f2631ca22cc777149d01963a08064815f004c05741378da604da0a5ca631296052a217ca5314b5103e49e8a6687ff22bc32e43e7841e1e5a0d1c1a314ad021621a808485df0bbc4ff43df85de29b21edc52714cd0f1e4fe8a66876728d452f43a3915225821d0c77b0ec50e6e5358a5a872b2a8c52b437f915213321b8ca4914bd065e21e81968693270c52f42a38546298a19fc71f14bd031e06f80c6865f0dc4533432394ce15bc592855e86332acc52f43039422299a049c37f01250a4e14983fe859710bc48d42bf8a92295a159c3150cb10abe5258a5e84cf083450e4227863221da10fca1f0f81086e4b48a6683ef22bc30c407d80fa380a0fac01b002e07fa0f3ca5f0ef61ec452541e3884a12720edc1ad04b9070e72d82ae80ef11b403b81be838323241b78810835f229c52f41ab92f2247a098c15f026106064bc893a8263137c127411f8c6e2962087c1850a89039e5408a668147076c55a88de8083010452c408d94be1f241928800810f297c3bd88ea808f1544023407594be1dec51a4047858e0f5a020c0a3017a010446288ad10ce2c9452e8181130a01d4043877f1002297c46288ad10ce2c9452e8041014602f40c0898500ea021c02381a70fe5011e02080a31d0e2314463898513aa15742118821135626fc05e88ad10ce2c9452e818100ea021c08780e7035a1b1c3bf8a63008e0c4c26386290dca02cc034873506c204542be85a702c2165418187a112a9011e02087c50012028c4568a631d0e27544c288c5118e20844d589bf0aba108c1df8b2510ce22fc52e80bd030201d4043877f1136229408780e7035a1b1c27581ab0166011c0d6802d023e103420486e500d21cd41b0857d026600c40b08ac9036e15cc0468958808f23bc0c180990b1208642b78a1905c61e544ab8595081a206c023813100d21634474888c8357010405188ad14c63a1c4ea8985118a231c41089ab137e157421183bf164a219c52e80bd030201d4043877f1136039c0d681ab02c21b3439a86e50de2068c34e8165007223ba0d5c04101463a1c46288c7130a27542ae8423115a298c592886714ba02f40c08075010e1dfc44d8821135626fc363830308ce124c16982c70d3a059401c83d50306068c35a859502f62c5c2cd41a3881a2a6a043ce8709d620844ea8a6314be0d5c19289ab155226fc0af88d908c60b1c2998a0d0c521a740b2803914ee0f140588107014a0a141458ac9074e021a0b3ce7d1d621aba087c0a3008229744568a63164a043c3e58a5e821f1dfc4c28e87021e224444982e30f8a297a087c56f0af210ac2b087ec81cf1f2452f40758082295c2f0896700ea23dc1918a5e80eb295c020882113aa01d4485888f021e297a051c041118a231c0bb85df157a297a045c487156e120a03ace870322010452e88ad14c6231c5928867118a297c03a81a701161f2439c873f14ae2af406d80d9063e073419286cd0fe606042a0816102ca18a41468aa9020e10dc5608635037e12cc55f408b94be20043c18325120a28ba03aca5f118a231c020807514be2314463804114ba22fc4568a6310ce27dc4f88801035a1f2439c873f157a0c7c366818102c20d5c41088d5137e295c2aa8e870322108c275830308ce0b1c50680e10c52221c46981a907b600e40118573126501d603a804114ba22b453188c7164a219c4628e870e7e2af40e683250ade15e42b085370d460f1a03ac8010f060c944828a2e80cb1f1439f888480131f2c00440598626099a020ce8714b6296402084f514ba016452b829b00ce05cc32b405994be01643bd87b1149501664628a5f0c82016432183250bc5016652f8a5914ba23140208059064a2af40348a5b1d0e13d4032406d813e083411f4059915a298c52f8a5914ba296c743804109ea06440b381d700da029404f817900b20192036ca630c820dec086406594b63a1c0b9865680b3297c743804114b622b4531886700d2019455e831f0302059415f83108083297c5928075117e22b44638867118a022c52c877b14ba296c0b98d871d0e039c020877b035a2002020c04114ba3a1c52d819105da01a4531889b157a0732020c04112f2288c2b78579086a1c343518536808312d44108d9b1c32298c52d81e51d0e13440f0842311de396c52e819105da01a40f18c8703d207dc66a80410aca156c0518beb15962af413e8871199a1d9c02b8059058e068c5318a5b0aca156c02b85730a6e18a404c81ab067e01b467441ab9bb2321c52d81e903ee002c2ee85e50bd60d6c6398793191e270473583b1067615942ad85611bda3ac42f785f70bfa028c5f5827d1352244c13a878f1b5236fc4558dfb1c2221043ee8e711cfe1abc0f78e5f102a38346fb8de1136236946c78cff1301068e43a83a7067e02640b280611572295a020c42309de298c24280510082))) (q (ReplayFast.packedGroup 6 0x6060c08a6682df06340b745a5915e16922ddc0d90b751a3e46b8a668033006452d439980220e620b6c20b02d900e606d80388223208c51740f7822203da33fc81f0e9119163208c0083db11c40e3864519fe07b433f86b08d0f174c343468d904219d2345c6b103d91a1e39a81ec8cff33343b3467194ba33541c685dc8827104c52d465581fe17222d5ca5d19aa0e342d54645801633342e942c9859203ea09fca6306ee04fa312c423087918364568a648b870a34157416f82de161a2ddc379141914ee52b840d0a7503c6078868e8b1f27e4400458189a21a74264454f841e29422a4c3f5060e0f7228dc3e10a360f7229dca5700ce273a10ac013001a085454744db901e145426d845a8a6b396c72f870708be0ce4306824c8a4f1824434451f8d3a1952255c8b50e29075652d84fb02e60fbc14d806703a9124e52d829b0db511e632d8526838737b45328e5b1bc637dc709828103860aac16084f91c190b066ec860908f1027e29f8a59128e057c16382150ffe08fc03b809f14110aee211831b05820aea0ecca5b10ea06440ec443190ce299a202ca670a7e109410782f087fb26c44b988050b7504fe53183fd027d0fbe52d806709f61bc20a1ca5f02861ec42cb43c794c622b439743a385be22721ccc013058a25da1c2c9e310e10b6e47f8a5e857f02d415f42a39296170a148ca63013e0e62139c54f05160fbc2c04247860e15e4264401d9012299200cc1910042007400c84ef1541082614484048407297c3c184a6839309cc52e406b94ae046c058806a83371bac27789bc8243299c45688528227297437589d514b60a6c3438173021204160ea81d281930b340bc408998e602243d88a5e811321c413e8beb0112299c0e386710cfe03fc5ff8a5f0f9203242f089d51042299409087090dca297405a8625100e041410786868193022453381c906ee298c532838315c221c407f8bff081a0a343c9827d17d61a3452c81c714be03443448a310a7e032407a83dd062a10c43f38a5c81930e0413e8beb040629941c283770192298c13e8beb05660c543228c85191e14fc4e08c990226066c0cf82a3047e147c2af42038e720b620e4c87101fe2ffc206828d0f2609f45f5808914ce296452f80d1039215d42b8898d0406026c29f87b48407091c01f82b3062a19146428c8f1382326464d820303360824148827d17d603d405383e114c628c45324291847e0a4429a82da848f02241234291847e14ec07d424794ba299c31d853f0fcd073e092804501f507260448a67039221c407f8bff081a09f45f5808914ce19c4006800f062a15242558a63074629920e4c98d10e209f45f5808914ce296414689ef078d022652f808914ca2314438827d17d6071c33885e109260c942c7408990e21e4c3a0868b038e02246428c8f1382297c37b86dd14b209f45f58a650f621a34344828d0392029c0868a5c8393134453182d7084611120dfc7f5022504862f086c8811303fc5ff827d17d61d8c55385730ce21e1c52c849f14be1ec40c880d1051a13440af8a89037e2a4c07981cf03920a44123865501122a2c0908a5c8ec709f45f58a5914be1ec43b1877f14bd1e1e52f87c90422072a3bfc82511821f24400808d0422130453184ff14c91d8e29b8a588d1721c413e8beb0d16297c0e387c910021e143c1895f13060a9a2c7c7c90395111653184450b1e0b4c3c04741838e000438e808c8e7725e42274739842a1eda39ac7670d611b2e41e85110ad9154e368895b0aa50ee621183b8821f1eb43dd8a7280ff043c03e404f94b61274175807f009d17a63658e02887b0b74247808a842710f4109459f8a7e10942cf45e78bce17a44028da88a931ba42a447338f3a295a2d6c27d0b591b264b386c88e3f15c42ba8a708b2b20842ca471380ce10343e946f194b605cc3d146bd8f1e17ac6d4835b0d791bb63ed89808dc7323c4e046ad841e2972340c92308390fe600f8021003614f42b74261902609821f5c3f907d50e2e40f838a861706b412f42098412296214bc29714510ad64b3830b056916f647983c48b57338467b40cb825e0e9c065457b9b3612d44e4441393aa1ab213cccbf071a16aa0f2c7bb0af505666438a5b14b231cc0ac41df84f2154c05a81da8147017c0f281de809f29740b98ab50ed6298402780a2875329740b98a6104ba20f42b640079c0638141d480070825106e20d8a6682db05b434045678b7a159a369ce03075238120d5c905035516de03486eb0e86074a23dc47b071a16da056c0ad14cd1b2e2098e0482b307a40ac4507907a141a356c83f14b51a9e0af8a588b07296c0f2858300560daa352c8c70d591a7e4c281cd063e1ab234cc5550a7a0c8a0f0c1e10b05058e52e8173093105460a881628cc7055c3c343d7886a0c0207bc8bd01ed0e6e0bb85cf145d053e440814f1111066616283d680c3296c0cc80610735138e271848b01150a4e2b982928c630ddc318465d855e295a103c8ad040e298a035c06b04bd07c6108877b03e102b64bc80ac8a8b1514001807c82d329d452f40a3814605a40bc4589859e123c235430189aa0c0439444a594ce22b42524039863a00e2056ca230645026604c80ad0b1119660e68a66893f0c7424f46578c96191c310465582ca10b44a84137982e04dc60a463f912a1b8a0eeca5b031e) (q (ReplayFast.packedGroup 6 0x3fc2e485d31b0e14542d884b90bca33fc358871510423a1c0fa8a59022e297c4108074822f321c1ef8d8f0e6a19bc0e58319126e1e4472d87ff03aa1254435833b0a420da439c8a05107d01d608888010f0a1f6a01bc03700ea296408b884314ae223452c803701b21a741ab8046822f296c0c8884280eb1d04533403d903a184a01bcc730f2616d460080ff0b92174c52c80290092361c52b8515008a2fac2d884b90bca223467f86b10e2a297c06c82870b96069c01284b503ea298c6eb894b06b61f0c2688cbf0f561dbc1c68d8f0d3a064439a88230986000452d8c8510d604446f08dfd19aa17d413f82c10c12384c15582ad04360c940e581ad06e629946f685d7005e13e4303834d1c32182c7308e730c0600dc52c819114b615e41e9820f104201d201bceb1045900be45f867e8053005c52c801b111618d452d8037005e22344ea8821007a067c01489d5096626fc4d240298ede00a426289a11132260c4c2811714c9067e446803d079a101208bca5f034e0eec1e6811107360c9418f81cb035a045c05a88190ab202ac34d403d94be223410d8899007a086c4458821033e1dbc44681a714b200a400b801b0c6a296c4ea84af006e00bc52b80d9131a021c0e18a5b13aa1e143c18a0513421a74000839a838720040d68075022d00f610d8a59111620840cf876f002e006c31a8a5b13aa12bc6428037005e223465f803d0f0a070c52c876f002e006c445863514b620844468c0114ae0d5c65f8a5914b627541278dd70802154412e810c849f07d463980ff190a26dc4c98cd519ba33fc1c688e10d2236443c985c909721ac439a88231cb616d42e982990bce19bc7588515096a29946f684f91bf603442f88e1117d60a042ab81f91c3226c44208de10fba37dc70688151cbe39cc383860303de1aba0e1ca6306ae1544233806d02220b1c34e87da807b31cc3c98c0101fe17240fa89b7132612e467f86b10b6a174c14c81a719aa33741c688e10bce1a446c887350cde3ac452b8515096a072c0d68117007a29946f680d117d607e44d887391bf617d44408a5914ae145460084b503ea31cc1ab824f0aa2361c233827f058e1a7474381c29103298c6eb855709f222b46f08e191c2218b46fb8881108239ac72d8e0d0fba0cec73888150bfa2a1244cc1a7010d09761cb88c280eb275429f892704a6126c0c989a114be085c0b88561130a260c5018a050f1601d44008169035a0a3452c825d0dea02d405585590735130e67f8c8519aa11da0cfc01714b2006c31a8a5b033e26fc42189d5134912be21f84c30ede12bc4df89a2898710fc26189a0911f26fc227488b94ae222c0db488d94ae00c439281b7111729644458a59023e13444df88210ffe2692445ca5b09a227541794725805e00dc08c42f3937e0bca018c02b006204621f7ca5902ca1a7439241bb94b606ec1f74885937e13444d1482794ba0a6c413446b87aa11aa401c763100522065328ded09f237dc7088e0d1145175e5328ded09f2175a348ca5d19aa0e3434847418af20d42398c9710e621d023fec38d0ff921ee66e8877871a23823d5ccbf0f551896276862490eb13e46f78df690e32334477486994be196c361435f86be298a131c1ad04c5216629e852e90ab0a240af84d10fef06443fb485394ca13fc531808514b918ce3198a6290a3297c3bd8348829b003c328814c8cff24fc33f47f19b221252293c4d1128d0b0629382c08e670aa4450880f0da9184e3f88612813b2974428809c81ef295c2f080f70e6510e64a5843890872964268876e872729640c884d50725091e26a82468cdf28fc40285ec874f19043378a5b0f92072a1cfc6410f5a277a02bca6310ea015c1d3839e874b0e94532463d84fa31ca136c26d11f90e963c1878b074a26fc3c289050f12296449b88c509fe2024531863d11b120fe758882c8ec732143b1482d9bc620967358aac904725c43a08805900a3692409ca57081a1f323adca6311761d6a1eec32707b9204652b80db0239200e63985b08fff1bac4ea8a5b053605cc3f1c05b02091f6e0e686748b7b09bc1ea85bc8fab151c4bf446b884611aa3e0ca5909a22a223dbc211035a072a13ec27d138221f444c85ac820b041452d430986120b641f347af925607fc45047ab9096238437887a3871a1e52319c3f10c651e8652b8bff0e9616ba3cec9c10dae03fa3cdc8a10dae0aa2393c55110f510de21b82df0e4d1d7e276808a8eb324343ac875e8f2f17243b3479599a622821beca71116e0df23c7c4ef14f91e1e2368acd08d11dfe52e8cd5071a337452347558eaa298a07fc0ff138221f444c89b68ec71954647887d18e626da3a4ca630d0f1fec51984430ad117462e886868d1716d42e485d30ece1a2a12dc65504b51d066e088aa8e73370445c45ed9b8217b22e6cdbf117109fe13f85cc8bcf210c2f34735908636aa38ac78f0bcd1c4e3c78daa84eb33d413a46f199ea2602238c47119951b6e2388ccc801711c400540d381a6332a2e4c0d3199916d6069800a85530aa42da45b18552332213ec27d0b6111ee13e85c881ff03fc2d840658f960192027c04f14b90bbe177847a8b07160c52c4611818a1842243c653090d02be00b80ae87ff207c1ff45538aa6295a364c71314ad167e2cf8a668cc7082c3314207917e081a1f3c42507cd) (ReplayFast.packedGroup 6 0x17dc2fe872b1cfe39c43ee88411c2237ec3988dd70a7a1ab429441c3841e14fc124416394ae297414d80d1084a15840b188130c4609720b1ca5d0ac210940b9861d14ae0a6c0498a6514b213840e185790aea07bc3bd851d0d4e03ac14488270f7202d445b80bb0812073401285210dd6058a0f7c21b14b9070e52c8a5d02e615842128a5701a209a46cd84b514ba296467f8a5700e210cc0e18d87180219542da8a6505561dec049878f0b92174c19685eb1bda31cc0f488210ac2109419d8e6b09f2386472d8e870ece1ac44838a3f0bde17dc2fe832f190e26dc0d28d8f0af60a8c6fd8e1110821f747388e7f08be0ce4126894106b207bc72f88151c1a37dc6f087ed1bad0cbe19f867485572974212834084d3127c27785370fae1fac18d81e2838703444a481c284bb13ec134425b89a218a425e41138e62096a049ca630a7a0ddc212809314ba19043d881e710160bc2049ca5d022615e4212882114c614f41bb80930cea0cfc35682f0812729740898a5714c6024c14d81730ac201c452c84330f6215e4212853d029a1cfc3bd851d0b2e0fdc3c4819d0ffe148212dc76f1559056e1638a0a829b056c0ee849115760592089ca6306ee0f9c52e40fd84b62702038ca65065e297403881f70c82147c0388641029a29940568a5914ba0cbc0fb81730ac21ec42cd89670e86097440585db022603f2038ca65015a29742b0832f14ae0a6c2cd82ab107623fc03842ab829a29641978a5d14ca02b42b0817314ae0a6c53282ab0ef202ec05a85de855726f4155852f1579147e532859b1076097630f87b11466299405688ff02ee166437d81ad04b9115e1ad85f08227044c33e81de8877193c532870d0b050cbe22b8979087e298c1978a5c874710ec1d14457829a26d441089a288a3361c35e414d94ca05342bc80ac889318fc36042d9856619fa0f1c7190a3d05360a680ad14c905362158a5d09de078c0a682d911f6114438b42d9841e115a0a6c4ef0ac205cc351831d0636115c16c84490299115e27781e30ac2115c298478f98e603fc0e3834918011dbe6c7876e8cb7196c0d386228edf15ec6f044c780ce297414d84c705ab29740b982d4898f2ac452e867f02e6158427d818d042e131a33fc63b074605922c1c67f0b061f923a9c7890b2d0c7e05a81730dfe177a075c7b1157a036407540bb8c8e02ea187c30f062a0c7a3a1c59b157220ec4de44ab8dca222440684aa8e83299c1bb88588e7f086c52e4739901e14542b7470d8c9e1ec455e80d9046117d602d878e8b1316240bc451f884629640c881730ca21c3428f85f513d919c600586708e63361c6cd84b512e91af66c7857a85db01a42f082ec8d5f06b422c43c392f60f0a151c5cd100a1ce207cc94b054603e2301c9d51379160e3bb837080e714fc343807288bb366c4b78602845708ac2c144498892117234dcd911b4a1e7a343c53f119916fe25a85be839333ac0e48ce88c27158c211883d0fd5180e25a8970815b299c3bd80ac892b361c43584950e7117d604a86348baf16bc0d2424789de10d412340eb81d61e9a2acc4250c61091e0c882468a5f01a437587430209131e1fb8a7a85470a8c3f7878a8987252416c44af85b20f9a221ca25115a239220fc84b10ed0ff61fe8de08803323c3ce43db8ef6299a0d2ccd5034a29721e9c2b30e310eee3cb868b0d621af21b9c9930efd0d8653384350af2106a06cc0d90ef6086c52e431f94ae14cc29d816481b3036418f873f00d229740d6827e863f0c7c53387b10e7e06b40348a5d02e6296408286eb0a421e242cb431f81b215e439f8069035a296452e8173020a1bac3d885970a421e2410d40d994ca0c7c1b98a5914ca0c7c531868706c2252c39f81ad00d210ac29b80d906360c741c183db08560f1c293438b94c6252c16984430ba90d86532831f06c20dce53187b114ce22b427f82e902d10d8618f8a651042296439f81ad00d229740b981050dd6086c531894b078e271a0d8c31303610c7e18f8a67084a0c7c533853d06ee14bc52e435f904224da18fca590e7e01a418f8191035a0bb452e431f863e296439f81ad00d21e2429086eb020a05cc52e431f8f62165a184c2d305a2131a17bc64f005d0b8653188ad06bd0b06533853d121d0ae60d38596855726d420f89a284ff1314176426994aa28aa038ca5d027625f4038425d8572083c3b5424f92de1cc2116cd8f013d070e18482e0834b264c43d419f9326212a08bc17309f6041206cc5370ea618a204fc735104501d667f887680e3083c22c403794ae02c40918360806709a4373402b94ba005c0384029927e0bdc1c54025843629640148049006e20844468045034e2fac0128c0114ae297c53280d900ea06b41b980b50056044404387db0f0a11344638559033e298a015c02b00662964024804517d601d40d6802f1c3231cc3c985b501fe17242e98d870a2a16c425c85e519fe1ac438a8a5f10423a1c25a81f50036296c643836b07be06946c789370e6a19bc72d87ff0d2e075419d85211b3636944d88739013e361c1ef8d8f1b3636943c980ff0b9216c425c86b10e6a1ce42da85d30bca1c54337877b140a1e4475883691059027e2cb87b10f220da46f188251d6229044e3820f013e1bd44fa811714c5067e055810c822f252c3a34075805e386463987930b6a))))) (q (q (q (ReplayFast.packedGroup 6 0x16b43e48c0101be1a6c53284f90aae386472d847b01a61d9c3bf896f03de0a641798365070217c42fb8ded0d8a210419d80cb1bae37846fb88171cbe09a438381671cd639b2239c8f900ed01ce6f684cf14ba25ac2148579041e10ac2b083e702a6126c01588f9007201ca214ce5b1cd60cec06589291bae10a2145c28b025e1aea14fce5f053d0326267880f0a2a0324235414b85ae052a120c26f0481117e21185510b5a16bc638880f0a2a1344438430b8616086c52e430b86160d5c52d445b9cfe059a22ac2731cd62732229ce6b0c0239b474081e3049a2a1c0ed40df94ba0e3466a8cbf17d61a4449586dd05521ccc06f845a853f09a4139c273053d112e6cd85be86170c2c10d8a5c8617296c1858a5f0f0a297408887830736173c3ed8a59042200042688a63084613d423180cb14ae19043e48231038313440af8551051a0702065c4eb01950c2e531830b0aa219a452c443b9cd60eea20bc37707cd0a46531837905210c2e52d8a5d14b210ec185841714bd0c2e5318a5f0616295c3e48800889315dc065441794c6154421184d108c6057c2bb80cb14ae19043e483a7082e041c03b40cb81ae13442318153008e057c2a885bb0d3a059401c8a77078a02c40528107050a032c564430b8aa2108c37784d108c6054c02385bb0d3a059431480390b0229dc1e2847308ea2004058830a80ff396c5528e5f04d214d4305807f039214540e244479bda093c6fb825d04f510ee4108a5b13aa3a1c25a8d8714c6154472d8dd91b3632fc5f5863d198e11ec069876703de321452f8cff065a17ac1ad86b10e6229741c68e6b067610ec4008675134a290c52c8c7319aa1f243e587c50f1226fc4dc89af0df20dec0af8cdd14ae30042478a65020e23840ff802f0bd221c42288e190a2a37846f684891bee0ef430d834e8877299c1bb8404855739ac22382aa88731b6c3b344299bc239fc6fb88dd02cf097c0b343d392ce11221e8c96f06c90eee6cd8ded1b1e11746d282491bc226c425a43b185be120a1d6c1db04990d3e4948e7f08be17c440b85f71cbe09cc736834e8747203405f431d863a09f21cfce8708bd0e5673f8496809f1bac4ea804e870312d42e64365896a28fa1accdd914c6205c5528e031c0a0ec430383ad0f5e0da21a6c53f0df10d064ea85948673295c0688812806f10ec01b431f9bda092215ac5f1077a0a0415a42ab8bfa0aaa14fc1ed053d0c7636b86e281fb03fc36b80fc85fb378412442f39b3612d42f542eb9b0e1dba124c24f1bee17dc12482b58bfa2104155c1ed12520a7e1268e7f053d09ee2fb88410bfa24a40f68e7f04f60a7e22f81da8527383414f4277991e21f2139c34d0bfd09a61a68e7284bf1f742ff425d9bfa384a127cdfb0be509266fd8e1283e316d42ee41ef8b6a174a005c00b0ba507b6758860483c73ac42e341db9d6217120ecceb30b8d061e75985c481ef03dc52d406b80d629720b1c9090eb102ee3bc80ba829f13441794117822e296a09ec43914c504ae0618610815f003405741138bbe2972075c39f14bd035e269827280e310a43314065849e117202fc27d0b6100de01b805f14ce1dec3d882ae806f297452b829b01a205cc52c8037102614ec1ca84fb0d920acc1ea8697090a10f41298a44806f00dc52b8a590b72225c52e87ff00be299c3bd8a651042200406c86e4806f29740b98a570536034402f8a670ef6299406b842309de00dc52c80d714ba017c038829314ce087c3d8842309ea208426884ef14ae13ac0b9829b01a21dec532875306461a6450c88ef149a02c42d3840904ee156c0ec8065100100de5318121115a289441e84f30c261e34254880d006e29a206bca5d14ae0a6c02f8a670ef6299406b88ad144a21243c480eb063e18544f340d794b207a4038833b1cd6300402f8a671d62386472d8dd91042035c52c807114c60b4426f88d881af12d46c38e871b36195467f832f190e07b463981c70bd626dc3cb835b06e606940894037949a00dc2d38a9e81271bfc12f405180a21b9a02fca5d02e610942b0861d02c6024c24083a3155e123452c84e108660f4c15982d90d56194404a825d0c6a017c02280d70aea04f404183650cd61da408b40d78ca229642198561084a07c424d844b08aa170c0db40939bda29740b9856100e20cec2128e6b14ca024c0b181f709f2366c4b3818701a2035c0d38cff17fe195452c8c7308661c6407f86ab0b921d9c34586b103c615e41e886c306323a1c0d687cf0f8e208425a85eb025620844b38173084a137c162845313ca203444b84ab0a5e1c02095c1ef0ef61474095885f03b60bac08287b3016a203403482fd029e08d20f1ca5914ba035c38c83e6830f366c6f68a5d0ac201c419d84251cd62994049816309f2061c2bc8e8719fe31cc3c9874f096a078c2e487670d161ac42f581e703dd078e3b481c6830f366c6f6807114ba05cc21285610c3a0cec7358a650126058c0fb84f91c32396c3a78d87104212d452c8c7309c21e4c67f81e31d0e09a41bb88b107060e0438c8dd7141605f412483bb1d661dec29181cd0fb61efc350844f02560abc4dc849d009e1ea4186848d030e19aa134c3e714b909260e385e113aa0ad43d887770a25078e52c8561084a1f5c29b831d0636123c0f141ef9d66361c70c8e5b1b3612d44838a3f0bde) (ReplayFast.packedGroup 6 0x16b406f886b1bc20dbc52f8e871cd60cec72d839d140a1a321cec31f1c320bda1b7cdd919fe29741c68cbf17d618f46638a5b06ba335466e88e114c629642088d871b1e321452f8c730b5a300406f886b1bc211ec06987670d6208b42e885e706b63a1c735833b1cb601cc1b7828d073a0c7c70c82f6873b295c206815f131a0fe420a802486df297c2a087890d190d765318a5d14be01cc52d86250e220d7432087c9094e296413d823086bb003452e8a6314ae112452c426d997e21ac3cf84bb019207e2124ca5909a2057c02381070491070623f8ae508f9043e6c786c51b4a21044d8899d021d06564f4810e8057361c6c782a3005505762a8815d072e09b2015cd871b1e36940ca400d94b601cc015810b14b21c441898a5f084613b4272855109a20edc2c08463001a297420c80cb03820e7452b4327881a14cc0da427b851a13440af82111192219452e836f0789052e0868a5c8217042c0a58a5c832b26c425a402d944e00b2085c10b14ae298c52d8a5f0f9229944008472821700ac0398c8517d631cc2d68a59197e18f4663847b01a61d9c0f78a5b19aa1dfc52f8cdd0532042c5318a650aad042e5318a5d053e108c52f815309da13446eb8e5b1c320c4c14584c90bce06541ad84af14ca13e46f685ef0bee0d744c189850f1211cc53184f914ba33fc2688dd7074e300406f8d91013e1b14420842910d6252c1cd844d02160c9c13d435d94ba298c52f8313081a108c276815309a213240ca84af14ca37b427c829f1bae0d743c2878302550d7652e8cff1c32297c268815f074e25ac600846701be364404f86c5108210a443581990a660f721a5c15f06f607440cc8a8c864f23d4222429f915a299213dc17f0f0a1a740e8819880572974015814b8696299a015ccbf17d618f46638a5d19aa0e3466e802b19fe2382087c5f1102e17dc14f402b94be00ac53282f68057297c19d8a5b1c3232145f58c730b5a296465f863d198e11ec06987670efe07bc14c85e714ba29947438e5b00e633fc6f6827b07ce105c4338a631bae13e41ad814b14ba105c53183e710ce109429f8a5902be23443c382d3064e00ac3c28783074a27e45028905071214844d188a5121224344e989b9021e218c2d1402b85fe29742b0820f14b2057c40081ad0f92295c206802b0a360f540d3837b0049052e6c38d8f045a39ac3628841069e37dc6f0886b0d22037c37b86dd1802052c3e4858e84f737b467f833b1d0e396c65f84830822361c6c78e6b0e6a0d741d58cff09f217bc13d86c5092a037c6008641094e11ca1d5cdd9045a111c1278de104f621ac36286911c06381437b86dd0755120e6f68cff1d0e396c5318dd709f20d6c2f78e6b04f61b1404f8d9109fe044406f808d180111d65f587a088231544334435d947e19bc1ae872c8813023406187da86172084301428b871a33fc470407380e6086c52e4275948e1e8c13a412b873620240954285933a0d3a124c69d00ed040e211815f0dde29dc3cc8285051501ce0398a5714be296c4ea87c90c8209240818a648493295c52d87c9100101ce52d835700e5059e1918a6480e72fac23d8cbf01a618f43b381ef198e1dfc14c82f319aa337452e8a5f14b627541858d9b190a01cc743816714be296c124840913062614400878507351026124807314be296c33a883510760c9440041679b0e12d4088868d1296241c51f81cd0f1229646398e6b0f0a22ec0a7837b0b5a0a4c4008a5918e6361c52e838d0f92300467f88e101be363c2288369092a378c19d8e5b02cd0d9646c839711910a4e10789f513761d1c37a424980e6297c52d82490f0a1e0c1f481110fb5092652d8a5f0f9206b40398e8714ba092421f87891cd629640af84df06f60a4c107853f07e61584343892700561db41388049004a06dc20884090fc10a4e5f5847b197e034c31e876703de331c3bf829905e604c46eb835b0616297c52d87c918020cec72d8cd519ba29741c68d9b190a33fc4708c7308ba16b406f869b1bc2059a124ca5b00e61a320b3ca651bda155c70c824880e72fac23d8cbf01a618f43b381ef198e1dfc14c82f319aa337452e838d14be296c4ea830b1b36321467f88e112de0d940b38a5b14be0c2c039880108e629920b3c45107022964639814f0b5a032c6eb8de1052620040d6816714ba054c2118579041e24944a3856107ce1a1c2578081005623e401c8178852711cc532416794ba032c6eb833b1cb61f2460080df06d2182412e8a651bda13e4127860713d20a0472d82931cbe09a438381671cd639b2239c7830f0a13fc1cd4073990a2fac63985ad0616297c52c815f099e366c65f863d198e11ec06987670efe335466e8a5d071a33fc470896f03de0a6417983651cb6296c0d687c91802037c34d838114ca13e42ab85f11c3217dc039843f0f1204c47358dd7067607ac6f083bd108224a473f8ded1bee205c72f8e6d02ce15e41078a050a7e15841f3802b06f611ca039ce5b0616297c53285571c32366c65f8beb0c7a331c23d80d30ece1dfc66a8cdd14ba0e3467f88e112de07bc14c82f306ca296c6398a59190a16b43e48c0101be1a6c1c084f90be217dc45681ad1bda1b14420807308ea15e4429832502fa054c257447594be296c1858a591b3632fc5f5863d198e335466e8a5d071a33fc4708c73190a)) (q (ReplayFast.packedGroup 6 0x35c2318c7304fa331c3b385e514ba032c67f89190d62107c38a8d8f045a0d6c027828d026e3354348802912da38646f08a63010a0e34070833b1cb632fc7358ded049e37dc2fb825d108224a422d8e6d1cbe205c1ac86d3037a2b22027c55100da0922015c711085d001e003821b14b9001e532800d14b207a40a38a5f10423a1c19d8e5b17d632fc17b8e19000e13e452e8cd5071a37b40278c7304fa331c66e8077087e19d464385ad1142280467f802a80ef297c0a3800718e6013c0068ded19aa297427c88ad12960bdc70c8a5903d22084743833b1cb62fac67f80df005611cc088833d10021f6c4dc89af10c605fc30b80768057361c23d8cbf004a034c2d585e504fa331c3bf87151b1e1cd43378a5d14ae321c0ea85ad1b361144348802b06d21b146f180c680ef27540a780770889013e0068a571bda361c5f5847b197e009406985ab0bca29740b98cd5028e001c27f84f9115a252c52f82f71c3229644108e8718020cec72d853f084a0b542b0820f19fe1aa43dc86b118e609c438a80df1b1e1cd4337804f0ae215d404083810d8a210403f820f084a0a6c0b9815f07f2027c03b863500b6124c1b5815b0e1501fe6eb8de11bee39ac1a7404f94ba0a6c107842500e212bc0be818f064a013c4d0814f0f120dec149400794be0bdc70c814714b220847438a570676361c0068e5b17d611ec65f802501a6298c6ec8a5d19aa16ac2f28163001a295c6f68d8717d611ec65f802501a616ac2f28a5d053629640c58173071a33540ae8a630aa2376452f82f71c32051c0f48e8718020cec25a8e5b084a0fe428885710aea147439c8cff0f7202743588c7304e2000c38a828701be0d6c3488d8f045a25b41278de10bee37dc12e884104be01fc4108e8700120cf4735861d137226bc003834e80ff321c0ea82a51b36181c03f416399fe1ac4639871501be0d6c0b1843f0cea075421d41638b760bdc70c8e870676396c03b81d51cd60eea03bc55102be208433a89d50222260c3c4814f11860c941bd82cf058e041c03b415d94c615446ec8a5f05ee38640a38a5902be3a1c52b833b1b0e003472d8beb08f632fc01280d314ba33542d58071082e179467f86b10e2a0d6c63980df02c638644108e8714ae275473588c307760b1c0ae416383aa39ac1dd415d861e0c9a0a3c147043629720a3ca6514be00340a38a5909de295c6c38e5b17d611ec65f802501a60bdc27c8e191bda057452e8cd50b5605cc06585e51bae33fc358871506b617bc2fb8c7301be363c11686c51082063452f82f71c32003452b814714b237b427c842302ba29740658dd717d611ec65f80d30b5633fc3588d8719aa31cc06f822d0d8a21046c781630ae62b6c72d80250bca1c541ad85ef0bee13ac14d8071031605cc0c884ef180214cc1e682bb032a01e4279816703a210a43ec855b0101065652e80710a66108c38784510851063652b829b085215ec0338acf0c4a29f20b3c21108e6118404e41639cb6297c17b8e19001a295c0a38a591bda13e421184d102ba29740658dd71b0e2fac23d8cbf004a034c2d585e519fe1ac438a835b0bde17dc66a81b10e621b144208c7301be1144214415d8846065c2bc82d504b5051e5318a5914ae032c52e413989a2296209bc7830b2d02060068a5d053607a40af8cbf17d615ec4358067081a1a44143813909b2119c2368081094604da038c18d00e1043e032810e8263133c235412b957a0c9206fccbf1802037a03bca0b00ed040e65f884b04e9037e07f8cc719ba072447040c994c60b441f68131052210b2063cdf70329009606981ee801b003410d8a5c801b003421f842314b61a32006ca6514be296c00680250f121a32012ca5b001a29640af8a5f06ba22b44a580250f92129c38e808d046208443c281cd10521fbc14687bb0f5a148444287e906ca11144808388804b296c52f835d004a11ca04fc551048205743b8402580e6297c0068a57081a296c52c815f06ba22b44a58a5d100215041bd87bb0d1a04444ea8821004a07344d2814f0c2e26bc43184450aa2041c438400d86ba22b427c833b14ba0e345f5847b197e034c31e876719fe1ac42e8800d14be396c0398cc7190a296c2bc8a5918e616b42bb8cd519ba0a2c2f38e6b1bda031c320864f034e295c6008e190892103406f8dd71b220d6c04f85ef0d8a17dc420892908b639b472f88171bee37843c48473100225ac0d6826d03ea040a063c07314b6296452f835d09a222b406387c9094e08c410887850f060a343dd87ad06ca1784095839b13f627cc0a385930a5a058c1c440c794b6297c1ae84731cd60cec72d807314ba37b41ae84f917d611ec65f80d30c7a1d9c67f86b10ba2296c52c8cc7001a297c2bc8c8518e616b42688cd519ba0a2c2f38a570892375c1ad85ef1802037c6c8809f0d8a0a04206862502be22b44a5838d100215041bd87cb0f8a1eec17b80251c320f14420892908b639b472f88171bee3784262882110d61e7c3e0894d0696172c1958a3709ae0ee418b8167018e03244cc81f9037e216a0b1c1630b41040e52b84d102be11b408186b886bb297c52d835d06de1904253871d0f0a0734346436f97d611ec65f80d30c7a1d9c67f86b114ba0e346638a5b06ba335466e88e11bb2298c52c84111b0e08b46c785d10bce0d6c6428c0118e6) (q (ReplayFast.packedGroup 6 0x37dc25a8d9b14ca361c65f838f071a2a940e28e6104d2114a0a6c15f03160904080409d94ba054c2dd809d05622b1a095cb290ac503c61ba831081c3298c51084fc81bf210415689cd04e5032e5f58c8508be0322036c06d02f501fe1ec81b510ce15a2036c61f05ae032a02aca5901c201fc02a8a5d06ae1584212806d0af218c4531894b0c1a1cbc293406d867e1a3202aca5d14b601b452d807f14be03843bd87b1104229742b0817301e201540c280df0a1604ac0f38a5705360fdc038412b80fe296c070850b01e210940b9877b0f62298c4a5860d02be1cbc15784690e16295c247829b0fc6027206fc055030a01fc0708a5f14b629740788425086605cc2b0877b0f6218c4531894b0c1a057c397853f095e11a4157818f091e295c14d822b013901c62b787ff13421e242cb405581be366c25a8beb08f6296c643831d0b9207bc6c38a5d00fe038452f812b19fe0cb42f5850b0a32299402a80f107f210cc0b985611d0e0bdc70c81e91cd6056c52b8c01053631cc2d6899309721ac44838a3f05aa0fdc0d2814d1bda15bc31a8d8f08a2016c24982a306d601c45058dd9058e1c2a038c33b1cb6151439c86c507be01c20adc77b0f620aba095c07f14be299407080df0ac2156402a40f1904224da02ac8210f62298c095861f129627643068a25112a03e407884250956261402a41478686208438e870910121b1a09ccbeb1bc60da44958c73055104ae531894b05c103860708ae1080a2972084c7b10c962af406c823081c3109452e856105f1037e52c8a5f00fe037c52e87b1084a0424471812b0af2134418984ed01c21322095c33f0d1904263bd81d5055e295a070c8f90ec1037e10d8a5c80ab1d5c02a88ed1425032e3fa844281932fac31e88031326305c60a880f0dbe1b52063c3c3136a1ec4040864b157a20bc4de873d046102063d888ff0fe615ac1d9864712fa20c439b89a680ff00340408a5d14ca297c4da8a630ff6252c19a8a3b0b3601fc10d409f905e268a040c543001a26d40408579089e003421f89790fce2972049c6090bb102362d4825c810b37b4127408194ca0204531800d14be166c4da87fb12960cd452e8a3b0ac2167c03fc07f064a199c34185968103105c52e407f94c6183409e407190821144142400d801a086c52e404f8426130a021c9cb0e3500a63898822803b005c2fa400d800e003400e8a5902be137c014894b14be19042f18a65115a13fc192837b082201c401488ad09fe178c192864106f610444a584df048e108c52e86390596010c195804f0f02152c073407180e218e4426832b08ca15544b5875b0a9500a62088a62803b2994006800714be296400e8a57005220844a488ad09fe01fc21f84270d2e29740b9829b083202cc52183a90a5e04aa03fc01d001a001c52b8a5f14b200a445688211292137c0af81eb14ba05b414d807700fe2fac23d8cbf01a600340038a5714be296400e80290b56009452e8173053610440b68c7304fa331c3bf829900ee37b40c58cd502be137c0f582f71c32375c19d8e6b1d0e07a46008e5b042211cc04e8c8703aa145413c82ef1b360bcc22e869b06b60bf203fc07f0f120c8c4b5844113421e043c3883d0ffe0b141ea80af0b7a099203fca5d03160a6c0b9815f09be07ac456837b0c72012419581790b7a1e04058809280ef29740b98399125d013e45684df02fe1e143238617089a05942228399058a23d43c0856280531044531401d801a001c52b8a591292297c18380c90a6e29940af842309be07ac2778191115a29740b9829b0316059c00e87890d9625ac08981990051007652e829b0322137c0af862f078a05e41a580b1003900a60598886803b20f40894007800e086c52e400794ca361c66a8cbf17d6297c014801d18e609f46638cdd14ba0e3467f88e11b1e11ec06985ab0efe1cd40068a5903d2001c2f188210812321c2d68691092a25b401285e50e2a19bc03f8077137e3a1c23c8e190c820cec72d84f909fe0c94735837b056a013c307407f800e296403b89af137226fc52f802914ba14fc212860d041e29942f1815f1296190427f832510020dec07587cf009e08fc11a80ab088901de52f8029003a001c53280718bc6190427f8325089e152c30b869e803b297c006800714b2178c52e817300521904277819100da0074192808d01d601c44dc8999135e1104321883d05da074c08980b50212154c1868a6480e3001c52f800d14b22974014806d02be04e453285e31296190445684ff064a20041bd80eb055e1f3c08f87bb0b960d9c50b8070803b00743674071946e158a036c42300e215e41f3838304b5013e46c8397021900a65328a5d071a361c5f5847b197e0094069800d000e297c52c802918e609f43b385e5198e3a1c2f1882103d2376419d8e5b05ee386466a877f19ba1c541ad8e6b19fe10244708c871b1e08b42d6869112da378418f8425000e297c0068a591042178c0148a631bda37646c38beb08f632fc01280d318e609f43b385e5198e29743bf871506b6335466e82f71c320e3474381e91cb633fc20488e1190e363c11685ad1cd605cc19d8cbf082e14440d98cff0c3a1a444b68de11bee0974420834f1c06381436983af0e3d00a652f800d000e29642f181e902be298c6ec86411b0e2fac23d8cbf004a034c211819109a2) (ReplayFast.packedGroup 6 0x1c10888490f121502014ca590052015c016800714be019c0638a6304220dc4388891714ae103440081ad14ba1ec442f806b06ee145c284850f0aea086410b86510c321ba40d180630ade0f840f981150266095c0d4848080d7015c033802914ce0cfc346406794b229740ea8a5f14ae001c02b87b104220aba018c29b10fe14aa016c05714c6001c108802d0062297410c821706e221b40d380db06ee021c1604031805a297c02b87b114c6001c1088a5d14ca048415c840d036a1c4418a8418805b297c01680570f62001c108851314ad00b65318057000e08440168a5d0432085c3748142805b296406f805714ce079c52b402994be00a4531857909ca015c2bc808706a22972014ca5914c6019c21184f509a2297c05f80c9000e084440087cb035a299c52e8057035e13b448b8a5718021ec4471864b0c8e069c67f8a65014a38646c38beb08f60cfc10f84c506461a6450c802902e62b3c05188ee805317ec31e810f08721a2c6c786b10e6a1c5451f8e5b14c637646c78029010a17dc1088a670d32131421184f509a2297438884ed14ae10342b985770c4a37b4016817900fa046c09686c5025e210415580410d96134452e842314ae046c096806b025e1aec564817513c2022c0b082d3101a1b34414859c805b295c392802d006201bc2bf40c980ae297c5338a6309ca021a05fca5d00ae05fc0b340a580ae001c108837080cf299402b80ad14bd015e532805714be001c033820f14b9019e53382f680af001c02b820f14b9015e0068a6706ae33fc5f5847b197e034c2d586b114ba0e3466a8a5b190e0c746638cdd11c2361c6c7873500ce11441c08a67001a0404012832d0e2a19bc70c8a5f000e08444bc80bf064602142aa8a211bb237b46f08df7011a21041568a59003a032463985ad06b1007652e8a5b02e60a6c1058ac3041a18a403084eb08320ac44278ac10032064406b801d02f2133405880a50282015a033c10114ba296c033829b022e2962080c10114ba0e3466a8cff197e2ffc52b874b1b0e296c5f5847b190e0c746638cdd11c2363c23a879b125625b409c80d30b561ac439a8495004a0cb438a866f1c3229646398085011a07a442082ad02b504066c38cff14ba0e3466a8cbf14b62fac23d8c87063a331c66e88e11b1e034c2d586b10e6a2ffc52b874b08ea1e6c495849512da009419687150cde299c70c800d000e08440808a5912f20c8c639808514420a946ec8de30126023442082ad0191040652b8a5f0c82003400380bf14b2299c1088979064629740eb855514b62a740c5815f020e040202aca67025615b2003c05514be001c0908a64800f001c532412194ce0bda06fc1d514b9001e02a8a67000e037c090833f0d19048606f805514be299c3bd81211c321ec40c687890b2d06366cd84b51b0e2fac23d8a5b190e0c742e481ef087217942f58cd514ba037c02a800714be02b4533877b067639ac72d8e870646289452c8c731bb207a42d6835b06e6264c3988cdd063e378403a84508243037c02a8a67067e001c3468a5d0242075452c412181be295c02a8a6714be1dec3d882ae81c3299c3bd8a63144a187c4ec8121115a0c8c3ab81cd0f1223d430a40df800e0154533800d136a1cea06cc33b01bd0326743833b08a9001e52f800700aa299c17b8a64813325e42ae4007800e299201cc4511bc20632003ca5d14b22fac23d80d90c7a17240f78c85013200e425a8d9b00aa299c52f80e1000e1dec6c38c730b5a33fc48b832d180217ac06484b90d62241c51f8195071a238466a8cdc832b1144533877b11d6191c0888e19031a37846ec88ad13cd063672d8d871b36241c6c78451054602142fb833b1cd6299c3bd808d1082087c4108009067e24a40d788a508b617a47368e5f0b52205a087ccd50196337437640d981c2001c52f8a650072026402a8a670ef620844ea8009100206bc19f80d9114a0c8c372889105c5026601c84b51b36361c52c8a5f031a0384003809900aa38645f5847b14b6321c18e85c903de33fc19685eb08721ac44838a3f14ba0a6c3208c01032207a45328a670ef6396c00c833b084613bc0b984610f1237b424c807d064620f42838a250d1e298c6ec8041033a043c40785d6831b03840038a5f00aa299c3bd87b10b2d05ee1d08a568133295c02a8a6701c2001c52f877b0f620aba01cca5f01c2001c02a803914ca299c512877b067e0c8a01cc05514ce297c070800714ba05ec531818d14b20c4c3bd87b106920ae44008143035a299421184f50e22103419f84c50d32236c016819d03460de404c402d807200b20c6c17b14ba05fe0ea8a5882f70384003805502cf299c0f38a5682c7286c4e281e482bb299c511877b0646195c47540e182ba01545338356817f299c531894b115a03843fd8a210eb602fa0aeca5f14ca0154533815d02c6297c5328055015a296452d8a5d03ae05320b1ca5914b631cc6438cff14ba0644277817302c60a6c00c80610f4a02720b1cd8703d22fac13e85ad034a363c23d85c9132612e4358873503de179438a866f1bda11441c0824f19aa297452f8a651c32015452b8bff0e9611dc1b48de3011a210415680ad02b50576531894b14421fec456875b01c202fe4da862d10721e0c47889050ace02fa0adcded04fa16b40d2845119aa297423b83691bc6)))) (q (q (ReplayFast.packedGroup 6 0x7403987b1003229742b082230a5208cc207817502e2233c20d878b02fa16640bb87bd0e990096012800900e6296c3bb877907d2180a012c01d14ba006421a8007001201cc2b0802514c610d42cd85610ef6149416d88f902fa0d840b88586804b0094531859b00450096172852911f213540a982370476262c20d402392f20ecc3578800803b297400c8a59041e002400c8a6314b601cc5708a5d0ac2001c00e842509be101453185790c3e142c45680870ef60cfc400832f02be192c32387bf106a119c36382d30e5e253c0118a250b21008e16b886311da23c443c401d8af21ec42cd860310760b6c040856b02762c9c357400994b2006400380091292131a004c01900121094011810b081a297410d800709be0bfc53188ad0fbe057c0d387610652143439784668013006452e8561041e008c2cf801914ba158410788b3081a001c17f81d50046298c4ea8557001210d427683d702a623e44a183e30db20af416f832106a601a402e801d02f1008e011821b14b9008e00c8a63000e142c4568519004629740ea80190af20022011c00d02be137c3d8877b144a119c15c85d505fe1034194400992f2298c51088ad0cea00242cd844f10de217441d89b3135a0c944398801146e1f144318765128a16341e587d10cc219dc09b40198046006452c402394ce015c0068356803b2974058826f04c6098200cca5f00ae00345328a670032298c4568a5d003a296c14d81730c5a166c3c28783064a0fa40cd810500d2220a00ec01914be015c0068a6514ce298c4568a5b14ba05cc51089790c5a20e420e8a39146e1e0c3c2821112f2295c3208a210b36259c1f4895f064a038c31581df0da219e433d87650342010c4d5401980ae00640068a6706bd006602b800d14ce0d5c02b802b00e6001c183800d14ca299c0118a5d02e60a6c03085bb109e29641c9801902a61a4c15882bd12f200a4058809d0226084441e85070afa0072011ca5914ca00ac52b896714be190402b8073001a299c0c88a5d00461e1446386270d4a015401281ad068e00c2012c2ed0aa6299c0b180eb008d008e52b874b00ae2ffc5f58159005601cc0f48c73190e33fc3c88d9108f632fc069831d0ece331c23a81031b3625bc34d82a314ba0e34012829905e6008c66a844b1bc6023402b802b00e6299452f800d14ae190452e8173010a06444b38e6b14ce058c17b803d1c32178c3108325094a0c8c6ec8a1501260364020809900aa190c4e889cb0b6e20f4089871b057d00ae52c8a5d000e00e40a9802b0b7600d2015ca570056015c52f8a5d0f921904003803900be08c4312827a80bf297c0158641094d00d634e85bb006900ae02b8a5f14b6297431282cb0056296c003839280570f1452c818b029a05e4108820d108a00c4015405794b2299c52f87b10ef6299402f80570822001a02fca63115a21243c4859680af297c0568a64808f01f41864039858603c2016c4df077d00a652c8a5b00320e4c0bc40239b360f42003c00714ba083c0148a6514be001c01680570422008c013c11114ce208410f833f001200e419181af114a202450c82e3062e255c19b40239cd6297c0038a5d14ca015c3d8821114b605cc018802314b2042419d802714ce22b451289e70dfe01b405d40279bb201d2011ca5f000e009c52d805714ba299405680e10966296410887b1006209fc52d821d0442011c20c8023023d009e52e8007041e009a01cc7b10a82191c363402794ce015c013806f14ce297c52e8a6500ae1ec4003821114b605cc01880391bb2187c4ec88ad144a13fc17489e70dfe1e2c0368a96807339ac013833b14b201d2013ca6714ca015c0038a5900d6297c02b8a6514ce009c6ec88ad067e2122013ca5f00ae00b4013802914ca299c0bd80dd015a019c600803900ae299452f80ad14ce00b40138a5909a205ec211818514ba001c108817309de017c407851502f223bc19f85070fd501ae531874912960f1c112822100d500e601484b51b36361c0e48beb08f633540f8863d087217942f5835b14be015c52c80cb19ba291c5328a6705ee386401c402794b613bc52e817314be015c3d880070422296401881050a6e009c18d841880db02d4089402d800e2974107805714ce01b4016806f14b201b46ec8d8700ae297c0168a6714ca03841d08a57015a108c27a84db00be19c45f5863d0872179460080cb0efe1c541ad802905ee33fc0878194807333fc087803880bf015c52f8a6714ca33541d08c0100520bdc70c80ad14ba12d46cd8d8717d611ec0f480fd0b921e5c0f785e50bd60d6c639828700be0dcc66e8cff10ee00e2036ca5f14ce208453280570f62001c108894b0c3e276445684ff144a039c4f382e90f1203e42d2806c805b29640168dd9067639ac03ac029096a366c6c38beb08f6296c643831d0b9207bc21c85e50bd60d6c66a81e91d0e299452f8a6705ee386402b80ad1cb6297463985ad13260dcc66e8731063e378403a8450805b296452d84ef00ae299452f80ad0846001c1088a5d0f6200c40b9802901c22084268819109ea041455a8069005a0b9c37289970612236203ec8211126272c372406f867e1a32035c4d10846119a017c9d50c9a00bc324829480cf2754410814707a500b60c18588805300a4003820f14b900a60148a6514ce22b402b8a5f0f62) (q (ReplayFast.packedGroup 6 0x27cc53340538f0a299a01ec97914cd00ce4c28a66805f1e0c533402d931e005606e8a64801b005467f80a91b0e20840298d9b00ee28144c28a5d071a00340168a5d02e6083c0038561053600cc03b89790a7e00dc2a780db087e208452c828900f2123c1ea87030ffe1dd406f402d94b601dc21f806714c629644ea814f0abe27d45018821000e252c042400d94ae2ffc00680730e0a296c64388e1006e017465f8cd50d6d00360068a5d041e005403b89851306281441084b514be001c4c78dd7014e00f452b80730ca6296c016803711922962006c0671bae005403b89790676396c4c28a051cd6014c6cd80a9104212d46c3802f19fe386452b8bff00e6296c6438037008632fc2e887670bd61ac44838731001a0da452c81e918e626dc348406794ba083c00a8077130a260c502882114be001c053803d14ae01cc3298a5b005a00dc4648a58807b296400380d1014e0fc452e807712f210fc144815f0042073c0e1400d94c6375c006806710ae00f203cca59076a278403c807b14161c0a03bc425002a1a3452d882114ba035c00a868d14b62974107807681af12741a6872080ef00dc52c800703161d14247800702f2223c06f4053802a01dc52d868d140a260c4c283b300ee296c00a868d01ae295c2068a0501c2208419e842514ba1584359853f041e1be4247805280ef109452e800714b200dc03b80e681af297c43080d6815302a401b8a5b002a01ba054c00701521d3a070c007034e03442538a568153038452c80e314b602a2071c98d0de902a600a800714b2137c09f80e3084a157c4a580a913ea1a32073c16d05b1038e003860d027d0386003828914b103766f684f91311033606682c8805f00bc1078a5c805f00bc00380dd14c6130452c40df94b2011448e40878dd61482029c0070f9a05e40298a4d035a021a06eca5f0c9e0dfc5324015802a297206dc38304cd036645b8502805f00bc00340d7940a129a00ac20f000e158421a857914b2054c379801507060fba065c32514cd01463eb829b02e601441ea40c984160f02063c15f0512073c1e28094817309bc0508094816f02e405b8296817f26dc63940bb842222ca058c15f0e4d02be0e88a76815b0a240c88a948147297405140a5886e0592051ca5f04360bdc532409d8d6e1c740e34099890e013403e40958a0608f42aa82110ac5024e45f8a66806f00dc0034087851a0bea010c01f0042006c2a8819c810b0f243ad86850cda1d740e6408394c60b1c319408194b2135402581b680fb2964268872280ef14fc10a4037806e297a030c69d037100be52e8a6514be00dc52d8061005e20ac1ff837f0cbe1f6c10d40758f6e188a017c02f14c60f3c35f807514be18dc3d8869480eb193c52f402f94ca298c212874114be00dc52d802f00c3297c01b8a5b00c221a452b406194ca01dc276856114b21344215807514be00dc52d857901a20c4c20684eb0e5221a40c988f906320ce41f2806b0cb604b41f5875f0902018412a809480ef297c03e8a6312ba207c4548939006e296c35a893507fe197c03b821a80fb297c03a83550f6215aa03aca6500ea13b421a856114be00dc52d87c9035a10340688339149a01aa03ac81f14be00dc52d86b500ea298c49c83ff06fe197c10d807794c613fc36382e080eb15e421a85610fd901ce33a89830ee501c64108a5b13aa05144b2400994fe08b42fb86c5108239ac19d800880db05d4209406b8d6628aa033c3bd10ea0972030c2df0a71017e216869d02a1016e6cd896f0061013e44f8394801711c4005404380ba1b6a020c19f10ee1e54378403d8dfa21044e685f7008100d652b896701ed00c625a803480331fc41fe400d8062232c01e40099252097c021804f0759001e00c800d0af2001c00c800d14ba15841c3400794b200640068579086a2974003824700b6001c0068019048e296c004885114ad016e039830111f20f9a023c9d51179010673e8040801b297410d8047001a00240f38a568083180402d8040808f297410d835e8083011c020824c80bb1d8c32a840080b73a041cf40579cfe078a02ace7f03b1013e73f839e8093364439a40479d0e2642021ce8703d9010674385c0807b17b4127403986b6093a01aca3f0bdd00c62f685f0805b0a342cb402b8af20572014c01f015d008e14c82f2803b17441794009803229742b0801d001210941078630803b007400c8579005201bc00c801d14ba14742888a5b053605cc1fb8a5914b6008c0148019003a15e452f87b10ef6001c0048a5d0a32142c016882100e1008e00c801d0a3a29740b9829b000e144416a83f70ed609ac0114029801a007400c857906bd007610d8a5c8013297c5328a5d003a0064004829b041e1dac2b0817303661aa400682d5000e008a012c78b13b5008e138817314b2091c4a483f30426013c31d8165060a0af41e286350092016c011857506da020c09a871f09d20c2c249402394b2083c2b08531045e08a426f811e803b297400c820f14b2006452e8561001200740118a630b361ec452e829b0ef625e422c8168804705cc16a8007129218ec207401d803200240038a5902de01da004ca5d0032083c52c801914ba158400e8a63001201cc0118425056e001c26f838b1375008e53180090b3601cc00c8a5d0ac200940118019084a009453180090b36) (ReplayFast.packedGroup 6 0x3dc05c828901a2188c20683390166015c2aa896b022602ec0bc82dd010e070403580c301b1015e52e800714ae02cc07b80b901620ce41ea815f081a034402780ab01ca0464031869700ae1374256808a80af03ac236403390360394027896b00a600bc153402594ba001c03f800f14ae03dc05c80b101a2188c19c83d5081a10fc0198077007a009452e800700fe10fc0078a6514ae03dc05c80d10c4610342a6854700ae022c27b84e7024e04641a24025809e278405580e505a604643a8894b00d202d41e48abd00ce0092045ca5d000e02d419c83d514ae03dc0af8289081a0344035808b087a20f42b2825304b220340bc8505012a0e440fe81fb01ca03d4488837d02320ccc2104057800e297452b80d10c46103419c8057103603bc07281290a0201ac21e883d018d02e605c8073021d01fe5328a5d000e03e403f855114c6252c52b84d1062603443118339081a00ac06f846a80ff29740038a5701f203443118a6514ba001c1898a57081a034419c8a77005700b4015807e81f329740038a57044e03443118339003f2974312801f02f103660038a5d14ae034408c87d301ca0942058c00701622972065c0d914b9031670c802d805a297a061c0630d2d030606280c300ee0a9a05ec0bd0182032a02fc28d046100fe003815f05121d1401f821112d5007e276842300be05ac24883b08037007c00d82cd0261017e00384190412026c02f816480ab01cc02a40dd80e60372019c073006501de0398076801b01cc00640a980e602a204ac0730129031e03980c680ff01cc03f40f780e6041a078c07308b503ae039810281cf01cc07c40e380e603da070c07301e1037e03980ea81b701cc07340d780e6038a069c07301c1033e0398322819b01cc18140cb80e6035a05cc073109102de039810a810b01cc04240af80e618b203dc07300f502b603980ca814701cc32c406780e6019a04ec07313ad014e0398052812701cc419403d80e600f2048c073108d00be039802e811f01cc1ed408394c6375c1168050803300645314079819e0472028c05114c901ce06d8a5c800b31cc3c98a59190a296c37180050ec500d601a8807145900b6016864f012101561ed874514b9014627c8a0e809f057c144877d0f6900fe050808e807300e44658456805b036c52e40199bae00b2004c00901b62972004ca59006e001c144815f0032084452e8745001213bc0c884d1084627ac53785f88013001c01b874f1b0e32fc639879301a607bc67f832d14be00642d586b10e2a00bc029890500e6375c02a8e5b0202024470c8a6509f237b4004803f197e31cc3c980d303de0cb42d586b10e2a29741c68cd50012008447081c7013a03f201fc385004100660288007006e1d3c6c38cbf18e61e4c06981ef19fe0cb42d586b10e2a29640398dd714be015419d8e5b03d20abc0448021045a01e40278a65106613e422b8e6b007e17dc5ff8ded0d8a2104494845b0dfa005400c8691136e321c3e4880080f3375c53284f9146238646f6800880a3001c01b874f1b0e32fc639879301a607bc67f832d0b561ac438a80731bae296452f80551cb6295c60080ff14ca37b4010883309f200fc0048e190c9e024201fc03714ca2974003828902be00fc2118051107a02e4057407394b200dc0038289014e043452e405594b200dc003828914c6029c0868a5c807f2154003402794be00fc1ed80271001013e0518e18804f00dc52d8a5f0f9600fc1ed81af1042001c475810f0212199433988a514ca0c8c027802714bd013e0398079062e255c2c68331068100fe06d8a5c801b17f44e680a9001a396c027402194ba33543fe40118c8a26da007ca5914ba003c53184250a7a0ddc10780df14b9003e010800714c6029c144800f14be057c07c83f1010618cc1678a5d021a106401b87f914b60f1400881a701a2129c52b4011816e297a007c00714c6008431982cf000e0fc401f8011001e0a240538093022a296c02a814a8127001c14480a7019a295c0a581e714cd00865318021000e10c4049818114bd024e0538289021a2972010ca5f14c6001c07c837506f20fc405680930d2e008452e855102be001c14480a714be240c20c87f9078a02de3d881cf0cb9024e5318a5f000e03e414480a707e202b401f80fb0126045c52b811b03ba2972049ca5f000e0a240af8a630aa2024c00381230f32295c01b8a5b0742299a049ca630aa2001c52f80b714ae190452e80931205046e5318551000e29744818054822f297c3208115094e296a08ac18f03c102de531855102be001c0928771087e2974481803714b61a32056ca63000e069c1ba80d10d56295c52e81550e4e024e01b86c314b501d603a87448123299441b895d012624fc498408f84de08f2037c0ad14b1015e048808f016d011e0238a5a80ab01bc533400d801a015402b408789da021a03fc07f14cd044e2b0868114cd043e19f8a668217238c5334109843e299a006c24d03b600340c34055801a0152083c29f14cd04161af8a66820704f45334101874a299a07ec7db14cd03e62d98a6681ef1d5453340f18406299a075c3c714cd039e2228a6681c706ac53340e1840e299a06fc00d05e1037627f8a6681b7003410d40d7852a299a054c35714cd02163c48a6680f70fec533407985c6299a03bc98314cd01ce50c8a6680cf))) (q (ReplayFast.packedGroup 5 0x5c3b385d103fe12d435880410bce1a440248031001a035452c858100a90036003802d018a15240da8d8701061fc44208019055a0032001ca5d000e29940498283005222dc0178003006e007c5328a5f0002011452d4037819602ac053803702be296201bc2450aaa1d5c16b801f14be000402340338002007c0228a5a802f001c52e8017014224b2017c01f14ca297c52d8001008a001c52e802905061894065828f014208e43ea81790a0a07ec52c4029800e2974189801f14b6299452f800109da108c31284e305be0114014800709da132c2458097050606243f08a58805324b404d858114b1007e52c800914ca00bc0038037056600a400f800700dd00a652e80070066298c0048091056629940498153005220f401e80cc805329740b98029014900be4da803d013e297452f803d0066298c04880cf005e014c049811309f605cc1d181c0806700dc05840319bda00c2007c00f14ca00cc027804d0011003e531800f005a001c02c837506f2296400380670a71013e04980af005e014c06b404d809a000452d87c910010136000803314b61a340298a5b0e3a028a019ca65000200cc022802d000e29940688313009e101c026800100661f244004055886e01b2026ca5d006613ac06e800714ba00bc029890504220a0c00087c9015a0264329848702fa12dc52c805f009a057c02a81b7003e0814100837c809f00cc5328001008a2974312802b00650116049808f03ee0d8c03989e68057001c52e84c500021f24320880114b201f402f8211008a03cc496402594ba001c52c83ef02be083414e400194ba295c01281ad0536296c0348025035a200452e802d000e295c20680d1062600040da805906f20dd4015802515320a8419c8211011e029c2a8804f078a092c167806b000e15cc1898a57081a204402b84a1096212fc237406b89e210b40ab858b0962119a034c80100c2014c031c0c1073501860178800809f29740038a57081a0324121816501da2042000c025035a018c000802f1001000652e800714b21344531815f0cda192c323878b01c600042aa809d009e2a4404d80f300c1018e03187b1016d018e52c800714ba295c11380d1067201d400f402b94ca00b40038a5701a21034189802b00ae018c278806714b1018e01281ad14c6024c03180ea80cf054c52e402b805a29740038a5701a21034189802b004a2a6419c84c501a606d44908a6301de01ec03c891114b21b9c00f4063800e1a2433685a280af29740038a57081a0344031811901d21612019c1bb14b9009652c800714ba295c068807f001e03dc0ea80b9004a00cc0038a5d004a01fc532800f14ae) (q (ReplayFast.packedGroup 4 0x11c43b386b11cb6007403280390bee02344208017018a396c735833b125203c400a86fc8017001c52f80010012002c0918a5b14ae1f242f0818300e1002e73580c5002e003c19d8009001611c400280191bae33fc27c8e5b0022005c0008007001a297452f80a101260bac1fa801f002e297c000800d14ba296c4ea81830126259c2f087c914b205244cf803e803f295c0688403003e001c52e800d04221d1452c401f8a822964042803e8023005437e85ab0006000400b80c51bda1ac4011806500b601442fb8841125203c2002c00f000e003452e8a5f19fe007c600800914b632143e48a5918e61e4c0108005011209dc3a2801104221662002ca5f0009007e0078cff004203fc6394019801a02c452c4017801a298c0588a58801f32fc006c001004d000e6cd8001803e296c001800114be1f2452f80611002014c03140018002297a001c007003e296c0018a6314be00043e4880101ce2962001c01f14b6297c00087c9000608444004003800e000c1448a5880072974532801f14be296c00080450c4a00ac52e8007003e32145328a5f001e2ffc021805d0626296c00087c919fe13e427684230c4a0cec7358003005a001c1898407034e299452f801f14b600043e481cb00a6038400785cf13aa00d2001c0030816159405f8033197e) (ReplayFast.packedGroup 3 0x3000201cc082400394ba00340008007002e29940498003000a2964144815f09a21fdc0c58179007a00fa002c0010152296a001ca5d0006005c0008a65091e108c04980050fae20f401e80cc800b00040548a5a8007000404880168003299452c8a5f002e00040048a5b13aa053c060801901260bd434680bd0222252c4d789b9087e0e6c05686171002218c06d40018002003452e80070032375c002800b14b20a240af815300060bac1fa801b009602040078a5d000e054c2688013058a277401d846a801f1aac1f7802501361b841e240038006000400780c5002e00646eb800519fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008400000a0000040140020000000000000a0084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008400000a0000040140020000000000000a0084000000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008400000a0000040140020000000000000a0084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 103, 157, 170, 172, 182, 205, 207, 230, 235, 250] 0x40008400000a0000040140020000000000000a0084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j3.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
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
    exact (j7.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j6.mp hpred)
