import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1111c7)) (.fork (leaf 0xee1bc34867) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c629c51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646a859)) (.fork (leaf 0x1021e434859) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc35867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1de39c71867)) (.fork (leaf 0x16626c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a432849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22a453889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x6a054)) (.fork (leaf 0x1e22c457831) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xbf57723a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e638c69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235469855)) (.fork (leaf 0x1e61d439853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc778df)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x139842))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1dc39857) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xc6d8623e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635469853)) (.fork (leaf 0xde19c2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x104147) (leaf 0x2023f4768dd)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de344678c7)) (.fork (leaf 0xde1ac3184b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2b4558a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e2444788b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c4b857)) (.fork (leaf 0x102175) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762d4598a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1da394668ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xc357f23c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x133836))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba16c2a853)) (.fork (leaf 0x1822e45b839) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b23544a855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x1622bc56831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22644b889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xba56d236)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c66891)) (.fork (leaf 0x1da1b435865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1da2c45682d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3a473867)) (.fork (leaf 0x16228448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2d452895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x114a27)) (.fork (leaf 0x1822844f891) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xca58d240)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33863) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23646a859)) (.fork (leaf 0x1021f43a85d) (leaf 0x131832))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1141fb)) (.fork (leaf 0x1de2c45782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1aa2644a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1b435863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722c454889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da39471865)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a839) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239454869)) (.fork (leaf 0x11719b) (leaf 0x128649276))) (.fork (.fork (leaf 0xea19431825) (leaf 0xc157b2f4)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da374668cb)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846f8a1)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61cc31853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc70881)) (.fork (leaf 0x1622bc568a9) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x115197) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb8569236)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a224447889) (leaf 0x114621440))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc33857) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea19422825) (leaf 0xc8589310)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c237c6789f)) (.fork (leaf 0x20220438841) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10f1d3)) (.fork (leaf 0x10416f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb4561234)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de37c678cb)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b45588b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ca31452865)) (.fork (leaf 0x15e27c4788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62f45d83b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14620c11803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc4d82302)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1161a7) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ce39471863)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b839) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x4e01c)) (.fork (leaf 0x1822c457891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x1722844c889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbd5732e4)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c64851)) (.fork (leaf 0xda1942682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x109145) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2f45682d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239c638a7)) (.fork (leaf 0x12e25449883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1be35c678c7)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43b859) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844f821) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x121812)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1181c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c62ac51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc53897) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10f1fb)) (.fork (leaf 0x1622bc5388f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee39c71867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1d239c728e3)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1722a452889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x73066)) (.fork (leaf 0x1e22c456891) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a472869)) (.fork (leaf 0x17626c4581b) (leaf 0x13b846))) (.fork (.fork (leaf 0x10a163) (leaf 0xc05792f0)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e634c59873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846f8d9)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba16c2684b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61dc39863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc7e881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16e27c4b817) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b806)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2b45588d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f62ec5989b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1cc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc758730c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1121dd)) (.fork (leaf 0x2022043c871) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c69893)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb355f2bc)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be33c658c7)) (.fork (leaf 0xde1ac2582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2b45588b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239452865)) (.fork (leaf 0x19e27c4888f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x109159) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c69857)) (.fork (leaf 0xf21dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xc3d802fe)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a23346284d)) (.fork (leaf 0xf21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ce394718c3)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbe16c2b853)) (.fork (leaf 0x1722dc54839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a473869)) (.fork (leaf 0x1722644a889) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbc5712e0)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x103145) (leaf 0x1161f7)) (.fork (leaf 0x1da2b45282d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a22c448889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1da394668c5)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x106a0b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c48821) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xcb58f240)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105603262))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a25449815) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb155b2b4)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac3184b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22e454889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3646b897)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f89b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x11e88c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3346584d)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc29833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f460881)) (.fork (leaf 0x1622bc56891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644b889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb956b236)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45282d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16224446889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762ac4d83b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f899) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x120890)) (leaf 0x19e32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1be35c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021c437831) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1be33c6388f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc558a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc2b837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12222408809)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1131ed)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11f88e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3446684d)) (.fork (leaf 0x1d21c434865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a453889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45a899) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x5b036)) (.fork (leaf 0x1e22c457891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11d80a)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e234467891)) (.fork (leaf 0xe21bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc558a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239c53867)) (.fork (leaf 0x1a625449883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e43a859) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023c4748d1)) (.fork (leaf 0x15629451883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xcd593242)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 8 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1151c7)) (.fork (leaf 0xde1a433847) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1662ac51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde19c17827)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1622bc5582f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a626c49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622a452889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2344580d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023e440879)) (.fork (leaf 0x1722d454839) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc32855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x72064)) (.fork (leaf 0x1822c456891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xbfd782ee)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da334658c5)) (.fork (leaf 0xe21a433865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e638c59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x116a2b)) (.fork (leaf 0x18624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee19c2b847)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba35469895)) (.fork (leaf 0x1e61d439833) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12223c46889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762cc5583b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee35c63897)) (.fork (leaf 0xee1cc33857) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xc758723e)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x2022043f841) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f4768bd)) (.fork (leaf 0x15e29c4782f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c63867)) (.fork (leaf 0x13e2644b893) (leaf 0x138840))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de37c688cf)) (.fork (leaf 0xde1ac3182b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a472865)) (.fork (leaf 0x15e27c4888f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2ec5583b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0x108175) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d459893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3946686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c848))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xc357f2fc)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a23346288d)) (.fork (leaf 0xf21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc53827) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0x11e23445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x85)) (.fork (leaf 0x1822c4578a9) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xbbd702de)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x112a23)) (.fork (leaf 0x17a2b45288d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a228448889) (leaf 0x13683c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844f891) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcad8e240)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43685d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1b43584b) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11218d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2d459893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4d897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x11e80c)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846e8a1)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc5a839) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822c4578ad) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239c728c9)) (.fork (leaf 0x13225c4a889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xb8d6a236)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b435865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b45582d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c718c7)) (.fork (leaf 0x14224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1f62ec5589b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc33837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f899) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x120810)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x12622c41803) (leaf 0x132834))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x108a0f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de37c678c7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12781e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762b45582b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21dc33857) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x18620c21803)) (.fork (leaf 0x16a2cc51833) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10f1ed)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11f80e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15229c52889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xda1ac32863)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5a034)) (.fork (leaf 0x1822c457831) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbdd742e6)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234467891)) (.fork (leaf 0xe21bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239c63867)) (.fork (leaf 0x13625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1de39c678c7)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43a869) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4768b1)) (.fork (leaf 0x14e29451883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x121892)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1f63d479873)) (.fork (leaf 0x1c62cc51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646a899)) (.fork (leaf 0x104a07) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x620bc1682b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x110a1f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16a2644a893) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x104169) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d2394718a5)) (.fork (leaf 0x19a2444680d) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d44c839) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x79072)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239464869)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc0d7a2f2)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19a32c6284d)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846f8d1)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc5a899) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1aa34c62895)) (.fork (leaf 0xe618c29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc78881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16224447889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae31c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xba1540e815)) (.fork (leaf 0x1e62dc59893) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de39c678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xc7d8830e)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2022043c841) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x10116f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce31c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11a804)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0xd618c2582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da39452865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12620c09803)) (.fork (leaf 0x1762d459833) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3345686d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc4581300)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21e434867) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623445883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee1cc2b853)) (.fork (leaf 0x1f22e45b899) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x87)) (.fork (leaf 0x1622bc54831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22644a889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xbcd722e2)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x107145) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2b44682d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x340580a012223846010) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778b1)) (.fork (leaf 0x1822844f821) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcbd9031e)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a232462889)) (.fork (leaf 0xde19c23827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x101147) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be344678c7)) (.fork (leaf 0xda1ac2582b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3945a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15e2444788b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2ec5589b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b857)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d459833) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2844f897) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xc2d7e23c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x202384688a1)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb215c2a853)) (.fork (leaf 0x1822e45b899) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e460881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644b889) (leaf 0x13a844))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb9d6c236)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x128820))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622b44682d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee19c2b837) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee15c1b817)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4c821) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc9d8c240)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e3346588b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1fe37c6789f)) (.fork (leaf 0x18622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xea1942a845)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235469895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc658523e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3346288d)) (.fork (leaf 0x1d21e434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e639471863)) (.fork (leaf 0x19a2444688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45a839) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x5d03a)) (.fork (leaf 0x1622bc48831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x126645488))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11d88a)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc5588f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a625c49883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1a233c668cb)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e43a839) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15a29416825)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4748b1)) (.fork (leaf 0x15629c51883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xcdd94242)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x111c3dd444f86720cd414c444988922b440e281b50d3911260dc81cb0d39111e39e84458e761102221c78d0f1e2b4a220c87110d60a6a21fc54510e2212221ec39f097110861d8841389ca12ba208c8ef08210ba617482eb05290b5616a88bd082323cc14d406580ca1bda206c07b03e1102e07080e30531102655e84e700fe07c2203ca51147e12d2202c4e7095d0fee4428889052d0fc625782e585ce0b9414a42d5958222e413088bc85a30b54168829487d7018c066435185520d421f3cf751f090c361868dac87cb0c346d543e3861a36a21eec30d1b4d0b6616c8cbc87b70b6465d43d785b232e21eac2d9196d0f3616c8cb485e30bc465743cb85e232b21e4c2f119550f1e1788ca887830bc465342f385e632421d5c2f3191d0e6e1798c8c87330bcc645439785e632221c9c32318610e461918c2e871b0c8c6164383864630aa1bdc141181d0c461888bfe86e30c445fe4315862a2fc21a6c31517dd0be65f0834d05f22f4a1b7c34d179d0d9e55b87fc86bb2adc31b4355956e169a09acab50269046e558811a80d72ac4035435391220e241af435186de0d821a7c6a5169a1a8a18fc2e105290c3e2f885f315a50c366d080011b450bfe1bc8364810716940418abc85e732141538c8685e3328c65281338c662af40998ac485b7324c57f8c9485b332c41588cb281b3036462d400b801631ac62d82db00160c041918c6b05b230846188c43001631b46258c5485b730d457c8c3685b3316c60b8aed1831002e1a782f1064630cc1808c25063e30541888c05061e0b6c17982ff061a0b640058f831f022e52005c00b17450b6616c8bb0861b0c345dd42ff85fe2f22179c2f317b10b6e16d8be8861f0c3c5fb42f186460c040a08311062a311c6248c37186230846118c1918222ffc5f8835105f20bc45e88bd3179a2f040a18bbe86a32f842e98bdc869f312c62c434d869a2ef414e8bbe869b0bc45e04323984e0abc614430182820c7c609414186460d3418082f905e22f8c5f28bdd17a22f4c5e68bc102822efa1a6c31517e50c8e1888c00863f0c7c18a830f17e90c7e1888c02862b2fac0018bec86232fe41518bfa861f0b6c1808be685b70bcc16d8bd685e70bfc1798bc685ff0c3417f8bb8861b0c341878f811efe2e4a187c00b17410c3616c8bae86030b6c17c8bd485b70bcc16d8bc485e70bfc1798bb685ff0bfc1808f7f1efa2e42180c00b173d0bfe16c8bac85f30b6c1788bc285b70bcc16d8bb485e70bcc17c8f7d1ef62e3a17cc00b17390bce16c8baa85e30b6c5d982f105e63de47bb8b8a85e7002c5cc42f185b22e9a16dc2db05e23dec7bc8b8c85e3002c5cd42db97520b6655a8ba480172ac45cb400980122d1c00542c580122d1400542c380122d0c00542bf80122d0400542b780122ce4005400780122c740054005800a2b8c00342b1800a2b8400342af800a2b7c0034003800a2b74003400180022b6c00142a780022b6400142a380022b5c001429d80022b54001429b956e2acc5674299956a2ac4566429795662adc565429595622ad45644293953e002a148ca9b00150a3e54a800a851b2a4c0054285951e002a141ca8d001509fe53d800a84fb29dc005427b93f2002a13bc9f5001509d64f9800a84e724ac0054271924a002a134c819000d099e40b800684cb205400342639026001a130c811000d0976406800684b7202c00342599012001a12bc807000d094e3e3800284a31f14001424f8f86000a126c7bd0005092e3db800a84931ed400542438c9a001a119c64b000d08c632480068417191c00342058c8a001a0ffc643000d07f6320800683f718fc00341ef8c7a001a0f6c63b000d07a6302800283cf180400141e58bfa000a0e7c5fb000506fe2de8006835f16ec00341ad8b72001a0d5c5b7000d06a62da8006834b16cc00341a18b62001a0cfc5af000d06762d68006833716ac00341878b06000a0c0c57f000505fe2ba800682f315cc00341778ae2001a0bac56f000d05ce2b6800682db15ac00341678ad2001a0a5c567000d05262b28006828f158c00341458a6e000a0a1c535000505062998002827f001c2988004827b001c29780048277001c29680048273001c2958004824f001c2948004824b001c29380048243000c2928000823b000c2918000821b000c29080008217000c28f80008213000c28e8000820f143c00441058a120022081c5010011040627f800881ff13f400440f389f60022076c4f70011037e24e800881af0e6400440c9872e0022063c29d0009030e14c800481830a5c00240bf852a0012059c293000902be12d80008133095c000409784a6002204ac2510011024e127800881230934004408f84960022046c1470009022e0a18004811305040024087827e0012042c10d000101be085800080bb041c000405b8202000202cc0950009015e048800480ab0234002405381160012027c08900090136043800480970214002404980ba0002023c0590001011602b8000808701540004041809a001201bc04b000900ae0248004804f011c0024025808a0012011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2af20fbc1f7157907ce0f98abc84ab001c12a41f983f22af2361c96115851ac64b18ac28d5f25945614691858a2a5a347ca2b158d1a2e5178ac68d0b1bdc55d468392b62b0a340ca31158d19fe5168ac68c9728a4563458585461612288c0090a2110b6216843315a10e6e55e8725092d0e3615386db03ae18243158abc81430e6c0508c7918f631c46378c4b157203a462d8c5f189e0c5461a80ad186d02861c68c5b0c962ae46258c4f062a30d40508c36816b08dc10d40b1816a02c414a467d86f20d8a33cccf30d6233d223cc47915850ea61d482948ceb0024288453d853a207c2ae853c8cb72ae404f80e7019d15862b08bde871b0e3463144c5898a3d22326c4c51e8d192e1c68c648b9f173c60545bb8b76306a324c15902c20c7a323cac10fc2244445c464588de0e7422d46439576163c320cabb0e4e1bea31fcac106f218f63f088c08c77351c3958d488c7311bc243839d08c118de73488f51cd518d64258035157118ce2af89e30d3518c635f81c90536001414c462f9b0e08ec6c2462d9aaa355c6a38d491a762c6469946299c2e21cc70c462792022b4a311c715157918361af8af506d1181e55c80cd15e2032a243c48715891816144841e8c0704c420e4601883a2c8c20d45ff8b1e24442fec4410b660a6a2fdc0b7043517e6097879b157916362c5858d15822ae41b980cc8b970b1c1b2441986ca2c941af441388c22c9c22c439191e223b4569437b910e222c199c413158d0c8e55e85a308ad08ee11d87ab15790c06110821285e707840ef829485e3168c2ef42db88322b1216cc29d0a79050655d86ff16b61bea06ccabb147a185437b40af810a02bc14a40bd866e0ccc568400b85b617e416c82f106223284179839106f6002c0a08301064632046378c83186a312c06c8c3518de301c05e8ab881b3303c61180d9186e31c42e58c1881b330c460f8c2f188a315406c8c6686f70dec61f8c4b18a50e46625839118aa31a40058c828bf3058c66542db99ba336c2fc82db199917e61888c9d07960f6c1d5c16319910c461d585f9071a31a4188839118ad17e663f838d18c6316c63e8c7115f631ba1c6c3111896314a18ac2f918750c4617c837b18810be61c685f90bf60c4418a856105f117ee2e78c0c8bf316ec60e456197b615845ee45f19b26001c6ca45db9ba600146ea45d99bc220846f145d79d42248475144c989922b0c78d89d31e31132678c84711e3513162628f450ac63d0a262cac309923d142628f428993132456345d39eca0b147b343939eda00247b7439186f631141c985bb060230821bdc3910ba6173c1bd45d38b76307a2e7cc07157630240348ab882c732fc0b18cc08b9b371c562828b1b8907c60f88abc8b8b2aec51e85bd8c3a1bda2ddcc17010630622dcce111c4a389c70b8e191c162cb470145b7958e28f43668a2e8b6b2b0c12e825712b516ce3ed884c8b63211c426854504ae0a6a2d7c90f121a2b4a2d6c4c5140a12da2d5c7270e4a11022d3c5550535169637e8aba8b2b2b042c7890b0af5164631c89231005162655e85970bc206b438d4583957628fc37c45819df210c477d457f957607ec0f686f882ff2aec0bf829b03fe08c437c457d8d3e07bc0bf829a8af72b042b98b81117d15e60d081af0bc115d62b7873d092515ce45b8ac08ae31bd455d41ef8d3607bc34f456f8e821d14220456d8f5218ac34d456b9cd239ac2878909158115a65638a27170228ba18fc2dd063d13162628563158512ce2598ac6817f0c9405f832a8acf0a2420a456583da07fc34e4563949e2aea2a8c47502b2116a213c12f03e10a3e2138429053109ce139824b051e2b4a2a7c0a3014e0a522a5c3bf077a0a522a4c46908e62b422a3c88111060a6a0cec5e3033a177a29dc21304362c6c3bf453991722b0229bc4c3074a12e229ac95d158514ce482890b053514c635c8ad28a5f2b0c214811707e914b62308b2b08b50fde5618429022e0fda295c41f160610620a6c2b10852045c0e0814c89933d0c7a284c914822b02294cf4b09e23d32126c851049a2122293ccf91a1d14962cb871a8a472d2c2f445218762147e24184588a3b2304560451b876214662428458894f295c253451788b22cec22e42bf9e5a0afc797451595022a8a289cb150425143e734833b1cd5142e14d87db11810e7e1cf8ac28a13295c53084928a0728ac5b88a308a030d8c598835e89ff38ec72842b79d5e0adc75844f39e9e13ca27ec7e1158513ee16f835e89f30ec425744f78e3e2af2254c4a91eb113ce2548f5689bb137456044ed8d2608d424b41e3957a078c2798aba84db09b427644f38e4a1c7a276c7e51585138624f8ad089bb0c0c58f830489a70a6c220881d0f9e212224fc2bf093d133e77c842b1df5127e233842308f6127a264cf4309963d12263c9ef08b112d64348b4d10cd12c64228b7f108512a67a982c31ea9126644a8498894f2984569449d8dce1b9414b449b966a0d8224cc893052d125e55e871f16de1c5a24ac69b16c61a72249c86d10de2b4a248c81d09131fc442f447f87ea2c7c1fb447d90c22dfc42f44798fc228ec4ae42d585aa2b02236c41b16461072235c29b08821fa4433406980d21644560445f890a121c34d406580c6019451f8ac088af2af4533871488a70a9c36c86110c1111460988414888f)) (q (ReplayFast.packedGroup 6 0x186c37b47ff8fae1bba3fecac10b1e1be40df86d08ff702ac2b147f7876e0e741d88ac3147a192a3fac45b161e118a1d4c3a707511fce041859f06511fbe01680a902a600a23f5c28704bd1f963bf81d70f3a2af23efcac709ce12bc3e8c1dd03b60a52095c12b0d911f3e1dd83b90529062e0c58b0703191f360ca81b3836606dc14c4563846a08840a8821a8a5714ac56244cb8ac6132c56147cb8b8216121bfc37f12222b023e4c2b905760a523e3c93b127a0a5a3e2c6cd15751f0e49d87c18fe21bba1edce771cf2143c72e8e3f1c910f5655c80d515ce033a1cccac509de04bc20a43938ba61dcc6a985f1061a359c1cc83c90ef234fc1c18df90c621e0c6aa83d51c461d1427f8d6b1c6e392c1e387331bf6383c7128e391c9a1e5c73187ab1cee1eb474487b307c6175c76484a91db60f6c77883931e0613cc2dd87388f7f2ae407787bd80ce03423ddce451cbd1ec67228e588e8b387471946319be6381a1eacdf31c190e0e1c183d487930e0c1e445f19a9a358a2edcd4d1ad117661e68d368ba7348469b45cf9a4234f21e0c3c11a1d028e0518ce88b9b334467445c98146338a2d4ccd119c5141e28285f11ac9141627a85db1a9d13d61e685d91a710f361e685d31a450f361e085cf1a210f060b183cd19f5058e05183c119c9028e1cb816319a5017e15180a300c6075402f44d18d6e070431844c98f621722262c9230b510e5654387fe84f30e5413c411f89ea047a07ec50701f90dbe28284d0862b1d1418a8c4e85f30be462f836f0b9a31da1cbc2f9072e132463042bf857e131239dc2bf0e75175e2eb873a8f733bdc78447b79dea3c223dacef71e0d1ece77a8f068f5f3b2c77047ad9d963b7a3d5ce8d07c91e967338e7c8f33399473e47979cce39ea3cace651cf51e2e71d8e528f07384c714477d9c2a38a23bdce151c551de61ee8dfe8e6f1cdc6ff430d9ade0c323bbcd7106191dd66a28d588ee7350c6ac47699a8a356a3aecd171a590dc61b88d068eb70dc4682400b9a0a002c677474598be0e5a17cc74505f230f23a2cc3918a10e4e7ae83928e833d6c1c943db9eba3d821e5cf5b1ec102860508cec8757028467543718142002c678431186e23352050c74107560f6c1e580a10622327a3a0c37119b11cf61b88cd687273d7c1c944a99ea212a2262cf4109891cee79f84c48c9b3cf432647399e76193215fcf17057d175e78a82be8b773c442dd45619e1a15821f2ce9f07c90f8e74e83e2856f3a6c15b85d71d510ade15b8eb687bb37041ee47379b860f721ebcdbf07ad1cce6de83d687ab36ec1ea47319b720f521e4cdb507910c366c1830c878f36041e343999afe0e62317cd7d07310e0e6bc83828be3352c2edcd350bb3347c2e9cd0d0b9f33dc1e6cce10783058c667439798ea0dba0b1c5cd02c60f341e08c9718e60e5a0b1c1631985173662e84c9987231321a6cbcd06990f9e5e5834c87270f9c1c985d31ed50e4e1c98f7287cf0f9c26485d31ed113261c98f70857f0afc79584c91e410afe15f8f348b7716ec79484c91e3d16ee15f8f328ac3158479384c91e39158615f8f3087cb0f942eb8eac87cb0adc75d43e387c6175c75543e3856e3ae21eec3dd07c617346e843e38bb6377a1eec5d91bd90f5e1eb83dd0b9a373a1eec5db1bb90f5e2ec8dea87ab0f541eb85cd1b990f5e2ed8dda87ab17646f443c987920f542e68dca87ab176c6ec43c98bb2379a186c30d079218bc6c843c98be2367a1e3c3e5078e18bc6c743c78be236721ccc3e3073218bc6c643998be2366a1c1c3dd070618bc6c543838be236621b8c37107ae028464d83c886e3058c663436f86de0f541e3839919310dbe0b18cc4869b0e0c2dd85cf06e20d341b785608c3f187c55d43b7876e2b12313cf23090e3c922d9c93d0c2a1b6430445918e461c9c3948725053616bc2d9453191e223b4298841086bb04cc145835d0b220d9a223c0070f02111a276c69709d90fc656384e307e1043e15381650256043a2b5ce691cd615ac313472d82ba0c0231fc3730c7d1c7e1b98ac1147618fa302cac509c6181238ec92106c91c6e15383a30226043a2a1c543103e212a25bcac70596130c25b4719816e074c11b816f04351456151807f00bd093e1518063059a017a126c24f0499002600485148e2f248427d41e383ae078a38acac7147a24ec514442188422b1a02cc6b7038231c463785ef0c6203bc55c405786562c8c196404b80ae012c194404d809a016419446ff865e2bac194421784262c3410b46fd95761bfc5a786fc8e271eb400489ed123e2a8a388c4b7158d11fe23f8ac2895f12bc563470f896e2b1a20ac41515891c2e38e8abc8df71c6455e46f98df62aea37bc6f915751bd638d8abc8de71c5c55e46f1800e1eea377c0010f991bb64af8ac28dc3001440d450d858a1432068c0d1157116fe15785be8dbf22fc56046db91762b0209ac1330269097e000825e86ab020c1aa46d1917a2b022bbc0030aed1b26153810e86070c0c5604307860e2b02182c3051581193e158864e8d8b0a8c02f40cb81962ae206ac0d5157103360668ab8819f033c55c40d381a62ae2014c29d00510a7e002829e87f30fe456143f587ea2b0a1f9c3f31585105e20b8ac4883f107c562441d883a2b1220dc41b1589014600180508c130a9c30441f583ea) (q (ReplayFast.packedGroup 6 0x1c9430b88f70ded009e06880cd009a009c14c4973892622024b8cef913923bea4b7c0d1004e03324b6cac100ce0ce426e496b806a22024b1ccf3037633d24adce69069639aa484c29903661a8e01888228bbb3b5c77641a995762b040d4858f0b05125e1e58740891f33cc35f8cf4873734746924393851e107a18ac95b15790a1655e86250e1608c435142718352242205fc2b100462af456284f10a523c2c1ba837f06e638fc56080ab186a3af473f8e2f12260d5c15c82bb05e62aec24b8f37017e2aec1108ac509e202ac2428169091e118410a822d08de245205fc6250736020c41380bf01de09c455e8ac5099e346c685893719be002c3ae8abb0c4a0e6c39282211ae618ec7728627125e18a44988def1a62380c6af85dd1696246462d856510ca1a7464a85a50b0621bc35486b30d6e0eac66684a71a02312c237815d06220a341428d15062a063c6738d290b5200d467e8527108a344c69387e1115a34ec767839284e30dcc5608ac30fc2186c38f82710abe2b0c31288650d3a21bc3598233094e273c341491586e62b041bb836d15861f8430d89d30e3e1a0c0fe839b08d2020c568834900ad244e43f86250abe159434e8233122a0574561845b0fc2274c3414497957a2b141b98ac11576244c55e8abb0e4a2b14278887f090a05a41ab8461092e0a2c42f855b08de25a2489c6250736020c4b183570abe2454489496995822b0c3f0861b13a620fc29a858b0f8d23f61bf83731582110414d88fd0abe21924b2c13305161092299ce690a6639aa0d4c1bf03521b424b1c4f1104e157c42f48bd8f4a0f6c3d588bc92c31bd40fd862292bf165c2f0495d957a189427b82310d3906ae28e81ab0a71256e312839a92ab1f54377492d957a008c0558a6712aa24b455d495586ca2484190831d0646249c2d18abb02661bd439388b7090e1052496c37315822af45338a3f10b224b2212cac509b6109416d48bd8f5a3a2449a88bd1db5254e0e981d5052918062378ac30fc2274c0ba40ed958a1804076841492a3218c5bc8864929f2474438855710c525362aa886292871a5419149418a8a275c440493f8442054410a47f98aaa0c8c43381330ff2105249cc4c70d3924de67986b719e924d65628ee5099e1ecc7788f03113524ce6d7826d1b6124c6748837f1d2524be6d787e31b6122662128898925b0dcc1bf82d492571f844b349299a8e1d0c6a4460b8c161822493ca670b460c8c0fd86f4924b1e941ed87ab113f3a243d683e3113d234e39188d2804702ac011838505660d7a011c02301561cb225bc29b0bfa1f6c04ccb491095008e56380ab03be078455d809900461f24306836106e60dfc25b84cb0e1e138c56244b7958207840ef87c9157612dc0ae84c692472af448b85ab105d242648486f4922f24842af886291fb1f6c12d851c896f24841c4855f10c611042c785790da1008e56381d7157a2aec0f081df10b2189447e85ad0abe008c3e4815d08b611bc4894023958e02ac56084b706e62b0c0118360922b0574322491395762b0c3f0861b12260574263491395861a74119868302ba274c22d49099582163c0d086d081332b1c0f081df0f9221fc562402383ae2af455d82b10e4a186c11086f700d2034406680270046113c17980990609240e55d8221019a23e406780550dee187430f87cd82a21f32480c58b052d23f62718ac491f7092c1428ad291f301a406648f780d20332077cc7118de03bc07a829891d7182414b48df84161692247c23f091e144246dcac10b1e15e436d48d5853610443f488ea91a71ca456948c19cc239da030c0610d8922fe73b8e888afb325408c8c9282cf04e409281670af91236159848c917b0f8c76448bb82d2084245cc48308c500fe01f87ee855705b40a385e0854b02ac1ba836105560a9417948b788820a6c3f4886891670dcc1b048b18e4e1bda450c7dd1091227e3d98ec911363b6c7788f02913b0e2c30643939cd60e4a44dc5d70b7612a439c83cb09e61d0244cc42315a1213e0eb8abd10b22d4c42748978e4e0a6a44ac61f032922461b28b2906c1222e3288655052d220e6928d3a9103211c5b988488b0b162c2c2487f890a214243ec7270de921ee2c788c283db07b437e48798e4e166c37a4877923a168c2af85de90eb02ac1b9836490bb14d410586ae90b714fc16c4859957a1894392870a90af090c0fe870a8a171f840bac84502ea213216acac105aa10442c7850a8a5b0574237852c909f075c4278abc90ab2b043f08a4d0a71214e2cf858490a305a422c448d82d2123422c484f8c4a078a265ca5109962b02421c68503521692420c80d064920fe5608a4d0c8d20f625784e7157920e605280a9052920d60fa8b0103ed20ce14b881305b120c60ee81db0f9120be55e870b0dea18942cb8440905b186c4e48682892f105419281330106125a415c1d70ff520a6041807d0bbd209e14588e50649209655c803101ea033a411c18f15fa065240dcac104d60cd4183481982aa146240bc4870906217a07cc0f901ee2b4240aca4d1575204e32f865d052d2046330845a901f056414a480d810602042ef47d38fa61f9c377480b90be218c12c857c8caf196432b82968747150416c43a187460e8414a4809825a1b22403cac30d5e1ac43ee861b0535098e35882630a69200e2d584411003) (ReplayFast.packedGroup 6 0x1694076891315760acc24380bf10b103b6076816902be01b2076c0ab042a1e3c1b98ac1157a008c23089d708ce03b41bb836d047e08b4568889909b6069c20e40ed8d522164312834f14c2295c332897280db1aa4312834e80d7110425b400b92260ae415d82a905e60acc55e8023015608840ae8215020e0d9449083890702157c562800b024e04e400188710496245c25a84610c7227b41458ac313a609c4035806d008a13c4347867f05062a0c1298a85072a0d9a036c139109a211c3eb816d0a7e0aac1b385e30b3a201426485c680d7000c55d8ac1110200d40b688f9019a033c021805500d6024c03680fa8017008c48982b305720aec055810702062b14110815d042a0bcc6af892d05660d941c4855f070e0e044908ccd15763cdc1548def157a38bc0768e5519be0d941c48c5b1ae62af455d863b1262346c3148e030a5234c43138f0b069a30d475e8d0b1cfe1c9449b8859062a1894772800b09e2298452b80830eba1dcc18680fd0562157c1c3838112422aec243881708f6245c2b2869d05161bdc359832900d2124c0688027058a024c08d40fd88c211bc5618ecd12e2186c64a831105f20eac67385a91a0233f42938d151a26174c6948d250be234fc69d8d551aa235ac6b383c70c5e1cdc1eb83830f0637ec6fb85b91c1638e4710878b023d03b6125846108de11cc2348ac313a603b439385970b12069437c84f70bc213c45308a570dee04cc2f685ef082a033c1458035096a21bc13988fb108a252c32540ed95860aa41598441053612d43ee85b50fda212430f8035032a0334048804315a21f2402e80ec808b105420f805d010e1f24227804480db03f4036427192420c843fc424b8712157c4908abb157a121c40b891712460a2c220886f10da16ac2788a6114ae0abc2cb81a509ee178432086f70266209412585ef04e623ec16d8493019e192c147828d006a2b0c4a58844823f38dc7278e611249046e1a18ad0820702ac0838365070e0e04490822102ba085448982b3045a245408d88710aaa2b14433848505161184239846915a2136c076852b00ba040c02287c882372b1448a8e55044202ac0ae8215045a258c08383650712316c1c383811ae6333448982a912620ae415d8d1b15760bcc79b82b30c5237bc70180230a52189c785834d186a3af473f8e2f1abe1214230846f08e611a45618ecd15a2274c26d82710a1e24cc05e811b157a18ec6988d0b12e2186c7728c9506221d6c17c80a10eba1734680877319fa34541868d131a521de46928d3f0f0634ec6aa8d511ad6359c1e3862f0e661cc46fd8df70b72382c71c8e210f1638dc3ca8e4f113d046e08d82c302ba088455d82a9157a02ac17d88ab116a243c08f86410e4e165c37a85bf14c2092c2f7849312d6033a17dc7e11576213442288730b5600d4066890305f60a04219829e8237046c5618abd055e1c9c2cb84f70266107421680f3086e10d40d98307053209b401888950d05046e220829b000a1f744248035019a046c1ea4271958612141c489210442057455d8abd01562b043f0827115862b043f08abb0c361a0c4e481a7083909c608f87270b2e13b446d4045808a0ca20e6c46f15850516220829b0fba213208fc2a908820a6c4408005006a033c066811b808601543e481b300b60652083c2210156057410a8abd12260ae415d8abb0c760aa417982b31c0634c47858e7f1abe0dcc1b6837706fe2b044a1814510e2155c3008461090e25444328e55158a38bc71f8629158224bc6f78d731a36342c66f848f00161d743b9830d0ef21e0c27f8107090e0dfc43886010aae33344988f370c4e3af423d811b0afa0c441d58ce71a0233f468a8d131a52349469f8d3b1aaa35446b58d67078e18bc39987311bf637dc2dc8e0b1c72388471b811f0fc218d4425882302e602440e8411f9d9e22f208dc00315820dfc55d8ac30fc2191c31a884b00d203540c6818f02e6024c02d80890c3e073408f811a828b051448982a906fe0d5c1b9815d15760acc011892d0bfe118424388fd158a2b0455d82710352163c27886470a721b4456187e312160464197840307e9074634e896515a1047e08f81d0928705141b98ac112260aa41bf815d1576250c3008461090a2b124a1c3730bfe11842428ac48bff2b042378ac30c8e274c2ff491592260acc011892d1286253a0a2c3731582244c154837f06ae0884055815d042a2aec1598abd0046049c4968ac5028a057411f822d090a11842378914828b216431280bf13de2d3431c8461158625a43f089d30c362114341814504661a92294c5291589244e55d80ab06c20dd41bf837315822af40ae845908b6121c2378ac30fc2191c4e9884d0b1e11044898ac481330264426498b890e218a4a0c871128126265608ac313a218743f0864708f221142c585410f8d261e27284b880e301c40304985834a06b44bb48bb846a22ea4c1c5f501a106b60cf81ad0bc1260651f86f892ff1aa414d489f9cc21eac73b889e834b06940cd85e08e6b351c39a8d4892fb2aec393858f12ed25ee55d878d0e461bf24bcce491cba39ca4bbcabb0dee2d5c37c4525957a11042d5852485f3312c17c43e187c21072397c03501990f9e22084930bd61cbc378434d87ce00d41a649759bee382a45ecac50a52393c73088bc9213054448448f79576)))) (q (q (ReplayFast.packedGroup 6 0x58c402852712c6337a3f1ce73056f1f8c74382b692ff26fc77d4835906a2af24bdc6ad12fd25e600f801d01de2ae245fc8bf07c525ce70b8b2d1c3125ae2af88628df71bd45ae86fa8997132c55d415b82ae056c14a40d381a62ae24b4cb690ae1253e55e8d310c761b9e69d8d508c332b14242841b1646248a190cab918960c82216cac3147a1aba060c41501821072156cac30c3214d2017cabd0b421b9c22b402982e20034156802f0051039e07280e7085a102a316cd570c5a34c469d494b8596139c29b494387661faa014c2950a9e00a249fc43715a1109e55e84ef084d24d66a387431a91071e110818e8387070c0e38ad0926701f436249319cee3c0c7448ef107c624be2758eda925b1e1c4e78690924b2b14242841492472b14242841c922b10e4562480982ca202245ec0311179187e561861f0d051bfe14586fe822b044c08a86ec84d709ac14c49138f3a188a39bc737157124261f380030531240e36a8a3f146523f60018345053123ee51f868491ef00e414c42fb95860a5c3e382fa916b22d455d48db9576045408988da8f132ae43c48031019d236e3428a3d158522f63c28789031d22d636a85c48233046430f8ac2915722a439b830291230dcc16b88908c0321340ba82650535076630081d9157901560668055019d228605580fc860f0b1c0558385060d227e6798cf50382072414c489b81020c92044c18d0112063a44ac5e316a2179a43cc13305b51ffe2af85e28d5703940738ad0818f031c14c439780fe093a190c2f9072e0c8462d462785a222ca2e4c5c30cb2156c1d145b585620a6a2bec7c70ffd13b64f1886f12a10f063138ef30f721aac44d434d8afa337c55c834d1896172429384710781047e31384ed0b6a389c71c8e21023d20b631389348f57189c44d473d89da1eaa2b0c6270ac10ade27682b68e6315f439e43c98a520f222aac5290e6114162be85550a0a35a2399c5290e651de62948778875715f41d543118afa0c42051c5550afa028a050c57d014117662be85550bb113d62be855509e9206e2aa857d0b91141e2be85550a0d20162be85550781058e2be855502c50e5e2be8555072d0be62be855505f10f362be8555079a34f22ebc6270bad0afe31382be8e77189c39d45bb8c4e16ea3d7c5b50f5d1eb62da87ac87c713b41f143e589da3a3c1f247e38b6a3b1a275c5b51d9109b63f1826d158109162758481071e09142884801825e1b223fcc295063e0a1c19247ed831a00ac0c9478f82de05c414a478d8c5a346c69247438e8e1d0c14d475d844205740c6428b85162b12069c0d315ca0342368c6db16e61b423adc88d111e0a5a1a3c23b0f5207da19fc33f068e2b4239bc0691575172e1b985ca8de7055c18044dd95820dcc26e46cf9582390428789788d4b1e84352421982d208d410c46ab9e0a3b9477646a99df20f9c77d466788ea0574332c45b167e1172331c6f316d2188a1b4c9210e3a0da405287c88c8b207440f82968c031b3c55d45ff88762b122f6c2a906ea126e24d83628b8f1e1455d43718afa1d6c1b8896319bd0dc61d583708b6b3af41db8ebe8afb324c2be8c93023232522becac30c3e32522aac34d157114a64978933158113b64988ab889af027411e893e852302740ad8290899305742418464896f2ae40538221005a0332238c6791999119e05588b287ef056c1464181830e06042ef43e79392271c14d43d790ca07bc220404b8096013406a43958106168c1944383905a2b0a1b3c281066a1bfa190cc7101d231ba183c37306d50bee3eb8534858b21e455e4291807a0a3601680288297052c0bb85e0850717940a485de84e72b0c14d88070fba099c4264271957a165c43e4255890a1192126cabb0e4a2002125cabb0e4a186c2d2420793a611c456141d18d0a081437c41a783f61a72005c0ab00161cb20afc07300c1046e26b8107897612e2081c5ed0bd62b4a005c0ab00162c5407e400b80162b1207ec22102ba0852022c15d004711bc22d400b817e008c005815d008a2af455d8a3f147a28e451a8ac1158621d407e8487090a157c48b892310de21b453084a70f1a1aac34e862507cd03f62378460817f0acc037c3850c1901ae3958254808b02ac110815d042a011455d8a3f147a132c5608ac308de18e423083f710ea11ec237815d044224841c0838706ae206c4b6850d12120a64018855f1046205c04881c903a101161b0864506e62b0c51d8ac080172b140058913055201ac2a28871157a02ac05f800b122601ac2a282b310e2008c055892106ae15544318867090e09c4037828b090e0aa42a28871000604e415d82b905e6275c4a08847049a2b041b38045072a13c4542867f05220a0c541406f88c2081c03787c900861ab44c18576817f21d41b28ac106fe22044a0884b0faa02fc0ae8460817f2aec24384850aae1ab434e869f0c5619543338663052e162c342406b958a244c15982b90576002c15482f3004602ac03580bf06c903ee35486250d4903b622088a1053502fe1c48921157a02ac110815d017e2aec09d86170e4a23dc2d281890cd2118424384850abe202a05fc24b1576118423789d71586187405f844105361f7442486770e5e01a434240bf8abe2612035c913056624b40058abb05522af4011837306fe2b044c4897d00d6088430b872512f6) (q (ReplayFast.packedGroup 6 0x16f655d8a4d0b79080e6a382031a911826315860894cb02dc51a440585be1012531c7e10ae50e2e55d8a4d0c3a0e2a238ccdf08e11fae3668aba8fb32b1c27187eb05e612ba238c81b08e11f063ec87c0892f0afc326849694bf256c14c8a5d9cd20d1473544718a4e11c44c148fd9cd239ac4ad88fd0a6529663f0853894a7097443446b78d6e1afc14d4a519a8e35420a4c14902ee1a7a527c2c706a115c62b28571034f08c40d34a4b92422032523c31f06bd136648c8ad2820f13640834a198232064a506c55f0ad921a64328b4b10d1280e10e89ab845a0852484c50f1c7d125e25484f3092d1ce639c84f2905b12ec25f8ad08783286429483c1105a24224c1ca0d1406260a08fc9ab1432047a1a6ca03141a0d32522ca1910591eae50c87aa8e8b26ac3a2450594062834282478b93561e2a27fc9ab09fd028e50180a28bb3280c50685d889eb280c50684f49037280c40d45079406283428348059406283440241639406058a17cca0305f1149e5068526879b283450183cc86e328341b88d171a5d12a650c84a889e728642794a43935638da520ca0d1a2928de5068d128bcb26ac71c45238a4617922bac3f908021c3a222c575088a124a44bc725112d1b2608986c8946b0e2427d4a3192a61fea517c5ff055e0f9a516c119134928ae51e8aba935f13bc4d74a298c2a1eba513c55f033a202a2a6c54d10b5176e2ed8554944704cc34d4991958e28f44c84a1b850e0ca24b9c9731c0528665628f4b09e23d32508cd410c59237e40987a10efd1cae12188de84071cac1018abc8257044c0954a0d9a12076468547f588ea1fd23c6cabd1a6634fc3c64a0b81560dd41b04a09958e0b7c27384b3958e12cc2574a07925e3bc2407c161101d17c62f883c880bf01fc166805e85cb0a542a782e50a290cb61968aef065d08066a382011a911b9e1018d1b1a9234943734237846e0574110809d04352816103845c86430c84501cc35015a30da500cd271a7626fa4ffc0bb1c1d27f61b989fb813e0d924fcc29500fe0c92259cb3d096527de560836306be2444171851c919b11d422e489b8d5603e42f14283882223144668282895b05940b582e880ef01dc256447f868a241423f4033806a00cc425429f89de226a135c26b089e0a64147829e93eb0a2c43249f38aaa35446b344ad8696015a109c4ad04250b261648294864f0c94597832693e308cc34e4927889e0d9c19580770531190632089268e6704bc38d45558e6615521e4c73307910f1e39983c68eef1ccc3bb430d8e660c324f5c289096927a65608a3f0a71279e163832506520e1c05e45b583fa1a721d0cac3052a044c1d0447f8b6a0a621d0cac307420a3c23f498b8906262a4f2c32b065224841458868842308d410849e181562ae2043cac505121814043841493bf00c40e481c68983130428649dd957200c41ea49db8c5616ca029c32f00a60c924ecc4e309e21a2a4ebcac7147e221c34749d38c6e39521cdcd550c5a18ec1cd49cd957616ac37e49c9958e1b8c5408a610cfd245651e8aba8bff24542ff82988d43155c35047438e862aea45dc47502ba116a10cc21915e622ea4e3c55f0f4207ba4dfcd531a36174a484cecd1dad22be2ff890890ef1ea443b48ad915e22b434149b991722c2c29046dd9576162c36e8684936f155c356869e9213245448449b5810e107a4d9c59f0bbd26c6084810d0ca2184c31589a8935f2b1409889248db31b6436e82968a8f385c2a38e188e6735d41148d7281431ccc05089ad19cd02860508d00935b33cc67a8b1319bd26ae71782e31c5926a63e388ea934f0b4c4594303899628ec18146d78bde17d414d43eb95720a5441c83ea89f31b1c36a86d7157a2b1c27282d309f1114656284e508a122e61d888b8934b2b0c3768b750d61268e2e085c3052d26860dc81b515a1267e41083608f9f004c0078ac50f9e139409782da933b0bcc1d686c8933733342e68cfd19fe258c66f85a8933302ac1108512927f08ec2af869e8a27144c10a492783a20a6a48bce731cea18dc72a87b0908302ac2f6480387660ed405c4775889e0ca23b4c7750ed2351c6a48d3f1a662c6469847af958628f429a4681958e192c5b7868080572b0c1fa8193031a00ac14747ad89ce2102275c80315750f961f284ea8c5f0f943d645558c5e15521d5c3ab1a011cce0508d0289d713ac3d7452989d63b721eec7330a520f7470048938e6637f205dc7331bf502e605c80ba909f143c56085330d7a1ae42b5422984522ae22bec11d0af920f60ec884e8ffb1ff455d4827924e2af2404c385122d1f2e27888268f871b5456386d70d8e20f2369c8930f85180e369858b0f95133656284e50c05026e26584cc807700ec04d45819df23bec2c0893e8da30ed440443f78da22b02053c0a707ed164e0ea80b905c21452245c48b047e19d22c3c6d30b26161c3e5426f84da2ac413745cd8e6217323dec7bd1571198e3318abc932f02dc1b24995947e19fa4c9c3b3076a0a524c8c6d50c95263e3f08a4d11850f8e74483e2931b157c34d49898f36202a39ec62b0e7902ee05d829492d32ae405580d08e7b185430446a18d5a1a82348ca4b0d21182e310860a875f075c4c343ad875a0ebc14a438b957625a4342428d87160daa056c0ad1571054e39e87ac8137026c0a9828c9307) (ReplayFast.packedGroup 6 0x1f8448883770c7e18d45368aab068a0a6c112800315cd2c561b280aa95db120c16f8487157a2c343cd8ad7149a2c4c225845515fe1b1c271855f10c6205c4c4886d10de21ac27584410cbe19742c5862510b2092c14b869d04521e1c3c082530d6e129c576819307da1c3a581cae116052b5e526858f14122b5c1fb81a1035e157c2f485e1015a1c72589c48709060b7c57f879b0c1a24841c48ab70abe205c5878b01033a02b44d34b0f95ee26241298812961b0b7c52687e111420574055823b155e07640ef81e100161f2424d845b008a2824103858b0abe07a43224b0991420574233823b155e20840ec800a960f0b145794a698b1e29a2581c91d15e52c062bc81a507ed2bfe3cd88210c1a24841c4855f159216742e085de9593157c40e8ac895fb06ac300851c95f702b404f887695e311045784af9857202c43e441c3868a070a57bc79b10c62624220881108de2bb2564c645102615b204ec09d15911fd615487f4851b027c14645598f4215624ccc15d13312bd63f888128983089c2604ad5957a21c42d5847f15aa13da570cabd0c4a1c94570487b91e621ea579c441116e2bc62ab895083d315b430a81e90a6923ae40988ea95df2d4c27b41ff83fe2692576c6250aca1a7411989a495d704643f64ae985e6088410d47cf8d8e225c37e46078496093411487370c0d04560ed88010f9e22bc08a4ae781120a62572c6c7112e1c02528c3cb0e8102e605c8716885310a45284ae382920a6a570c4f716a6216256fcc710dae31ba359c6b30d6a2b4a542cf3915092b762c781ad0ded2b26110815115912b2e3ac824a954f0be42d44a9d9c1e2a4e71289f6907f0b7c41f4a859bee0d2a52cce3f0697383c71285e50f2a0d2a520cc7101f231ba41fc4e3095d0d2e70589f71486398455343419576346c31d8a9283870d2c1a081c287ab035406783d50e6e20fa458c58f11610fce1f98ac2946f398c73b452b851614aa4dfc7d50a391b7e67981c519e9153e5a786de885334cc55e854f085226fa4d8ca9d19e5267677c88af1df51e2e67986b719e91de600b801313391dde09086e5136100a6008800f00510f763bb83dc89531ddc3bc430d861a1de21e5c4a9079517962f2878a9433179472749f78bca39321d5c3ab148102860508a40878f35b41e349af99fe28da4c0c4f1158901a655d86c5049e01a44c08ac0927f14044fb42e592a60b92484c97714311f960ec87e4910b2b2c56047c194b22b02367ca851581182e44287c0846f075c11b45c9935e2b1227ec475040e11bc27e84b0846b08d449f457d821615f212ac39d02aa11bc12a43c3876e0f0a236c6510c1506de2368ac481c7207c2e4405192121b3a01cc03101c606dc01c805094130dcc41f4913833a11021d6c2d313f907ee6388c6f141203ba0f6c1fb03d90bae55e85a3122507e62d0858482570bac095404f83e2013c0fc412b85d20eb40954adb85be27ea554cd510bb522fe73188be8aab2aa450045058a0a1552558c5270b9d1ee63dc8ab08ab3156434d43d9851e0b6a1e8c3d107b206460c98ae50321266e4cd8a3695b304645674ad7907e27ea567cabb0dee0fdc2d58acf112d161e30185870106169a4f2cad71575169e220886913ca0a2c17a832507ee248448285a710c52b5e30d868304861bda15ec2bd00dd0fce44c83f295532acc6a840d781ae2aa256ac08300ad292e4f38a4b14a52b365668294959f096c4344acd92a62002373c83f06c90fce41683f28853149c00286e7113d0fe6293842919e90fce56183f915fa0fca0e1c1c305312b2e2c7890b07ed2afe26584c30a7111de23b84bf157d2b2611e821a957f0ddc113850c956f16743014ab58926218a559c63b1a6510a66668428829f208c0a78a4d1585282600286d6829f208c0ca81190a6904ae0a7812a815f2b1c16f8a090fbe077405744b3958e075c259454f9a6635444df854f126929ee02180cc93f70e244fd41b5836a29ea294c5291de1087610e821a95633c0c3d5454f891e149a180c54f06012abe0558300955b39a47358aab86822aa61a48ad09517380c3148a8a94a70b1c05e832e84cf099c52944298a4e260c02c8cf2818f100c2008429018d2a9e73b8e4907c639741f287e307812a966b583c695473be42ff8efa88ff0d2c23f4aa199fa28da0abc1570e6527e618f89f8953f10ec47e87e2953b134467a4a439c42290a54dc2df00dd24ce7348e6b14be0d241a081c2892f3b5c1f18eed125e3bfc77885611e0616ec24b40b1816224ca54cc5271a4d2a5e3d0898c952b149c2e9464d9cd239ac4ad847e88330e2405b841889e71934279447f921611fa511ca2303e92a4e2e985f095233974547ce211486392252cca3b14b12a3672a8d3f073635ac1e380bb1a7635443be8e0f1ace38942aa85e51bee1e2c545ce0b023d2a267768e491dae39743f149179ace1552283c5271a4e34ea063c32f00a6031a1e4cccd1ce6245c4ad8a5d0e8a227c318850707911f6e20888b7053611045bc87db0dc12a1e3cd806c950b1f8451d81aa95073be45178efa94fb190c14d49099c96397448b89091ce529ee112818e85b3268c14b855b05b1286637c86f7045228622b7c7810df104ae0ed812a888b15bc2224a798112102a53bc29714e7167c3014a6f8c621d12536c25b04ae1472534c8f307ed))) (q (ReplayFast.packedGroup 6 0x2b64015439782a6173c6fb87b31aa2382c1e38a43017639242dc8e5d13ee39cc73082b71cee125a15fc04d15860e942378abb05be0e542418487157a0e5c04f838915b628d41d689111042115415c82bb065a1f0c3cd82bf15c229a457882d4857f01347678e7f072e0e241d68e3f090618a4701809f0bda37bc56183a508de2aec55e863b199a0c440508d1b1a5234c469f8d5519be339c240847708f62b6c1b683f30dbe2a84692894f078e02ec7078e2513ee0dc43b484a90f0613fc72a8e610f4a054c267852f146a115411283c91cee0f8c49787b51dca3bc41908f030b5216ec29382bf0ba60f2c2ed87411bee13cc705856114862a2477f43c994be24cc3514397809a2b0c23783a507922af43d484830abe0b7c0268ac3074a2aec2438aff0f86109c4a88ae1123a0e5c2924427809a2b0c1d2846f1576120c16f8abd1dca0e5458982a91bde0aec15c8d1b199a0c4466f8ce718b60be42d489af1a4a253c31d8d3108ee138c3148e03099e120423d8e7f1d9e3954625835c8793057455781df03c21f2422d439791ca205a1cac4cb147e15d21aecccd062202846948d3f1aaa0dc43b483c707ba1e0c05d8e0f1c4a179466f82f90b520e941fc85d30bb637dc7058a43143239843d283db02a60f8c3d9892f1de23c0c2dd82bf07961d0427985611dfe3bb476b82b705e614dc08d8e3f1482392472e83c8809b01342428ac486b7186c341414790e225440a3884a866f046430a818d006a0b62196c2f3155d01360268b3f15890bf62ce85de85ef293453442938bb62acc282427f8e6e035212fc7a10cba204c4d189b2819724742af80cb14e62bd423e41158c8e0d8405280ad022a1bac42941158c1a24843d0855f08fa0a2c3f487f104be204c41c8295138e1a7c1b081610536244422d817309f9032e3d0891d0153157c405404d809a2b1204bc80f08b5013655c8abb0526266416f8815009a163c5048adb0abe1e8456b80a915b6163c16f89990f86120423d8483090e208422a844b05720aec41884c10fbe261c17e84bd05ea032c490835b070206b45688909012e034a065c58f0b9602b441c819d1002247448f811911b60cb42c187870516111443240a98c1a126c49080ad033901360268293157626643cd848305be205424386c71626115422582b9057620c43ef80a90b1e1c9c56b8583023220041ca40a985720aec2af82df0fbe266457f881501520b7c3ef8aff09ce2054490879b0fc2247455b82f7102615b434f83d705b20a2c110803500a60cda054c98910c6197c220886f10da1b1c275824b0b161e1c3c087510f8e129c481404d85262664241848108f60b7c40a87e1090e02a42af82df1062261c15c82bb0fbe115441089990f86120c27388150fc2121c02682df1062261c15c82bb0fbe112c22a882113321f0c241848108f6139c2438921022a0bd41d685cb015a20e43d0891d01960cac145808307ae15f42c28812822b248448e82df10620ae415d87df08aa20844cc84e7102a1f8417b80ab0f422084241848706ca1b9c48887370b16145440987c9138e117c1eb82a714da0d72026c86308fa1104145861b0f42271c02681a7072e0bd42d283290e9e2032026c82110c6110430d847d051620c415d82b905be139c3f087a1138e069c32f865d072e109c1ab835b0ad6034c28a804d0f92200408a87a110c621b450a893b0f8e00242c5827e884f1f843d682f7134502a64a1860d1242157c23e85b5103a109c40e87a10abe1f840b080a908b6269c24d820708de191c2c58645102618542f7845e884f109c0ac8839052a269c24d81dd12ba1452213c28b13320b7c30683890f42157c49084e708b611cc30189a7015a20e440685df03b604bc21381f511ce023c525460388e60b7c14589990c1a1e842af8921105e1e84273865d1026268c151858b0c06203414a83f70fe6076c09786b5084d20be4e3869f0156126c4888a6d105e13f22dac7a10abe2484404880b0882204430d820708de16d24c7c28b11960cba4aec7370c8d20be0b9829a8d6b2aac319c08f03e917be0f385348b6b1a0c11985b48b0f232c31f456b8e6e160a1cbc6d314e6204a13fc119054e1e8442a83f70b06236c48781a704fe1e04222858715a62194409863304b60d721cac839072e1f2219bc4d1031d0bde2be8253051627e4029811485272b1455c8abd090e120c55d84e305be2c343cd86c715fe0a4c1b98adb0abe0bdc2c782710b2e0cdc49085cb01550cde2bc8863033a17844c7886d10de02b42f585ef121e034c25382fd0e1d0bde241829306e6157c55e8a4d090e2c34589844b09820b7c57f86c70f36138c23d82f71242172c05542f790c6205c2d58441051620bc1588ae112ba020c1ca87cb13ce0cd417b835b044a009a065c37309820b7c2718327065e014c5298083066e0bd419a82f7044a17a407c84b90196016c0188193037a0a62149cabd149a121c2418b0d16263c2c1548def0896115416f8aff0d8e1e6c6988ccd062202841b8863b0ee618a4701848108f6337c6738e7f1c7e346c1908d290b5234fc4d78d551a4a12a44a78783078e02ec56b8b031caa2bb4490855f15ce24dc312824d10b2092c4ae81ef0a4e1a742c582930f0e1e0404188130ba61ad42b587cb0afa176c5424ae792420b7c271844110ca0a2c1978053162a) (q (ReplayFast.packedGroup 6 0xac59f8b0881af2cfc1f98ab91bde3c2c0b3804d157a11bc5618ac7005602ac4508a3b1d9a112c23982211c7e120c3148d5f1c06120423d8f371caa33341888cdf19ce34c405083711cfe126c488863f0c8e13f401a827f0126035c1908e690b5226bc6958d3f0ed20e6c1868aa50f060c220b3cf0b02ba2cfc22d802b1bde0134666831101422aec68d8d290616357c55e8abb0c7634c466683110142346c6948d3f1aaa2a9405d84830c52380c1b88773061a1e0c5638a3f1e6e337c67383210b5226bc692894f122e37dc1ae815d05762af456387eb114208ec59f8483018a38fc3148e031e6e395473f800b02ce094c1a5435d9d9a39fc1d6430b8056357c6f78d31199a0c440508371157a18ec3b9830d009a120c3148e031e6e337c6738e7f072a26bc19085a8861302ec1cb4253861639a20b3caaf044239fc005834b063e39a44ad811300ba0c243f683d8805700ac55c40e1999a0c4467383210b5226bc55e8d31014234ac69f839b06e21da44028a01078e0f743c184ff1dca02ec7078e25023e27dc7058e611bee1e640a98a45125e0f8c73b895b14ba23f444f87350bb2176a015cabb157a01345638483090e094c1ae825301c22cfc561804507e62af415d8821015605741108ac308de01345638a3f0f36120c59f84870abe2adc2b6869f13be059c18f81130eba00ac0c98035055e1adc16c87e707ad059e2418487138e157c4108ac30dc61e6c59f83f912220d5c0b380c707ea04640d4829b14da0f5a1fcc9fb06ca2484580880a84a7038459f8ac308de01345638a3f157a1b8c3cd84870cc2204406282530ea6190c1638875101211044e6855f0ac9094e59f8ac308de1984062876f0ea61db415d8661157a01345638a3f0d0202ac1108ac308de1b8c3cd8483167e121c2af8ab711be1f54129885f10d224842d583f910d62b0c08983f50056064c21582af08821adc0f685650c9d0fe618f8365122206ac28e84410c4a1a744ef8ad4872b2b0c2678ecf157a18ec6988ee5151a346c69240e1957a01345638483090e03841ca835d858e0dcc51f8aff06b90e5655e8ac70dc62adc40987150edd0cee19d805686bb1b8c2af83378f3621d44fd89211312190c3ab819c81c3013455e8ac7147e272459f8f3707f239fc55e804d158e28fc4e48b3f090e0384022835d10420aa41ca40e1957a01347858b3f1caa01141ae84830c52380c55e863b1a62333418880a119be339c62583210b5226bc6958d3f1aaa0dc43b982a91bde12a43c1882101560574110846f1c7e2b1c3718a3f0f363cdc243855f138e15b434f8d1b1a4a253c1e380bb069637dc2ed85d30a4e0cb4679848f01c215f438a87e70eb229f2070cab705b20cdc01a8acf07aa163c07084d087f30fe45638a3f0ede197c3408ab70f8d0fe61f98e7f1caa37bc0558ecd199a0c4466f8ce7064216a44d78e3f0fc2120c3148abd0f36380c243855f156e271c34f8ac9072a0f2c103844b15fa244424d43f3855222ea1e5cabd0c7634c46668311014234ac69f8d5506e21dcc254878309fe1e540a9815d1dca3c2c4ef83cb0a4e123c54187b30f563c0c778892f07c639dc73089f71c4a383c05d83c7129e346c69243cb94020f1c05d834b1bee176c68d85d287930aa423a855108b619244a188390bd90eb63c18abd0c7634c469f8d55154a38fc7728e5501760e5c734895b14ba221444f85271a4e267454643979c1e38944fb8e6109fe3b943ca8153069637dc48b8a011cee149c1f18cf319ea123c49781c91de22a0c3dc43958f362adc4e383950a66243c0b343958abe271c427869e86bb2b1c51f876f0cbe1a0455b87c6869b165c27b432d98b60fe20b3c79b02ce154c2b6869f02e6212c3ea89a310650276179809c857f0ae419641dd95860e9402241bf83b61cca026c04d158905de57f8abc820f2af43cd86c715c10316410845a809b2ae4785804d158611dc16f84e3090211ec23783a5090e0afc4cc8107013e2b6c51a891106da115441883f309721ccc57c82250f921cdc06282a3157e063c2af87a10faa0714409869e820f0b7c0268ac3074a11bc55d82bf13321f0c1ca8483090e157c3d0810714e6247423e87e90fe2239c40985df0bc2271c22f869f134605dc0e78add0535041e08382bf13321e842af804d158611dc1d2846f05be138c240847b03ba39540838cdf199a316c17c85a90622339c4d7804d15860e942378abb1a3634946998d3b08520afc23b82df072a138c24186291c06133c240847b1cfe121c76788210552115415c82bb106237bc4a584b90e6620e43e4807f0a2a1cdc1fb834d1a9224a40df85a6869b3b94625835c83bb250c30688110702117c1f9813308b605840ac829503ba01fc3198408820f0afc4cc804d15860e942378abb05be0e54241848715fe2c4c418894b020e29a40654107809a121c56183a508de2aec24182bf13320b7c3e1839516260ae441884550e6620e43e485150e6e3b94297848108ee157c3d08107157623f452f8933117a15c2083c94b1c7e18a47018ccd0622028468d8d2919be339c62d82f90b5226bc6928d410c5a0dc43b482a91bde12a43c184ff02be11ec0838a4115fe18ec2678e7f1d9e39543ca834d072e2aec31d8d1b199a0c4466f8ce718b60be42d489af1a4a0d342e78d511896176c27a8221091e) (ReplayFast.packedGroup 6 0xa52037c2e300dd05866a883c682b3073c29a411581762a7205cce0f1caa02e2082c5a30de903fe1b6838106c903864698582805700ac2428ac481af0aec15f40cb9c4a1792063cabb0bb218ec2f840b99bde18a46fb8e250bca2a2a02cc7e1108901461528aae809b380c3148a6e80572b142418059005601340288abd018e27bc271855f05da1e6c59f80d703b2032c2af82ed0f361d4c271883f0e2207840ef84cb0f92190c4a180b9030211f45648b0e819715b441f81e103be1f244a187d901720a740c080cb08f9031e02c802b009a0bb427180d703c2077c035c7c914c9016655e802b13de01440268a2109062cfc02c8a17170228943cd806b0abe2ae405580c708961c5c2c48af6818f27bc015888f111a01345108a1f09062af40288b3f00b2204c2af856d05b21d6c55c8035144a1e6c4d1877f04520a7434f815d142e0a145c089d905da116c0c7818d0572046417984b9157607a429282710fc20fb443486b704ba1bb2035cabd005601444f7888f111a01345108a1f09062cfc02c815d090211ec5128b81110e27644098a1705da1e6c05b838914ca0d9415c82bb05e612e40828abb03d204542ae8ab904420db42fd822f15a203fc02b86ff010621f41eb404d809a2cfc1e48ab8809b120c59f804c80b3223c564404d958e0134561804503d20134561846f0a5e00ac5638045104205742678ecf1e16380c3148def111e01444468813110e395473f8abd0dc60b8c5c08f370f3627bc66f820900b22aec104820d041e2084561846f02ba120423d888f111a204c44386e305c62e043cd89ef07120d940e0875b0aba117c34f8ab913be0ddc1b680c702c20fd40ac86ab15a2046445381c500d61bda02ccc5b0abe15b434f82d91572312c01a882300b2077407041e990422b0c237815d0056223c028888d10262af437182e317021e6c4f78abb0abe15b422f869f05b204cc55c871b044202ac01a87c910461d740af84d1023222c20e0c62b0abe117a026c02b00a20af401580511e16380c3148def158e223c4468813110e395473f8abd0dc60b8c5c08f370f3627bc666831119be339c69880a106e22aec68d863b022a34a43b9855d103e34fc0f78d551572312c25483210f0616a44d78d25129e0f1c05d81e90c52380c6f78d31199a0c440508371157a2aec31d87731a3634a469f8d5509521e0c66f8ce7158e1b8c447888d1026045440f855d064216a44d78d25129e0f1c05d8e0f1c4a179455c879b08be27bc772869f03de083c3f0815d090211ec78588871caa39fc1718b811e6e0e241a9815913f6172c2258911009a38fc4ef81c0857b05747858e030c5237bc563888f111a204c4438e551cfe2af437182e317023cdc3cd89ef199a0c4466f8ce71a6202841b88abb1a3618ec08a8d290ee6157440f8d3f03de355455c8c4b0952088405583210f06086c2d489af1a4a253c1e380bb03d2380c6f78d31199a0c440508371157a2aec31d87731a3634a469f8d5509521e0c66f8ce7064216a44d78d25129e0f1c05d8e0f1c4a179455c845f1dca27bc34f81ef0fc20574240847b1e16221c72a8e7f05c62e041c4835313f608bc2e5844b12220ddc1b6804d1c7e277c0e08ad083d30cb42e1854d0ba614cc2ed8df70696077671f8373066d07060b08ecd023e382c6fb85db0ba6149c247853307950586099869f157610944b2828107ae0abc2c787270532070448441598aba0424104820f02ba223c44686e305c60e241a983651042112c4888ab906ee0db456881c50326071c08c80350a8627343ab8832822b223c3ad87c70e79035e59f84ae80a32cfc55e8ab90056014417682bd015627bc0ae88a10e5a08ec55d81e103be1f240ee804508b6250c3068a350fc2293410382f312420a742af847d030209440f482968197094414b4051967e01441f98dee80a300ac5638ab905c6221c15e8e03199a0c4466f8ce718960c842d489af157a34c40508d2b1a7e0e6c1b887691abe2a941ee862901761df472a8f371e162aec68d8d25129e245c6fb8e0b1486383c7128a191cc20f6c2f287a51cfe0f8c1f28d5f07820adc02887450c62035c293832d126e123c1c4853310ea2962062cd25129d013677c8efb0802100c029832f115e0bbc2ca402b958a120c015804d158e2cfc4f7811502b22ae455e86e3158611bc5338abb0196058406240cb957a1e6c16280ca82ef104435e839082c319240bb4159822a2b0c237848300562af40268ac714ce2cfc4f7815d018a1fac55d8ab9114208ec48e8308822b120c015804d167e27bc08a844b157a2ae45638a6715760c2c49e81590f362bec1a086450b16282424d4159927a2aec55c88a113c208ec1a086450b16282424d4115957a2ae45638a3b14ce2aec18586cd127a0d743cd8afb1392041c162833b10420314322816102b2162c313831f02290d76450815d07e6088411d845b018a2abc162800b06122b8415c82bb00922de4220829510ca016c2ab818d0fb600d44a280ec86832af455d86cd15c2299c184891b06772af455d86cd14ce0b1422087e114760c244a889210aae157414d84110fb61f1c49f8947137625142c582a90b22160a185cac70d9a275a184cae1160d09fe29c88c3058e0cea129c389013e0d92015c02b1589059e15c83a708b5035e6988341157900ae55c80d7058e))))) (q (q (q (ReplayFast.packedGroup 6 0x61e00f8ac1111a2b0c49e89a28307208428d40d9840e0fca00fcac30ac6061c56287670ee2170c22e864f0f8e007c51589d8803f007c116820d158a2b0c2b1865908ba193c55c8221015a316c17c82550ece1d5c3b6877102ba2aec06c8ab906e60884167848502ba057c02a87c9076a1b440c1846081b328f455d80ad1572172c1c3837308ba0b3c2f785c3030e2b0c55e8ac5090a1f1c279846908e6081c2268549017a0c6c06c8649115612f4345431b93460bec3eb8119085a1b4415287c9083e0c6c12744f3815a293c22e82b30c52380c6f782bb0572143c5628ee51586170c0c387c71a621cc40508371157a2aec31d87731a3634a469f8d5509521e0c55c83731cfe3b342428f0b0c02118479b868b0b6a0ed43248e5507d6268c3ad80310fae390455184ff0f2a054c3d987ab1e063bc449783e31cee39844fb8e251c1e02ec1e3894f1a4a266c013c9d109e5007e56185630cb202b455c85cb124211741b9822110420aec15c8c5b05f2170c167818704aa2af456287670eae1db43b8815d04362aec1798ac71e6e1f1c51e85b7049616d472a864913461d6c1288e410b56007400f82af00ce009c22086208b5739fc766850f149e0acc3148e031a621cc40508371157a2aec31d87731bde346c6948d3f1aaa12a43c184ff0f2a054c5618ab90b9624841b988211dca16ac2d286f90c3a1cdc4cd896f1a4a2a8c4a787b3078e02ec7078e2513ee398473b83e3125e3bc47818f0b0f5516ae2d584b48c932aec51e86150c9216ca32cc2cf071227f455c464f8c622b1a2b1c56315722b1c1698ac50c62119a2b1c5c10b862ae4056856305a62b143b3877102ba088423382b905760bcc10d822d047e2b0c16983b1157613244c084b901fe12f42a483f28c931c1c2d24563958614663b885c30b821f1c4c88aba88bb02b424d83731571095656287670ee205742b181d703a607545638abb0f9209545618a3d0c92158c55d81d7158e2b140ea81d302ba1dc43b387c904aa2b0c51e84850a3222344d1893d0c2a0fec22e4649958214640ea81d30f9202b417188b3157118ce23783c88ac702b42b18ab88c630ec415c82bb05e616e21d4c29507521b22316c8711299188614589ea8c270acc4dc4611923a12d2307c6db0e6e0332305c64512a913ce2798ac28c13254c10c43a38cb20e8a301c02b08c1180624283b108c117ee27789f88bef0ed422c44ad895a146a2f7c0ff1571179e09e813b15bd176e1d88ac485832484160847c87570eac67980a1062233345888cf489e32b142788a708a871a642a1420b82ea082a1fac37507e90ab61568ac285270a4c55d422f845e2b0224ec109093914de3728536879b20141e645c78f9e2aea2e2c9e515851306410835e8957171c25543fb88de0fea1d6c3ad15890db6171836c848707f4121437d86fa13020fcc88903f116ee5348ac08b7320fc56342f785ee2b021ddc00f0ef1076e1dd81db100116d6563868b1706192a281c6fb15790ad62818ac6807f0ad401f45ad911229ca00dc3790e39006600d8019113d0086010801d113d169e56283b10999164655c81190c3a088402a87cc8b1306740d687550eca1be22c2c03501990a7e14587f1053e2b1227bc61109ed15d631c8ac48ae30a0420f446388b22c2c231449d893a18222b0c9810b59147e3258ac5076e147a28cc64b158a0edc28c416582ca146a2aac78f08b1154e41083bc8aa3188430788ea88372b1420f8b050835153e3e489a68a871e4c34b8ab48a6f2aec51e85b30c2a1c0c2d2425992a602d212bc6d705e105f612b8259109105ee0be817b01990d761ce82b306b914be13683048a4f1b54259ca3d0d1d12ae39b88b4877f2b1c16f84b284b7096c1328860877b081c22d4301877a0efc25583008a2326d420a44af9302299c2574505957613de3c284f6856f39d415b44f791f62aea24bc497157513d601a884889e718743d741c38692070a264ca3d0f8e28ca24bc6d50f0a171222fc06301a510de08c861d032510c636a82970f8e1854475442985b604cc475442790861cac14d44259576293436e87c6873734943c68d410735103608c8229006a19cc0c643cd86421cc46738aa11a4e0f342aa8aba88070ed41d9883888032b1414383b30b910fee1038478878316ec1e043f9957a1e74413435b95862aec395835a83431cdc03183f68337066c0d083f687eb24441b98afc87e712141d8846087db0c7c30643db8c8a182a105c5350d5e082c2fe43d990322b1205cce03112602e21e5c2c713f50a4e27a829287930e742428460809b37bc02643c18e761ce4528437986f22ae21d6c3b112490e9e41c8373058e0d821cbc1d904221f1455e439590de278c432436d87120d921aec46f09910d2e4e8805886832b1c51d87c70c9507c603e81f0867713fc3ca4247848e144219bc1b30361090e1218aef10ad0cb62c78ae4861731c42fb8c6e85ab28fc16a42ad8fc228ec02c86010a821f1c156430993a2187423c42f18bce2d542f042ef95862744309893d08f10b1656282bf8262248a15ec24108190a9621b843115a10a1656386d5132908be16a84110a9d05ae1fd8a7682cb05ac0b241c1957a09040e04087958a138c043420f9e1616ea0f4c97f1df10776159889c838b055446641c1957a139409881f083031e74178416582ca) (q (ReplayFast.packedGroup 6 0x2d9c32e80ab09de208415d80af10d2217c55d86d51242172c5608a3f0eb601e432f865d015624842e58ac10eb62b1455d8a3f073a19842378461123a21c436a82bb0abe1204242848716ce13bc08c811702261f2418f82a300fe006c152832b102606a41bb87d5088214740d3847f038622f437e407980f20b8418f83a903a501e60c889210b96247c55d855f01fe006c152837700f22b043f681c904521a743fe81ed088101e61df87810f0e124c1618ad1089206f404a809105320abc03c84410c4a07ca1dfcac110d61ff422086b703da1a72032c65308de19840558ac509de0e7416d83bf0ec61d4c022822102ce0aec4a98abb07520b840af8593051e2bac0324455890e26320b5c91d091205aa21ec7a90b46198a217cd3f1aa90b2e56384e305961c421b7c9bd13862b4a04dc36f013510b66798cf50d761b045694405880a2b0a214c7910efd108e0558ab88833200c1f544058232187c5c386c2832704640c5408d880a2b1a045c08b011a064a1f5c48307d50fce159852087d70acc22c43c9957a1e742d1896087772aec36a85a48743187433d438b9a360a4a1b3c9d10d05039e073842f086a1aaa1a3c9c715c5080e67a8cf31a8e3524101874709a10d0614c81b30062071a19ac8670a550c6e0ce85e302f20a6a0f3c5f10406079a181c39d08c109de42f827710cd0b4627787f8859f2b1423d842308350a96490836484ab15e40d28572830324740c0422d80662134103818a84472b1424183b10c090806271843c833f1c2c0cf862283ff05742ba40fb8abe15e2076c82108b5016602c8841157101660ff8ab9015601640ec872c80b31f844e88ac5111a0b8c447861d0156016415c82870766250c24d8379096215043ad87c705de0f7c445873d13522af409984ef05b501660ff80ed0f1e2744446888f147a01640558a3d0442144c4be8abc80b3266455e8777052e19142a080591102228c27540ed85c607fc05587e113a20804562888d111e187451e800d045a156c2a0881f0962220421f801b114621ac076800d0c12088c2758abc81db222c07680ab01fa266411d80fb157903b6076897d157a13bc4a9807f0dee26143a18346845b1f844e88a3d0c3a223c3e38967158a1d6c177842b073a0b8c446822d0c1a222c39e855f08a62af409984ef036e0b6c243828b058108b651e8ac503fe02ac3ad888f0f8e0bbc1ce87e113a218744b3842b111a0884445873d08a62af4099851308aa06da111c00d0c1225f455e4201958a221c44682e3111e0e2420c80b706be0d9441082bb05720de44e887e1087e0d2c55c85410b961d6c3e386d9054e0a5403e80570b2a11b40a241ff85c62ae405f8201111e223432b86d5158a187451e80ab059e27443f080e308f2259c3ad89a9073a10ac09981fd036e186424387a10e7a157c4db8abd09de10a4145847d0582006c306882103fe0512100c88f01c61f1a0ffc61d0f0a28f436a884283cf18ec49a8abd0006080414c41cd8abe24743d485a30bc106b617984b8818b075c55d8d1b0189065e111850c82470a0419a832881d708ec3cd8214814f081c2438460804b2b14012845c806f138c1658366804b208400f80ad0ebe1db40ae85c30b822ae41b982c705520acc15c82bb0c9e08842e589fb124200dc3e4806300be25a455e81ad0aea2b0c0e685c30b821f1c55c822106e625a401b83eb006a007c2af80ad0b96248416389fb004a1d7c3b6812303ce007c2af80ad1572172c490875f06e60b1c4fd822112d21db401285c30b821f1c091819713160574053820704a211841d88518814f1f5c424886b10e2029c15880eb10b9029e05384d283cf065c25a41cd957a0a5c4ed8aba835b157c4e3896b032f21ac053844082470ac4312844f069e0c0c11981fe81d7113c18140a78dae257a01bc75f0eda007c2e0855f0b8602b455c85cb12420e1c1b982c713f603fc11080250ece1d5c3b8815d054e004c1da89a3006e1f5c3e380a70aea044c55d847d0d36094409983bb0e29029e0cb848708c211cc10383b515720dcc0538123122a21744ec86af01d62ae41578055088213d2075c5ff01d5029e55c81b7157610b42ff80a70549065e40581ad034a0502075c5710531029e07587bc806f2b0c237857507420abc40540258ece1d5c056815d1572088401889dd006e0dcc4b7873700c600943e48ac50c9e236c0ca8197092e0732012c0ad157200c411089dd06e62aec4b78737006e00943b387570ee2057423389a7014e0b5c1688ac7054e236c4d181970e2a07320c3cac7111a0d0200fc01f158a11bc0ae83c881931104433401f830e007c5608ac30ece1dc40f382df0191079e5638a3b0c9624f449d89a2813b027401dc2bb00750326562801f15822b0c0ae87e101b22aec52680c90c2a14d449e86310a3503263b3801f1582095455e875715862aec526864302ba2b1455c82cf01b21f841ad82210762061c24280ad134600040c1844107ea21241b28361006a0aec1ea88f905e60324342838b043604642c8822d047e06340ca8549033213540604187803e2b045618ac502ba061c2e180d903ce28843ad84790c2a2aea0f3c187158a0ec40ae85b903be07843e4851a82b3079c0ac42cf8552282a106c6311469061e00f8ac1158e2b0c3b38771030e15a44468255157a1d5c3b686491345) (ReplayFast.packedGroup 6 0x13cc145873f0e921e1c310839509b1037e56281e50cba15c44c68ac303fd02661d88b55157a0c0441086130cba157c24e862b0c46067c38585710baa0814561844103fe218a042cac501321e84562855f01be0ec4237808511be057455c83af03ae08a423080ff08ee12ec13c821a81bf2b0c15386130762138c06f8ac30fc22b140aa80d9065e2aea06fc65d11be1c4c0ae81d701be0fec30a8aba81bf116c23087c9090e115403f85930d3e15b40d481cf0e6e09244d284790dee13cc55d827b139e1d24569891901da218a04ccabd01320ec424284990a560fec56186151575026632e855f02ba18ac2b686390ae22b0a048c0510132285c5108a25143e2e04447888d05c61d6c32f8ac508fe19142ad829d13460ec416c854d15722aec01a82210156057407f81090e9a02440ae80ab158a0ec4242882b09322064295827107f6081c15c8ac30232201c179819507ce066410d40918e26024417981d70572216426382be81231d3455d87810f0e05740558ac50c260ec427184b90436024411c822b01be0fec103846f0a922b0c16180f30fc2186c0a180af109a006c31040df806a2b141d8818f081a118406f8487105a1a7c56189a508f2277c41d8a2f04de2192048c035076209c442c829b01220a6c103846f100e09cc56189bb03d902460c7840d08c2037c04884870902099c41689a483cb0ec424284990a560fec56181cf03ca15c2180c81908c6121c32e862b131909e623d811684df0a2c05741ed938216ba0ccc199036d050e2208493088a163c2b74109844202ac3f2853a810b02ac55c4051810a054402880d715710146042805114422aec0a181510212116a0a1c3fb08de1292042c05114422b141d8855f02ba02140ae80d71571021604284c70ada2af44cc8ab8821305741808ab8810b07941fd845a80a31d6c04c8a211702223c44682e3158a07b40288a9b157101461d8815d03da299455c80ab00a21834233836106f2011449080ab02ba042414e855b103e050c1de8a05090e218c41d85db04de021437989a3106509be59f834b002a0f0c1e2827904de00ac4cc89a310650d2e4c98ac483db057406b8ab881330d2c04c875b01c6266455c409986962884512888f111a0bbc2388657074a2aec27b84530f0a2ae42c788a3114e07b405584410bda0264410804488e3266455c434b95722af4447888d14420d2c17785db008a057406b865708e22aea1a5c75b06962ae40ae80e301ad0d2e3ad888f05c62ae40558a0b06c20de432285410696176c0228ac2875f0b7c1d7457395720dfc06845718b662aea116c099045915a61c485ca8acf244456d8ab88753203c1d443cb86e60f2a27bc4f71575158e5268a62838b12140e24551958e221c53382b48a6b138c2b3420185be0802295c46f02aa1182290c73700c627a455d445f957220e422f44298d8e1e04214443d887a2af228cccf319ea006435f8a828a27217457e450d9302138c3474303890a0c0a27ac66108c113ce55d86f70d0a1e1c22244eb876212e2146c3750519134e0b88520894b1854561449f957a1ea43158322857f157c30682bf0e2e20240ce844086d30de41b48ab880e701cc194449982aa1802232c2a908c902c600a8013016112464a98733052912264db8b5d0d4111fe154866688e318ac229445d827e1d0a142cac7110e0a12082ca6702090f661db83d883e3260453381f085bb0e2416e835e889f0574289444999be19e411241c99a360e6a0a1c81f0ab62b0c3f0822102ba12c4105884d0286067411d821b01fa2aec0ec87610e9a1e9c496858f03910cce3e8833287e311ec2408ad0877f11c42e943b98a7e211a00bc3b71302129415a4011802e004456383b907e10cc609985f90d350cbe5148ac285fb1dec3be89731c1d0b3e19085a88597260442c42bf8712183455c42878ac2092a128c2cb158106ee0dd86a6818b357c062891681871f2430640b38166030c197422599ce2a820e5c9a305fa0a5a0e4c44502810436084810d02421ba42a841bd95821474488860e835320d45114129890e1214329869e822f08ac11c8ad0815f0b1420d82db0266115204ac80f0ae901e60558ac509de0e7403c8365070e226404a82bf0566157c490882100ca2b141ce89990f4207fc42f89651319025656283871132157c490882100ca13bc1ce8ad1059e11ec310841d10e604cc098849f03961a944cc40798156126a032c99900ca2b141ce866108de1184241891d0abe121c03c849104bd019604a8ac5073a1984329846f08c2121c5b3848500ca04cc241855f0d3a103c094812f022e208415c82bb015e1f242fd8abb0546248416088130c5a09444ef844f158228fc23f81a10b25045e562839d08de204205ec0bd089e089407889dc812b2b141ce846f00ca04bc04a8117158a0e74330846f08c2120c2af84870cbe19740d48811104205ac55d41a9812a2b141ce866108de1184032840f025e13bc194807f0f92204208bcac109ba018c3e48810812b2b141ce846f00ca04bc17087c9102101e60408389158a0e74330846f08c20194207812f0cbe197405584ef1022059c15d80af0f9217ec2e5831f15760a8c24c8ac106620d944098a3f11ea0de44df4065958a0e742378811158a0194143828105160e74330865308de1184241855f090a120423d84870cbe))) (q (ReplayFast.packedGroup 6 0xcf2084cd490212351a19bc125024e151a190cac106e612ac26e8320858b27441628ac486672b0420881f6858b0d0c23c842b073a0b12190c4ab0a5e009a17ec7c70aa10b56349855d08610af6242839d0a550a7e77c8efb03d21aa44e2810284c71c9c1a6407180e206ca128c02103f506c62428155036106fe24283b1037d073e3c289d10c3a073a123c78513a20e82121c7810f221c8c37841f78b1622241fb41cf934a098c21341bf82aa1152027c04f066d06be1c282b30a0106ae67383c2816334cc0584121953204820cdca43068d02565608887012904866998d3b02420cc20c9c4df071e091a0b9cdf702e502c654c80b082ff2a64558417385fa0d2a0b5c2c708ce1fec02f81d30f91057e54a83da81e31ecc07841219a362a52011c3a5004504763c3869082272aec526814112ee064c37b40f7903a1172078c931078102c669d8320814b137c26a8ad0812f0af455e409585aa2b0203cc23b0f3607da032cdf70665014e1b38ac280831cdc2b940038996293451e8250800302c42af8097093a130c56087d500a22ae455d84bf0976128c2658491158a138c16f881d076211bc0008013014a057c39686d50f4203fc029809502260de41b2838700ca020c36287370342234403c828b0fce0ca400183450562074414c81c30f12010407884e080f3065443384f510d611040bf857f069d019604b849d1572000405284c3158202c4251872d05be2b1455d80510faa1e84265855f0026014c04a811306f20d9436a815f097e20741d882f1023a029416f80ff0f422aec36a815f0abe2b14271881d07620a2c3f38003062a01941e28079015e074407b8789051d04760ca86ef10ce2854220885904420ac4412828f05320a0420d4003958a110414d898b00060e4a089c0a5103a148428a86c501060c54220884b096a0aac23a4095812e0b7c24e84cb09862b0402887d50162157c00080131572128c052872d0f42014c0af849115762b14271881d07620da429085150d8a020c18a8441109607fc432828b0fce0a6c001817280a72c041b481aa800302c42af849d09862b043ea805115722aec25184cb05be00044078aaf0f42014c580819b0b1e06ac36d801b035e02b42f44053893a130c56084a3157200044078aaf0f42157c0858abb103a048404a816b08de124456284e305be0ec408e82bb0f920ea40898133039e125434e84f50322134435b840f0fce0654029411d889e2044490880a8163025c24e84c315821f540288ab90946132c248881d158a00042b38abf0356147439b80b1037e027c2b383890faa014455d84e305be20741d88001023a2854467824300ee0a2c3f3829f0f96020c55e872d012a1e6c18a84410536212c001855702e506fe40783ab037e1f2424c43ab95762ae4251809f0996130c560856700a206ac55f873701621cb436a80950a3a0e2427182df157a1e6c42c8441089e0aec1d481330756020c46883250abe27d20b9c173051e21e434e449d958a138c16f83b10002127415d81ac89431e1c3c08508893b2b141d8804489332b14000880f08de1992248cac50762121429544758fce0a6a238c9fd0a3905963e48164859b194c543409785522b141d88001157217b40528096801f003c3e8810e85930b341644465874a0f1a22fc2a1152a25e44d8445d8fae1b4a080c55f02021ffa22dcef9138a3bea22ac47508c9114e0528626889f12843064449851a1124666437199be0dc21a5ca93069625cc7054409854217c21fdca4307b72aa44ba432b89ce0b7c19543cd8cba276a1e3c7c900890ee622083b90bf90a361468aa1135e26b416743219a362aec4f983210c7634cc54a43c58e6e14520c9c22903250f0e4b18aa086872744495433d83660cf41a189a0875f2b0452686da83832af43e881c082ef23c4359817684cb138c09142618cbe1562106c26104ca212205bc0b7041a2b1a0cac55f03290eae55e879b0c45025e23a8096871b0f6c14b438b92ae25642584047808e29ea13cc279154226bc4d68aa686e3024467389af0892333455340bd817a2ae2051c09101450d2e71389f6868f389c50c43419c4e179217ec8931c2102ee05d82fc866702ec70843319aa60f1a190cd53122d0c1e1d58d2886030eac69542f987560dc2050c0a11a510b0e0508d2a858302841b842bf9306173a150c9830ba50a4e4c18d26851b0c842e6427b86421cc213cc2f90b9909ce3d1854282a305441a0426f879a0e2a133c1a50b11005600a845e84930ccc563415b82b61242121c1210c1508161e6829283f3158c56041f58a6a2b120f6c2b3060d0796150828c839f04b4198419f949224b2013c0271585061e08e81868333149c56340b185c202c2086c93d0219065624382c0831f090c55e41438d9607e2084c12708b904060ce834681bf194c4bd83a081330884227409185f21cc2047cabd1a6218ec217408593262b12028cac500a2285c5108a25143e2e04447888d05c6024404280ad0bde2d5455c81e50cba157c389809901be121c22a856d0266073c15383fb0cba2aec1c68ac50abe0ec408484e3076212e4243807f081214540d487370202023c27983f106ee0d841b28821101104263e4845b02b9037e56287130abe0a9c30983b109c6118c41087c9106201fc3628abb0e6e037c09981cf0c5610540fa86850ad6) (q (ReplayFast.packedGroup 6 0x157c1e6864500fa001c05c816900720edc5628485076a2ae4110800515820e7456187e107622b1c064884100fa001c1a183db079a19143b7855f0f3a007c36a8a3d0766113415d87c91462011c507888d0eb6216429282711066153425a80350536062c12e8a2c808f1e7441486450eb202ac5638ac30a1a1a3c061838906ae22542ef870900d2011c021824b006a034436b87d31065030e56182ff064a1f2c28986210afa20ec41940b989360f44502837f033a082a02bcabd146200b415d80570fdd01f6170831f0f9200b43f78057940a068c0a74007957200e456280051582246449083b1158e0d0c420839d158603243ac83cd0c8a29fc540876f0f3a1f8411080ab003e1b5451e83b30036183415d8a31000e283c3ad88590a4a09c42a685fd045a272c08c88d30775001e562803907660e7456183b1158e28f436a8ab91082001456080c90eb20d0c1da83db079a191449080ab0036030c15283770c1a113415d80070fc212140b4823d00fa0fb4321824b00ae110401981c7036a06e419e400798b6380c3148ccd06220b04625828d05861da46f78a31011e12a43c18d3101fe24647858a7f150218ec3f08e7f12c63cdc76683b70a1a1a3c289848b1dca295c4e58ad3000e0c2c2c080f102c6058405c8aa91a362a52064c039158a0e74561855f07622b1c0028ac106861e7455c83b507b61f8442082210156007c36a8a3d090a0edc0b487f70d160d1444680f500722b141d88ac7000a2b0436a87f7111a0edc1ce8ac3147a0d14345834315721f8442080ab003e248448c801b0c1a067c41088df0f02128406484a681eb03d43a984a101f20e241e880c3104220a41e040f98bbe067404187090e1a16cc32282d910ce1f2c07c8035089a0d5c20688f90b0503e624d837f140a082a07ac039158a0ec4563800515821b543fb888d0686007c46f40c993962132002cab904422b14055801f00720ec456386d5073a2b0c51e83b3076a0edc16383930b9603240b58373074e248455e8821089a1f243ce855f002a2254414819d0f7e17d407a800502460a6c56589d881eb088456181690366054421b82b1134a110414d825d096903c6666828d0526346c15f40cd88460d42064c423035d00e60788ab904422b1424280ab060600e4064816906e612ac066818908c103c600f830300722744064861d0f0a10c4560847907b2157c41083a308490326562864f10fd00e60b48ac5090a104c562803908022ae451882bb103100e60b48303158a121422a8e7f1bde113c36a80031dca333418882c108623b3472a8abd1a6218ec3b9848d1c0618a455c82210156312c14682c3011e12a43c1803905c60b7c16382e113923cdc5608e3f1e1621fc3f084ff10420d643e4812d036e0e0c57e890f01922b1455e8303007221fc4108003058e2b043f0844f05c605a4242845508620b843e4812d036e0e0c57e846108e60d6459a86d515721e740558221047a0fb407380cf008200d41d78881041a21c429284a10c81032662d8d1b1a4a34ec0b081151cc21e640a983cf069623e415083c51552047a01ccabd060610c46668ac50006113c36a8d310c762ae4188828d0586023c3ce855f015608840b4848508aa007c76683a901922b043f0846108e611a401c898109d2136c13880f1109a21241bc801b006a226c0674039958a12140b4846108d211cc01c830308623b34001844f0daa2af4698863b1572157c6668311051a0b0c047879d01922b043f083a9015608842468455003e03d40788643094209c207ac84d10920de400d803506ca033c02a8895066a0e1c07c80f508660eaa078cabd0daa110430d824b0d06128442b403986062af42468e030c52333418882c11a6218ec3b98def051a0b0c04784a90f0610c47668ac5089e1b5455c855f0f3a032471f84ff15821f8424283a902d2115473f8ee51caa0d341e183791e6e346c42681751a4a21cc69d803902c2193408a87951cc2054c78580f081932b1424283a9091a380c3148ccd06220b043b98def09521e0c625828d0156088473f8ee5003e05a41c985cb06e6316c4908387033a22542ef87bf104a020c5518d1b1a4a34ec0b08f0b08c211cc23480c909c6136c79b8a4108ce02e2064cac502460a6415880c90a21119e1508aa888ab081c230444f958a193c40c42dd85720b7221ac8250f7e0a62218cac502d218ca207c53f10910c0e5618ac502d20c0c2378ac287db13a433a43d1871200ec1f640c9851603221d4c82108c501c61ce815502621f444c383a900e20f42204c2f90ed2346c18343e18f021bc214fc1e908b60c3c14f41159bde380c314811487b700fc18f80be879f00c401a80f110e222021e2c90d03d2116c46985af0f020502132c8250f7e099414c43c380a22b0c3f08a3f0ace0e4c42a851315fa147450a861b10ae22b21e0c7cb10cd0eae21a8298874b3be477d8971087607ea1c9c09f0ad10e3e4398871007228ba1bec47306f90d9e204804c822328f417d410f852a152c088810e823f380c6fb8e0b017627fc27f8ecd1caa18a408f40f19d9a03c4561434b9d9a31c4637897901ea0d2a078ca8301e1079e0f3804c869f04e456f434d8712265a1a5c5f5154603c632680f0868f0f3c1f042519a760a4c1288a98868b0b7c17186808687223c55b433f858e0e24493433d867e) (ReplayFast.packedGroup 6 0xaec51840498c5a22da00ac03b07622b12007cac100762b141da8403001e0acc01f8626801f00ec5628ac1076a0ecc1d3855f00762b141d883b7001e00145638a3d00c5003e01d8ac5000a20841da87c9001e24745608373002e21ac024861b0882166412b8014809300145608ac509f200ec1d88ac71042003c1db839d002e28f402485b480c7236447282b480932a0453f844510e2001422e891d147a0edc4d2804916aa268c3aa876b0e0216cc0d281fd08d501260028a8114fe11144368a3d00920dbc3c083ba809321ac48e831b08821d2c42140438f8e0cba01dc02f158a206415d82b91461007e48e847c802f2474433400f805e001404f824100c629340aa803b0fc2003c56386d5110e2b14242813100ae0af403a8063001e001456386d5158a015c15e802f0262221c3f0803b149a090441082b308ba02741db83b513261fdc00b844d13ae1544151807b012e07cc024804300e20b54002845d102629fc54086d50fc2293405289cb000a29540178ac5048a04c424288870fc2293404f801f110e29344388445092620dc3c0887b0776186c235401f90ce254414588c9082e18fc1b281310482034c07480db01ce06c411382730d1205ec11685af0f02007a052c32f10ba0e3401c858f0e8e044c0a080350eaa14f204ec55f000a247404e828b0566018c0078005158e2b14410886710e200bc242815508aa0af409888870fc229341e582f708d60e0c30c409d805e172203ac3d9103217dc50289d71326189c197885d03e20a8c17b80490abe01c40ee8039071901c64908369118a11c200fc73f0de1003e00783b11589003e00788191589003e15982b9005e20c441087f500c61f8401d8155149a027c0028ac5090a04c427280d906f6114426680c105160f2c17b855f00e2001441080630fea055456280d9057200ec242802f02621394060801f0d8e1e1430e800f0a822734440407180e20e3c48e886680e301c41c1861f15fa11040ed886705d20da2038c12b00e1003e5268ac5090a169c272813113a21f84410883105760ae421f837b00ea0b4c17482f7001e0f9c1a3861e80eb18745268ac509ca108421282c480c70f2c56040578552071201cc81f08d61104207402f958a001455e803900ae0acc0aa802f0a36018a02bc005157a00bc01c806300ae24743ce85a3149a1b1c5628485076205543f081bf08aa060c2af85e1018601d40aa8abd0f3a1b1c002861b031e18cc341407588d603242f58263130229ac52d8133075a0a2c4338277092616bc08e4063958e299c1424057800a00e41c9805711e6163c2b381f880af2b140028abd0d8e00e452687e102aa03642af80570f0e018c436878107621214220861b00ea14ac3414075957a063c3cf836e80c708a40aa8ac5037e060c04f8881109a00d41bf865b019e18040728155158a060c01d848503260ec404f846908e6039c05283351246006c09682e880af00e45268abd0d8e015c01c8abd149a1b1c12540578c8600e456287e1037e05540c180d90882159c426403980722b040128005157a157c0c0403987262b02017cabd000a2b1401782b300722b045268057158a00bc0aa83f280af0f642a8403985661214363800500720ec40aa83ea80732b1c5338a3d02aa116420183b711221a3a017cac5157a1b1c002802f00ae2af401780050072207c031882106e602b42e089a700ea267a031c55f030100e6562802f157a1e7400285a3123a1b1c2af818105e217042e1803914ce28f45408a7f07f211743e382710a4a1bd40e5846b12a21ca430a830f139609d415e86b0807300bc0028abd0abe06043aa876b015a24742d182f1158a0dcc3ce86c7158e0ec416989a7057200e404e89810ac2099c23584410bea219c069828b00c60eb4096816480af2b042d680b90eaa170c2af805706ea0aa400285ad149a02b42e1836101a20aa425640d185fa2b1a02bc0570f8e127c1c64057958a2b1c1d880571042206202bcac71582293455e86c7000a055406c8057123a2af42d1879d15820bc40618a4d04ce11aa061c1790185032655e85a3123a09c4292846b01870aac44040b9800a157c0c0409d957a06042e080ad123a168c178879d0d8e09c4292846b10ce0aac2fa87f105b2034c15380630a9d01d616b8ac714ce011e3e38198805f2b142428abd0d8e00140238075158e299c04e89d7076e00bc4108462805f157c1db80050fc228f455e8a67013e12143638155057a11541c9802f0c361a0c3cd8856805f001444382f7127a24ec3f08a7f150228f455e86c708822bf44408951121a00d405c8abd000a14fc3cd82970d2a00ba05cc29b08221fa437081bd04ea251c11488d30df902761c98ac080fb1ae41214075958a0ec440c82b90139015e1258abc809f04f41964047813e17b201ccabd050e0f2200fcabd048213940988155090a07043e8807500f6013c08788f6800b00e456280051572001e055839d158618743c283b1158e1b5451e83b3076a0edc01389d10fc21f5c56084ab0b960dcc163832112420e241d3831301c61f2412782a300be082432b82fb13522af40e783bb0e5e14dc382814b048d001601c8ac5073a2b0c1d98485076e05a455c8221000a2b043f08057157200e456283b5000a2b041ce8ac30fc2210411080ab003e0ec45638a3d090a0edc0b4879d0686)))) (q (q (ReplayFast.packedGroup 6 0x21c44a0898b08c2057204bce550336032c01f83e30372037c71f8a90804f0c441128d1b1105003e0138abd001e2662048c33b00e72304033c3e3007f054c060402790822b140138ac100ce1f840558113158e05a4242803f1042145c4288a05076e0cbc24d881f0c8a0dfc3ad858b0f8100fe73f80271582019c6f7800f1a36044c563863b1c7e357c04b8ecd007e221c17180591caa02fc6668e0309ae2664188862918b634c405080d304f210bc4418aa501e227cc08a897504122a3c0a98e5d01be0f8c7728072807f37bc0078d5f1a36019c0138c4b04f6034c18680a102262b0477280971d9a39fc0b480ab028218ec71f8629007e044c56386cd004e2b0403380970fc202ac51f8169001e18744be830900a627441db843f10fe0f9c15d8619025a0c7c005823b0442085201fcccd09ae2664450828d18b634c4047823f11062a944f980bb02e6019406483b701ce39541048153012205a401f81b48123380c4ba8a8f01210326146888313e612146f78169091a1184701847308d225d455681bb151e28dc0a983e3017203043f183a506ce1eea063c95b1339024672e80df07c601ce06081c50171019e56280971585009e0b4800f06e602ac09881d30552074c1598e030c5237bc0078d5f0c7605e462d809105720aec3048d3101b60c343c1882102262b1c0638a3d015605a41cb8e7f158a12147728d1b01420af44508a03011e3b3411d823f154a27fc0878e550a1e172c16381f90702054c01383b708c2115400584731426160413880c107c606e45498e4111522294126810a804f2b1415e8ecd1cfe074c1598e031bde003c6af82b9057618240bc8c5b0122346c050808f154a27fc314863b1a62036c1868783021e143c72a81f902a602ac09582c7114208ec0898ac7018e28f40b4839706e63b94039897513e6220c13c8ccd0abe18744e88027130a11e41368e4100ce04544ce80c880e72b1415e8ecd1cfe054c05585cb07020b1c00788a1047e05a450180c706e612147728113158e066c07281b91c820f8c3f080c1004e3be477d8581087210ec239819702a2118417a899307fe0ff40394131957a086409881d50f92126a106c99d1cba0f8c4ad820c821f074c159800f05720aec3048113158e299c0558169072e208408741d381560dcc24d40c79586025c562404d9caa380c04880db061a1e0c0fc815304f22a9c28389f312ea066c0dc83e3017203043f183a51cba031c02681d284070edc07341db98b609e4128417986e605ea087cabd087a157c3d486950c4a043a073cac714ce076a060ca0701ce0302072c50f1caa066c0dc83e307ca2a3c072414b87c62a3c0bc40c98f6606e406483e304062942072ce5d0fc602e2060c0e50182052a0bcce5d02f108363f180b882f31f8c1f280b98a521edc0648a510172039410681790bb9080e05c8a0701c9034607c80d083e70c0406840f981f20c020d5c1ab0601061e0c38e5c82bf230406f8e691cd6256c72e890b1362057c5474101923a04020ddc1f313a6082a0b1c42d120e1e2a058c1bb0d3500ee526839f080d00160b1803b016209bc6af800519bd02b6090820302c1029644b829b0c4a1c8204ec3e307ca1ecc0568a51140e0394052400d801a027207cc27b01f205da0d5c371012206aa106cf05041d030678180c081cb3c0c10740ad9e1602b2064cf0b0191032e06580e484170d04072420989fe03920fcc0cb0f2907de1a0879483e70d043cb405780ae28420f8ca991421074e5218e4a8353161455c41a7834e2aea0c7c18f158d055e0e9815681e30f74078407980f206a20eec6d908d9076e56386cd0965053e5638a3f0d9a053a01dc03b02ed073e14483850bf5071677c8efb12e22a7a0e0c1d303aa0f1a0dfc1e103be11920c6c46f07de06320dcce550a1e23020dbcac1147618f20dac483056610640b781b083670e7429641b1870a291a0d3c61b034e16920d7cabd0b361c9c28141a3897a13542754117822e0874568417982f23b32082c1051579034e05080d28027056c00985fa8327008447e40638ede018c409418f94760bf20c5c38904fd061e1fd8e4882df05bc2fb40cd858e03320c1ca610e2506062a483f108c105ee163834c82f3133c562417784f611220a2c1450531053e5638a67029d05ae5638a6713ad0596180878c82ab0a541648a1a829f221c33f40679582019c19c830480932474024414b817229420a2c28104d5050610f89aa8263074c108412b9242172a08fc487036d0476187829a82272b1400780ab02d2146c15d82b905e6088410b410f8a4a2542085c50b028903e64b1822481eb397419b8a8e8077258c01d400f801e2b0c15e8ac481e3380c314878281cf24bc3da40e59cc21e6206fce611cf1036e160877281b30be43b940d385821da2068c2f90ed1032679b85d681833cdc39d40b99e6e1ce2056cf390bad029679c873881471e1406f404f824a013a04fc8ed02ed02760098452812f0554319407b83ee2b0203ac263157901c602b82be80c7042c0c34057851a0a4a01dc0a3154100be46c8586802f13fc3cb40158fe2005a007c03b002a003c56283b507b500561ce8ac4801f157c01d800f002a00145638ac508060ed42428887076e24742d68a4d005e1f840aa8057140a2174197838d053a00e431382f6805f00ec56283b3005e) (q (ReplayFast.packedGroup 6 0x1a9200fc005157a08dc562847f001a075c0ae80ab0442086c11d802301422b0a006c005158a2af40eb815d0156088410d823904560ec4169837d034603fc0c04005800a0acc55e80ab158a120c110815d08c60ecc006829104b10036562800506ba2b0c56382b3001a01bc0c681ed0906118c1db8abd02ba02ac51f86d50a3e28143f086af056a09f442e8a810ee21d841d9822102de007c56380ab05061c7c24d401f839e13c41c2855f093600b453a867d127e28241ea84c50d9e09a42c583550dae17a2006c00503da2b02002cac7001a2b0451f818d0daa2af40558ac504420574057815d04422b140068ac1031a2b1c36a8abd015600141ce81ff08de055c0e083c704360a8c2c9807f05c2018439b849700c601e2002c047001a2b043f0815d04422b1400f8ac7147e2af405580050712020438c80b503aa1f2416883530cca19f414e820709fa062c2c581730f8e217402140059d9a3b9402386291bde007c72a800d1c7e2b047018ac7031a003c66f84091a66316c1b88e7f02ca12a43c18053199a2a9c68d8883015a27fc08a80cb000a042403340058c5239546f78e0313fe38fc08a80cb02a62b0469980a900e604e42478adf189600144ba80f101be2a3c10640af95860e740ff846f02ae070423080ed078e02d410d82a30b2601fc170806104761cdc2af80af025219b428240af80f2197432f875310261d6c0e887d5019901e62af823b158a0e7455e84ef00f208d404589df05320a3c14080ae819b14840d0801b0c5a2c0412d829a80cf25c40af8066815318a46f78e03024a04f42998935067605840a9811511820f8c01f80b90a321f8c54a81868143003c2af8ac10fc228fc05586650936081c050861b10ba1a0c1db823303fa24e2050c37f0abe2b043f08a3f0156010c171888d111e0d7c0518921103e09541dc404386fe2b043f08a3f14122bf42c5804280a71e1430e830901c61092023c0ab0bd9007e0068ac1158e221c51f8abd158a007c563800d02ba08845608887147e16ec562818d157a02ac00780f70fc2011c1ce81ff08de055c0e083c701da086c151859305c2148411d8813003602a2023ce03024218a46f7800f19be10240068ac1158e221c625817702ca12a43c180f7008e05741108ac1110e28fc2dd8abd158a063436a80ab0ca61e140298ac3073a07fc237815703820f1c076821b00fe0b8403480a1046208d2023cccd02ba088451f85bb1dca2b140c68d33157a02ac76680cd10420ae415d89531cfe346c05a821b1106316c11d855f123a044c12f8331101627fc023810912e22aa40aa40cd958e0034090815d1582221c51f85bb158a063436a80ab001e19941038119071219f42af81b7118e233c46589d7019a11f200fcac3073a07fc0ab83c70b2606842af88cb003d014e0c680531042036a050c55f123a11ac0504121815617b2023c7e1158e03dc44386d50072011c05387710fed036e56087e101ee221c51f85bb13a210fc2af891d0b5a038c23587c701b500e62af891d0b5a00e405141198fc203dc51f87a10abe24742d6825f0146170c40f8039144e2174066c3b7098d028e3e3832f052d014e56087e1110e28fc2dd818d0daa02ac3c2861d13a205743328221031211bc0de805311de028c2a28426801b003c66f8abd001a0f2c62d837102ca157c0c687a10156172c490805f1c062b1c2048d33158a3b940668def0c5212a43c1822102ba00940ce814910420ae415d87c902b6264c5668d1b054e39fc5618ecd110604845618a3d0232038c0c289d1092e163417d4121999a2a9c086887110d61aa43c5893502422a544ff8197955203c2086cac50c4204320a4c0ab06e6126a086c98b0731003655e83cb0abe06343d080ab0b960c74490805f158a057401285df11d2239c46e8195003e07fc561800d03321f241db8398808f24743d0855f0bbe167c56380f710260674220846b0c22153446b88e3008d0036012891d001e1e842af85df0b3e2b1c07b8813033a1ffc0558665040e11bc459800d05c6043411080ab001e05242fa84c7032e0f52086c19b021a271c14b84c7053a264a0cdc29b08d61f740214197805a264a021c81f008619120c6cabd015602620bcc7e3056e39a47358a5d0f6224140f3417586fe2b0451f8ac305de274402c8a090c7e1b3c2c58645055900a60f28029063d047646083e30079040e081811c82e71cdc0d4403d807a2b120b4c10912e227cc0aac975012f38fc5498ac103762a3c04b803f0c6e22fa062ca57020502fe2d18a6711a901ce29986a900e502ee70189ff12ea02fa01ecee5025900a601e802880232b1c0eb83b10842120c00882e70aa9027601583e90eb901960078cdf035638fc5638d5f011e0314552806512ea05cc05d80df041602720a8c8e108ad05060ba822e81eb3b3c56284cf1dca37bc03281b301e1037e71f817312ea38fc56088c101be03d42994015957a1ea42af8525002904ee0f88057004204ea072ce5513fe143c4ba81f70c52039209dc93703f504c625b8154825b2b0c76784cf007d044e66f8aa7077e179c22f410f83b624dc28340f19bde380c31480f0821711bc0c6860281e325d404b40c586e20312052c13f0276049c3d480a481b7077414b40d38442057439680eb107903262158878818b031439640bf8c52025a050c55f158a) (ReplayFast.packedGroup 6 0x3b9468d817701f2220c1cd816113e6007a02dcac3158211fc0ae80ab0cca0d4c1038042803f25d400f80ba809b220c1cd80a8808f003c002815d01562b1423f8d5f01321cb40ec801700162b0456187e11d9a2b1c3148e031bde337c31d8d3101b20c343c18a6702d6221c0d783b7088205dc07c808f154a27fc023804d06f2010c04a8553007501360558e7f013234c43968d5f158a11fc3148def1dca05741108e03017e126c12982bb063e0c6418b805b00ba346c20a8883090e112c4f989510fda25d42ab8a83012d011e5618ac108fe00140ae80ab044203ac0e680a10abe019c48e816d1042262c22a88808077029c0a3400b802e2b1c055872d03b20264002815d001e0884075800b056218945708859062a260404182c7008e11bc0ff803a808f02ac39681d9000a057411080eb0132002c570885913020ac41b98ac7158a2b0c51e8047067e00c4303404780162b0c4b88ecd01561cb40ec800502ba003c11080eb01322b84562847f0c52380c6af8def19be18ec69880d9061a1e0c00b8ccd126e003455289ff062208947728c5b154e141c4f98e7f01e100ee2af812b0d3a11f44ef828b0ee9002e1b9800b02f605742378ac5073a11840558373017e1cb40ec8099000a0884075855f0256262c40b84410a4a0a2c157859700ea26042f0813305b62094147400b86e605ec7668ac301562b1423f8373017e0b1c2878017199a18a47018d5f1bde003c66f80050c76026469880d9061a1e0c7728c5b02560dc40d5808f154a27fc0058e7f1a36220c4f980f10a32312c026400b958e02ac39681d9013200140ae822101d6299c0d780470406002a00fc0c70149005e055872d03b200140ae800f044203ac00f8ac1002e185c392806d0cd21bf200bc01f15822b1c562815d000a02ac0468389002e208440f881d0cca0d4c33e846f00762b0a00bc08d158e007c5608a3f1c7e2b1423f86291c06357c6f7800f19be001431d80ab013234c406c830d0f061cb40ec815d044203ac00b81ff073a346c4be83071cfe11040478aa513fe04540628e550196032401e83e3118214cc35685570a8a15dc2e88862802f2b1c00f8ac1147e38fc562847f0c52380c6af8def001e337c002863b0156026469880d9061a1e0c39681d91dca08845618ecd13a21f8402c8e7f087e03e4299808f154a04544be8017088201cc0578e54819328fc11080ab13a21f8402c888107ea19dc0b985bc818b1104443895115e6002c2ab815106320c5c06487da811b007c5638ac508fe00140ae80ab044203ac04688210cca11bc0508ac2811b003c055800502ba08840758ac501321cb40ec801f011a39546af8cdf18b606ac0478aa506e238fc560847f0c52380c6f7863b1a62036418687831dca03342678e7f1a36220c4f980bb12ea3b3c06280a4819b2b1423f8629003e38fc6af80ab0132003c66f8c5b0356023c55281151bde380c4ff80050c7634c406c830d0f06057411080eb0e5a07640468e5501962b1c5608a3f1dca2b0c76689d10fc239fc21f897d00e503164e887e1087e14ca046cac1158e0574533816b039a0c8c0338105035e0edc2a28729011a02fc076837909f9007e56380ab013200140ae800f044203ac00f86170c4a01b418a86550ca219ac066401f86e605ec562847f018a02ac1b980bf158e18a47018d5f1bde003c66f80050c76026469880d9061a1e0c39681d902ba08840758c5b0abe04ac1b881ab011e2a9406d81ff12d61104437801f1472261206dcac508fe37bc70189ff0abe02fc5638d5f1dca18ec5618ecd13a228f473f8d1b130a220c22089f3096a03c407285b10d5239045b9843e819b157c2ce849503fe044456140c581560dcc05f82c7158e1cb40ec8099000a057411080eb14ce24740d78af3088207fc25a8ac311b2039c1db800a817f208424d40af95821f844e88881087e02b601a841103790296314833b022a23040a5408d923a157c02484ed08d627b40ff868d0d0e15142f98443061e2b0c4ea83a0810305e44e987e280f3346c0bf4067958228fc44385bb123a02fa031c8770ee2053a023c6cd14ce23642d184b5014a110201dcac10eee240442a401f8abe1ea4366872701f606942cb82710b7e2984062400d862208941808d1b0735001655e800503ae2b141d8808d157a00140eb815d0156088410d823904562b141d882df01fe003423b811b030100360028abd03ae2b14272818d0762184c11b847f02ba02ac110821b04760034560803b003e208401682df09d603fc15d82b900a21b54007855f047208ac56187e10072018c3a980470882019c49082a506ee18fc1fa81810692029c4c7886480cf2b14310898b08361184079854880c72b0c0eb8ac509ca0b7c27586130abe05740558221043608e4115823b0762018c49082a506ee18fc0c0834901e60cac4c781eb023e0f5a031c1d7158a139416f84eb0c26157c0ae80ab0442086c11c822b04760ec44058487014e11842a480f308361074310812f08820b9439b85c480c324742af84c7077a008c23e8ac30fe21fa43f0825f02022a5c0ac89a2808f2b0c0d380a706b500e6560855f0156163c5808a09054900b65608051001e157c2dd891d005a00040ff8046805b2474007855f02ba2b0c3f080f704be202c05380390c3600b4341404784be202a016c23303fa))) (q (ReplayFast.packedGroup 6 0x7415d82591a6220843148e031bde003c66f8003000a0f3406880f902ee072425487831cfe2b043f08ecd1caa38fc772863b004e00bc1bc8359109a18d44258207011223f419d803d022a058468d8882807b0e2472a8ac700e6230429f83e30eb600fc38f8077133900be5628ac7001e001c055822102ba005c16e8389003a0aec12c8d3102ee00bc68d8882805f2b145638007002e002c1c4801d05762b0c5608a3f000a000c055836d139211fc0078cdf004e3334167801f088208840ae82dd04b234c441086291c0637bc06880f902ee072425487831cfe1f847668e551c7e3b9431d816113fe045406580730272123c01081e908b6267402a8033121e16bc081807c804302ec5548d1b1529007e0038ac10b1e02ac110815d002e2b145638ac300160b741c4801d0576096441087e1000600141e68a3f0d8e03ac2af82711302298452b802106f20d6432385950af6223c4468a0f0dfe23fc4d188130852067c00f4021815608840ae8017158a2b1c0038ac300160b741c4801d05760964002800f01d6000c363827114c211fc66f8ac1147e003466682cf0b1e04f469886291c0637bc06880f902ee072425487831cfe3b3472a8e3f1dca0db436783f7121e24340b180791a3602a200fc39515a50076055805b06c5005e00b8ac508fe001c5638ac3000a003c0058c5b19be000c62580d101f205dc73f8ecd1caa38fc56086291bde3b94701863b00a6333468d82cf027612a43c1801f003a00844ce817f02c227fc08a80bb019601cc1a78204804f2b0c3f0830900b22744071893b156e028a00fc6291c0637bc06884a90f0607ec47e80710676058408a80a500e625d42478204802f001c56081250a6600142cb85e7158a11fc5638ac302ba003c055822101d6002c62d8cdf0006312c06880f91cfe3b3472a8a3f1c7e1b1c3148def1dca380c31d8053199a346c321805700e21d5c3ac87870952058429181830f06045414f8090801b18743c2804e80172b1c0038ac1147e0014001815d0442154444383b70b76002c560814f0ee2050c3b78ac7110e28fc05583cd0fc2063c322855d10b602b429e400b958611bc0ff80ed0091001e001800502ba02ac11080eb06e6009405f800703fe05ec005400786e605ec003400b8abe04ac489896a800f003c66f80050c760574055822101d62b1423f80030016003469880d906e600943148def1dca380c62d855f02560dc40d5819d112a023c25487831cfe005c0038ccd154e346c441816113fe3b345618c4b0f7e117c4ce8196802f0574055847f06e602fc095844112d6029c3148e031bde337c06c84a90f063b34561850f1caa2b1c1108c4b0f7e267400b83711a36220a00bc16113fe07e4078803f15520f8c46081151c8222040b984971a363334089400d81560dcc05f8025158a172c02f83cb1242157c0ce844102920aec3e489930219002e0018025000a0e4c43b4003958a00140ae800f0156088407580990e5a076400583b101ae06fc0f081df077a118c26386651586120423d8473001a0ac4069862510b2078c30d89810106000c1268737002e02ac1b980bd0261005e56087e10d0608cc2af869c801b02ac396800b037e3b345618ac502ba035c33283b108c6077c0f08d5f08fe37bc0078cdf000a18ec04c8d3101b20c34772822101d6380c0068ac1149a1f8400b8e7f003e05740558ac50e5a002c06b83b1037e2b0c0068ac1149a118c27d8195005e126a00fce5505be138c27d806b032a126c4908c5b05160de42af806509fa095401a804b1339005e0068ac101561cb40df8ac302ba035c1d883bd08fe0884109805100860d82006c15d01ae02ac4d3400b958a11fc3148e031abe37bc0078cdf000a18ec05580991a62036418687830e5a0764772815d044203ac00b8ccd00162b0471f800d073a346c183808f154a007c093893715c2009c72a89f312ea39fc07a80a500ba042a00fc00b1c7e2b1423f8d5f015602640078cdf001a005c0ae846f1a360c1c0478aa5022a37bc70189ff15820e74230802b04da03b426781ff158e333431480050c7634c406c830d0f061cb40ec80fd1dca088400f8e55019639fc0238c5b01ba00f400780050c763b94562847f1abe02ac04c8d31002e33340058ac11c7e00340ae846f1a36337c183808f154a2b1c00f8e55044228fc73f8629022a37bc70189ff01b20c343c180cb0e5a076407581250e4e163c32182710a66160c5308a571182029420683e312ea04b44f9838b004e243c026403d888225ac48c891f007a042c01a80331102243c02089571396038201ececf007a02ec1f189f31182064c013405d80621932026c90d0859011e31481151bde380c4ff8cdf01b20c343c180cb06e22a9c441815f13e60f8c4ba83e5017202945478e691cd6256c72e890b13622a54040401f873a057423780ed03fe02ac39681d90132001411080eb14ce06bc062400d8016005c6668ac508fe18a47018d5f1bde003c66f80050c7602ac04c8d3101b20c343c18ee515863b3400f8937001a2a944ff8e7f004e05a200fc00f000a02ac562847f1abe026400b8ccd00162b0c76686291c0637bc66f863b1a6203641868783008e007c72a8e7f1c7e2b04562847f1dca337c68d817701f20b3c026401f9cfe395471f8ac508fe18a47018d5f1bde337c06c830d0f06) (q (ReplayFast.packedGroup 6 0x2cc53c4013958a002c5608ac30fc2293400383b1000600140ae800f01560884075855f00262b1423f800b000a05745608ac3149a001c27182df0fc20ec400180ab044203ac0288027014200e441082b90576110457481ad002a0ddc1bc83f50e3e0d5c019820708aa029c0e38089090221a40e1898e802b03fc2af8ac506ca0a941c38809131618840538461083e220423980f3006a060404980ce8027193c26384fb09361c5c1bc82550882202440f881d03961974506400980122b14561800b1582293405b80128013001c0058ac1158629340098237158a1f841d8800500061b1c0ae800f015608840758a6700a20f340d784410012001c0058ac100a22b0c5268013158a11fc3f083b102ba0de402d8043012a208401d4009802e00544108645003a131c2d0807b0286162c49080090dea1db429c87230d3e243c04f4015802a254200bcac1149a155c2ae83330f8e0e3200ac00b158229340098ac508fe1f8400383b1000600140ae80ab044203ac4f689e3014e22040a08035121e243406781bd0722234c074853107c1004e0058ac1158a001c1d8800308fe00140ae800f01560884075887700c207342af891d0b46208415c82bb005a0bcc00982ed0b762bcc23580a70185004e3638249095e0bac00a862b1345002e0058003004a001c1698373158a0014363815d0156088407582b1002608dc0838859006e260420589dd067d004e15888770abe0a943ff85df01060992005c00700060094002815d01560884075839306fa0b4c1b98ac5076221dc2af82a50bbe06742718441017e020c4c5862108c21444193832908d20e1c05e4007800a000c0ae800f01560884075800700162b0400981ff027e049c2af89c70aca1d4c2e340138016003c66f8007126e000c00282cd199a0c441128ac51dca088470180ab15863b344b8861b059e004c03c847f1bde337c49b82cd199a0c441128301059e07c431d816113fe18a40f984a90f062b04563815d0abe39fc04b89751552005c09f81270d8e03ac38c80b50b8e07543ac87530f9207bc1a987f7098d005e6988d1b1529004e562847f0c52380c6f7800f19be001c49b8003000a0b346668311044a07cc1808ac700162b0c62582cf03e212a43c189711d9a38fc56082b11dca0574055822101d618ec62d80630abe395473f80a1001a34c4087816113fe045405d80cb155200fc2ec83e301de2974460400d85760ae4561861b0fc2003c00286250e4a04fc09386c702ba02ac11080eb0b06171c39b87530b2607bc3528085014e08cc2028acc80170f2c0018005001a001c012837305621b1c562815d0156088407580630abe0b1c09587ff0bbe1efc41280830532002c1658122801b000c0078005000e189416682b1158a0574055822101d6004c23781ff073a03b41b980ab0abe1a74163812b12da277c0068862802739041c9800f0abe001c561897100060014766802519be24dc1668ccd062208940f98301158a11fc3148def1dca0574055822101d6380c31d8c5b10ee2a9c72a81f10a1e04ac25487ff0bbe1e0c041833b001634c42838161022a06e431780c11cfe0f8a006c8730289002e1638373000e0ac45628221015613bc0918434800f2b1400b839d02ba11fc23780ed0016003c0ff8019088220240068045057611840b3800700060014055822101d618ec66f855f10d20a2c0098d3101b2006c329848902520a6c338866f02f9006e666817701f20b3c047801b1a36220a00dcac508fe18a47018def09521e0c73f8ecf099e395471f8ee5006205844ad89b1004100660078cdf000a18ec055822102ba2b1400b839d008a0aec2378167003e096469880d9000e2b040928533055e0034230800b1caa2b1c51f8e3f00061b1c23f80eb0abe09c403a801b1cfe2604666817701f20b3c0e4803100f2006444f828f005d00c63148def1c0600c200fc0071582049429985e7001a057400b846f158a0e74230800f001639545638a3f1c7e000c23f86291bde0014055822101d6380c31d8cdf18b6157c1b881ab1cfe312c0f9881b0036333409d801f006312a40b08783022a082408e401b8f0a04a4336804e801b2b1400b800b158e001c5608a3f000a000c363801b001e000c5628ac7000e00140ae801708de0e742308045057603b40b381ff158228fc055822101d6003401e8259021600ac01883df147e003415786c70abe09c403a898114c2295c099887905160a041ca886908fa0a642e8808b029a111c34f85090b5e1dbc3a989cf0d2100f60018ac508fe2b1c0078007000a312c66f8ac1147e003466682cf024a14cc2f382af01a203e40bb8e7f02ba005c237839d08c2002c72a8e3f0d8e18a46f78ee5015608840758e030c76316c09d84a90f06007c0b080a512ea2aa401e8ac10b1e00143938003079a2b141ce80450576057423780ed02ce28fc36380ab044203ac0e0815b05460b8403f80690b0600e43a9840d111a0b6201ecd31005609c403a85d907be2604017889e803711041ce815d08fe11bc07681ff10121f8402282bb08c2059c055822101d6157c4b58869051600f4009810b005600d401983df07de220400d819112920b8c1a2850d0ede21e4058403d93a204a43378880805f0a0443c401f9a3601c200bcac508fe007c22080ab0442057400b8ac7000e2b0c00582dd0712) (ReplayFast.packedGroup 4 0x55d8ab900020acc562848302de02ac00780090006001c28b81710361000e00082b3158a120c0b780ab0006145c0b881b0800700040f682b3000a1ea4562848302de2b0c001847f0141001e0558001070a07b456082b3090605bc014867d147e01bc561800700061f8442a8a05076e0cbc289858b0c8900261c281ed05662b14241816f01562b1c00882df11720ec427184d303ea021c11181350fb20dac38780f3026e0f4c1bb809a8007000415980ab0005001e00082b3090605bc05583eb000705c40d84001801205740038023158a193c007855f158a057400383b1001211bc230847b0902008c41081ff037e11dc0058ac100060014055822101d600040288ab710260b7c08d820101fe1a7c50682d9022e19bc01a809c801300240058ac11586293456280070762001400186c702ba003c006864f098e092c3a989c6801b003c0ae8005015608840758ac5000e0ec40058ac1158629343f080090c4a186c2af801300061b1c0288a15143a2adc42c84c904c20034263401390ba269405389f080132b1400980b701562b1423f800700120b7c00983890982002c5608567046e138c56187e1149a0ec40ae822100a22b6c367864715fa05d42208737040e1154015803301aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400400a000000080009000000004000800088000000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400400a000000080009000000004000800088000000810200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400400a000000080009000000004000800088000000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 87, 91, 107, 122, 156, 159, 175, 205, 207, 218, 230, 234] 0x4400400a000000080009000000004000800088000000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
    exact (j13.mp hpred)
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
