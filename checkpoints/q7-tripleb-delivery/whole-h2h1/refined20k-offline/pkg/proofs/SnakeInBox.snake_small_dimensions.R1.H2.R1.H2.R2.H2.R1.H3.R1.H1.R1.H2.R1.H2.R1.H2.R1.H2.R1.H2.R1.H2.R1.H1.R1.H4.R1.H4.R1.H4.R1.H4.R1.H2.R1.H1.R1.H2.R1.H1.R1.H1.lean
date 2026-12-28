import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2844e89b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61d439853) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d632c5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x120890)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c638a7)) (.fork (leaf 0x19626c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb956b236)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc5588b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422644b889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd85a9248)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21a432829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14622c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb155b2b4)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x105e04406))) (.fork (.fork (leaf 0x107147) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xd159b244)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11620c05803)) (.fork (leaf 0x16629451883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c72869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e88c)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e43b859) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x144681286))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdedb624c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e6394718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13783e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1be36c6b8d3)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2644a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x10315d) (leaf 0xcd593242)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6b056)) (.fork (leaf 0x1c22844e899) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11d80a)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2b45288d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdbdb035e)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61bc35863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f47a8ed)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d239462865)) (.fork (leaf 0x15226444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb5563234)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc32855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45582b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd4da2246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3646a855)) (.fork (leaf 0x108a0f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3b47586b)) (.fork (leaf 0x16224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11f88e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de3ac578ab)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xe0dba372)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f23dc6b877)) (.fork (leaf 0x13a26c4681d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16626c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xcb58f240)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4f01e)) (.fork (leaf 0x1822844f89d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1de39c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbc5712e0)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xda19431825) (leaf 0x12581a)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 123 [124, 107, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 4 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e4748d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3a4728c5)) (.fork (leaf 0x18628c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb355f2bc)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c64859)) (.fork (leaf 0xf21d439865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xea1942a845)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1181ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xde19c2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12222408809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a473869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1de2fc588af) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683504))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xdfdb836e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21a432849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d639c718a3)) (.fork (leaf 0x2022043c861) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc728e3)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xcf597242)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3384f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2402803004003004)) (.fork (leaf 0x14227448821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e2444788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc05792f0)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3746d89d)) (.fork (leaf 0x106a0b) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4e89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xdcdb2362)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ec35863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13623445883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x103153) (leaf 0x11b806)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be36c6589b)) (.fork (leaf 0xf21d432835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda1ac32863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd65a5348)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c437831) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a224446889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0xc758730c)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x102a03) (leaf 0x11562326a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xe2dbe24e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2744d895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xca58d240)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xba56d236)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644b889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd95ab248)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da39471865)) (.fork (leaf 0x14624c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb255d2b8)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba15426845)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10218428821) (leaf 0xd1d9c336)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10613f) (leaf 0x14620c11803)) (.fork (leaf 0x1662ac51883) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a473869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e434839) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc5382f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdf5b736c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a432829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2022043e879) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1d239c728e3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61ec39863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a453889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2744a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xce595242)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2744680d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbf57723a)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2744d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xdc5b1360)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea39452865)) (.fork (leaf 0x1922a444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xb6565234)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ea1d439865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd216424809) (leaf 0x20238440861)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141852))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd5da4246)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021c437869) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xc6d8623e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2bc5382f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d81b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12789e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1cc31853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43284d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5b036)) (.fork (leaf 0x14227c4e821) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b846))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbd5732e4)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da3345688d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1722844c889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d636c658c3)) (.fork (leaf 0xf61bc35863) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2844f89b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15224444809) (leaf 0x139842))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb4561234)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d439865) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce19431843) (leaf 0x123896)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3646a855)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c54869)) (.fork (leaf 0x12223c46889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc4d82302)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1de2c45788f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xe05b9370)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21e434865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1e639c718c3)) (.fork (leaf 0x20220430841) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x105603262))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722a452889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x122894)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc157b2f4)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e43b875) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e2744d81b) (leaf 0x143856))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdd5b3364)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc60881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c718a7)) (.fork (leaf 0x19623c45883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb8569236)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1d432835) (leaf 0x133836))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3bc738af)) (.fork (leaf 0x110197) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x124898)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13a2540e815)) (.fork (leaf 0x1171a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a228448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10c159) (leaf 0xc8589310)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021f43d86d) (leaf 0x13683c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xe35bf24e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021fc3d877) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec3a873) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x12e25449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc9d8c240)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c71867)) (.fork (leaf 0x1962ac45883) (leaf 0x125643484))) (.fork (.fork (leaf 0xba15429815) (leaf 0xb9d6c236)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ea1d432835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e440879)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023c4768b1)) (.fork (leaf 0x1722644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x18622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb1d5c2b6)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x106605262))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x20230440841)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xd1d9c244)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e434859) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc5388f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdf5b724c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d236464889)) (.fork (leaf 0xe21a432849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043f879) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61cc31853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2bc53827) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x10915d) (leaf 0xcdd94242)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635469893)) (.fork (leaf 0x1da1b43284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x79072)) (.fork (leaf 0x1422744c821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11d88a)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xdc5b124a)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e27c4d897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d239452865)) (.fork (leaf 0x19226444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb5d64234)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be3746d8cb)) (.fork (leaf 0xea1cc32835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd55a3246)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea35462895)) (.fork (leaf 0x1021c43786d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1a224447889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc658523e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x114621440))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12781e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x118629450))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61ec3b873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xcbd9031e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5602c)) (.fork (leaf 0x1c22844f89d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2744688b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xbcd722e2)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e638c69873)) (.fork (leaf 0x1b22644a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x12589a)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61b43582b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3a472865)) (.fork (leaf 0x13224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11a804)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23646b899)) (.fork (leaf 0xf21d439835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc568ab) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x123816)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d239c64869)) (.fork (leaf 0x11018f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc4581300)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2c45782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe05b924c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a432829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1d639c71863)) (.fork (leaf 0x20220438841) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de3ac738e3)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622a452889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x122814)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc3382f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e821) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc0d7a2f2)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x108177) (leaf 0x110619430))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdd5b324a)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c718c7)) (.fork (leaf 0x13623c45883) (leaf 0x13a844))) (.fork (.fork (leaf 0x108153) (leaf 0xb7d68236)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1d432855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62b45588b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3ac678af)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe619431823) (leaf 0x124818)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c434851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xba1540e815)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x108159) (leaf 0xc7d8830e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x104a07) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689510))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xe2dbe37a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x104139) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be36c678cb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c63897)) (.fork (leaf 0xf61dc39863) (leaf 0x130830))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16625c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xcad8e240)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac3284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ce38c53867)) (.fork (leaf 0x13a2444688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbbd702de)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x142854))) (.fork (.fork (leaf 0xd219431825) (leaf 0xd9dac248)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ec3686b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x18624c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb2d5e2ba)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda19426845)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ae2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd259d338)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10a13f) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021e42c839) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2c45788f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdfdb824c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21c434865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a2544681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d639c718c3)) (.fork (leaf 0x2022043c871) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3ac728e3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39853) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x1722a453889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xced96242)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e891) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15e2444788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbfd782ee)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2744d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xdcdb224a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be27c4781f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11e23445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xb6d66234)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c698cb)) (.fork (leaf 0xea1cc2a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd219c32863)) (.fork (leaf 0x1762b45588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd5da4346)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c437851) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16224446889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc758723e)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61cc3583b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15e29c4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xe25bd24e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021fc3783f) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1622bc568a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61dc39863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13a2644a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x121892)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b635469853)) (.fork (leaf 0x1da1c43684d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x6a054)) (.fork (leaf 0x1822844e899) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2744888d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbdd742e6)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2c45688d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xdbdb024a)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 12 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d636c6588b)) (.fork (leaf 0xde1ac3182b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3a472865)) (.fork (leaf 0x19224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb4d62234)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1d439835) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd45a1246)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3646a895)) (.fork (leaf 0x10716f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x19222424809)) (.fork (leaf 0x15a29451825) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de3b4758cb)) (.fork (leaf 0x14224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11f80e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622bc4782f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xe0dba24c)) (leaf 0x388390660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 13 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d21a432849) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1e639c718a3)) (.fork (leaf 0x12622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb0d5a2b2)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x101147) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x140850))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xd0d9a244)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14e29451883) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e43b869) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12681c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023e460881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15626c45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb8d6a236)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xea1942a835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61cc35863)) (.fork (leaf 0x1d62bc558a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1de39c678af)) (.fork (leaf 0x13225c4a889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd7da8248)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61dc3a873) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xea1541a815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x120810)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021f43d83d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1be35c678c7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422744d88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe35bf37c)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf415c8242889f0f741f28099081a0952225c88b04122242222ca4d14261d72213ca4d0276075a212c23b045d106e132866b0d6a199a20aca510ffa222a200c893160222421fdc91d123e092a1fcc4f702e608a21fbc8e511da297a1f4c89b07d1086610c887d07d3227c12f43e1949a133c04381ce87af1c2c573870487ab03fc080825487a7283c52843cd949a075c54b81d28797021c5268a1314a108665278879043221f21e4c3330662090a18cc83f06310ede1cc83a5907e230a1d1c30b062209521d0ceff1e1d0b6e16d8d38873f0b6c69b439d85b634d21cdc2db1a650e4e16d8d3084ef09dc62a439184ee314a1c7c27718a10e2e13b8c4e871309dc626429b8536311a1b1c29b18890d6614d8c4286af0a6c6204355853630fa151c2a318550d4e1518c2886a30a8c613434f854630921a6c2a318450d2e0058c1a86930ac45e2434785622f0a19fc2b117810cf61588bbe866b056c5d142ab85562e4a193c2ab17210ab61568b8485670ab45c1429f96ea0acc14f8b6686470acc5b1429d948a0a72046ca4501190c8650787ff12950c7642b831991d622f217ec70b15a21c2217cc6870e110bd638786730db50bce6a68d4f05e3200452842db9a5a000469742d7949a096c348875e85a301c403542af9242248c125404f85c6013c17542a994961b6c56486d8854f2e6c5ce807d8b4601f452742a3983e0994610429b98761a4c61e427b98ae316413cc6b1149509de624826b189503766058c09151e2f7a06bc0d717e9002e0058c0517ea057400582a50562301406e8bb5178a2f5c00582b102b6301406e8c0717d62fb45ef8bd317860b445d9415d97922a345e540dd97ea2eac5418bac80170b5c06e82b1178e0a945dc82af17520aac5cc815d04f209ec14d82a304ee002c7868f0b1651002e0058b3684ef09dc5a242a3854e2d3a14dc2a316b909ee14d8b6c84f309e45be415d85522e2a06ec2b1054a056c15582ad17b62f745e48bcb178a2ed45db8bab174a2e4c5c280dd053e09ec5b28b6716c22d540ae8b5281bb2dd45b780dc85af0ac4152815b17de2fc45ef82b517ae2f145db82d197462e6c53e8b9c856b2f7c5e48a8917950ace1598b5104c22d4a159c27b16a90ac65dd826717790a960ad82af174d056e15882b3054a0a7c13d8b7716f22dc45b28b6716c22d540ad8b5285670ab45c342b185562e52157c2af055a0aa45c442af85562e5a156cb7f00062e02155cb8d04c62e3a154c279054a2dea13cc29b04f22daa14dc2a305362d6a151c2a705462d32153c2a705523c2c7848b268553002c59a42a784ee2d0a152c279053e2da213cc29b04f22d6214dc2a305362d2a151c2a3054a3c247838b24854b002c59942a384ee2d0214fc27904f62d5a13cc29b04f22d2214dc29b053e3c1c7828b22853f002c598429b84ee2cfa13dc279168e09ec14d8f031e022c7a14dc00b165909ee13b8b3a84f309e413d8f051e062c8213dc00b165d09e659e8277948a2ce2005ca41165500260048ac7001509d60048ac5001509ce0048ac3001509be0048ac1001509b60048ab50015001e0048aa3001500160028a6f000d09ae0028a6d000d099e0028a6b000d000e0028a69000d00060008a67000509960008a650005098e0008a63000509860008a610005097e5238a4314b509565228a4114b1092e5218a4714ad090e5208a4514a908fe513800a845b288c005421f9026001a10ec811000d086e407800684332034003420f9016001a105c809000d0826403800683e3201400341ef9006001a0f6c7d30015079e352800683971a8c00341c18d42001a0dfc69b000d06f634c800683771a5400341b98b9e001a0dac5cd000d069e2e580068343172400341938b8e001a0c6c5c5000d06262e18006830f170400341858b7e001a0c0c57d000d05fe2bd800682fb15e400341798aee001a0b2c571000d058e2b7800682c315b4003415f8a76000a0aec5390005056e29b800282b3001c29a800482af001c299800482ab001c298800482a7001c297800482a3001c2958004829f000c2948000829b000c29380008297000c29280008293000c2918000828f000c29080008273000c28f8000825b002428e800a8253002428b800a824f002428a800a824b0024289800a8247143400441218a06002208fc4fd00110476273800882371394004411989be0022084c2b50009041e159800481cf0ac400240df855e001206cc2ad0009032e155800481930aa400240c7854e0012061c2a50009030613d8000817f09dc00040b584ea0002052c2730001028e1368008814309ac004409f82c6001204ec1610009026e0af800481330574002409782b6001204ac1570009024e0aa8004811f04a4000408b824a0002040c0a5000901fe051800480d302840024067813e0012032c09d0009018e04d800480c30264002405d812e001202dc09500090166049800480af019c000405580ca0002029c05d0009014602d8004809f0164002403980ae001201bc055000900ae0298004805301440024027809e0012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x294a0a0c26502ce050409544b1800212c2240c26309010bd617a8a4a85af094416b465f847608ca32ec051005203f2325c62315aa18a2324c49f14a5137e26f80fa8897112c52840a784ce029a323c4a314a519063b28a4c8c7f1d84526463d8ec6293231dc75f149918e636e8a4a8c670d74527463180021f72137c26f138909ce1398a2c8a03001440a427584ea14022e9c2670ba518be43f8a4e8c5b2234528462b912a294230bc87b149d1856000827c8c2321f45274581800616021d3c26502550d6e1ad8a4e86bf0d7c527436186c2293a1b2c365149d09b613683a68c1f09ac353460b84c601aa300c26100590ade00282b688fb09bc23e405f8006017a2ffc2650ccd07460e88a4c83a7074c5264271800e09c20eac1d5149917f636c8a4a8bef1b6c52545f58daa292a2f7c275146917ae4488a508bbb222c5284009801228ea2ebc9cf14a5170e4eb8a528a23274c529449d93a2294a200c49d14a50d462008a50867f098c2c642ad801214420aeca4b0d5e267436c40af86a202bc60980dd1812302c60a864d17ea2fe45f182ad179202ec5e540af8b860cfc5fa815d0b8602bc1568be5179a0cf42bc82a7064e0acc2c5832316be29cc5b0415d97be2f8c0ae82ac815f2f240578bca8bab094411a45d19be6144c6fa45cf990e1c5c64444bd888e114c4da84bc8b9b0ed412145cb801213d428842f98e1e0be22e4c9b51305162e2c58b72867f0cfc5fe45c79d9a3b4a2e2cecd1da1170e19f8bfe854f0a9c5cf45798af22eba2e0c9ab131516fe75689b71d5d16f6099809f03650c4e6cf83131b4116ee669877319a916e66f988a11be916de46b88be8b5f001412a45a39a26096c688459f99c2338c6698cd5198e2a7c65f45998eba29322c8c2eb14e20b9a2a2c28f06b90dc61478a4e86970a3c1ee4347913a226452f4335851e0f7218fca4d03b6075215ac6b50d76092a158c6910e010a961b888a1149d0a8e1d8844707b90a6e130854484ef1b1435f824a82b72134424824a81af367c18f8da081ab230458688bc801716442cc827705360aac61c82a3068e0cd4005815b054a0ac460d8c09183a2f2415a80d51796302c2fe8b9c81ab2e8c5db80d7179230245d580d481af2f145d98bc317b22fac06b8c00866b0cd45e9834b01ba2f9a1a3c34b01ba0d1c5f58c03001630722ccc27b18c516466328c7486a709ec63042ab86a6164419f8c0305560d1c5f6459198320cfc5fe8bf5182e302c5488c08867f0aac5f48be7056a0ab614f8bce85570a7c19a8bd4853f0cfc2c8859905560ab42c5829e8b330a9c5d045918af22ec22c5cb6f009a2dc22c4cd1f000e34822c3cd5b000a357228bce2f0a2e38b22c2cea308a63a922c1ceef04ea3bc21a4cef700123be21a3c33517b20d242bc82a517690cd61a38583054e0cd22c1c579176515fe0ef81b10afb01e44698a4e839f073c526457b8752113a101ccd3040633522bccbab01122eb22bbcc0918161964329825e88f7293434887b908f515d62a586208ae7099c12a45718a9e1b722b7c6870e0d15b674084171d050cbe2eb854b0a890c96197832504a915ae52989cf161e27520ebc1d7149915a602c805d035d159e4c28af1131912862508a528abb0e8c12a804308f115465298a0f122a273a2a1c90d121e092a2a0c6d7149514fe323825e8a770bac02783e507ba041c29d453d93ce24144eb453b8132095229cc0c304a914de221844914b914d63ff88948a670f5412a803301a514c6206840f04a914be05880b3048514b61e283c304850476182830914e9046e002811d02360ada295ca4f10fa2bf443f452987460b92293c879149d14961d884a68907294444a84831115148e0e781d3012614860ef82548a3f3a044b08e828a3b06bc53c81b28a37293424881ce83e7334c0f98cd48a33178443288be8a2f23c4528451590ae2942289c8af1152097a287c921130912564b1896714bd06160d08495030a061c30f450d911e2942285c919122e092a284cc8d193d141e66981e319a9141644a8ad9111d140e4408a4e890b0ec424244ff912a2b6c44941b58b1e12020d0c1b50342187a27ec41d14b913e612b80fc89d31acc336866689cf3adc1378eb88907063424144e5849e08a2271ce811d0625ac4b6825e89171e6424544e194a223bc20044df950203da26ec6af131113666e18dd889af38ec1368e3c89833b6426044d184ae03da264c3b109390a8623882a08987118c18144b389663b8a260c4b31dc112ee1d584ba837f292c36b81bf0da912fe4a68b1d12a112f635c898a895312a452644bb94a6133c24244a5943612920d3ca51141e100422581a704bd12e62f388c2896f1c4438444b58e221c5452f444184de110222ace8108223a0a220c4410812115423e44b39dba09cc76f44b190c61f7c3ee44af8d22252a256c7470e8a092a255c3fb139d12a650884a58d221d7224dc7430e82092a24cc6af131d1256526876715f21d7a245c7ab04550a76178829c890f292c36a8aeb0da512162518a528907087c12f41e999a607a466a42198432293a240c8650e8617842c6447f90ae23ac463447b949a1cfc508875c88f30c1c555830288ef09cc2744089811229342dc8a5088eb095c1194473893e294a237c27306ea13a2046ca4d14a216e4046446d9496154c4ce86d488b3)) (q (ReplayFast.packedGroup 6 0x238c527418182120ddc12a417d830205f430f420b8416252a17ec70f0d0a0bf23e6ca0f0f990c5618a82548fbb133c25347db8e1e097a3ecc5b50bb91f5e7468e8f08aa39b473a42b399a61de466a429f88a209d206ec29f01ba0aca3eacda90fa735fc6c947d18efe15023e7c76707c91f3652883e90a0a0d443fc85ab04bd1f2e343895303961c22282c50514a11f267308e748ef71dec12f47c3933a292a0b2c2b10d2205923decca91961070652686850c82070438447b7856a19a23daccd30ef633523d8c24d04b21d9a3d3c085014d1e966f3879d9b9237423b3c40b0ecd0636315818d0bb919a633485fe8ee31a444da82b102cb0594384476b8ed61dc23cdc5ff0495065e0cb847c8f27095c07947718ee2297a3c5cdeb1c011e1e69d82911a790a6614c86148f07094411441798bea05e42fb477f9326266c52f477d936a0ac23bbce791d191dd615282548ee71a9435184b30d4e0c8c26083628ecf102452e47658ede097a3b1c99d0d5e26d44c347618d521ab412541e79962331a0dec1e7037a19023afc3e904be1fac317475d91ba154c3adc5a10f4218823acca4d0d2216d450d85988e971e643a5474f8f2a1d2e355878c8b5316a432286428d831b0435e824a8e93093c11a454d8a9a0a6a1d6c3af075a090a393c2e5154e0ba2392c7950d721e32391c95d12be097a2e6c6b91332263a1d9c3b30b991c8614186148e3f293c0398632827f04fc1d343c187820efc121471d80f618ca38dc9111226092a38cc8d5070e293a381ce850af11a8672e8e768d3f3974738439b9c9e388c1cd469d9bf2383234dc3931bd11a666e68de88d2f37346f146959b4a36ea179c2f31b1d1a266bd8d8e8b1335ec6ca45878b12161a341ccd919d919f666c8cf28cf70e246614679995a330a333ccad19910d561aa8c9e8ccb31ac640426984d231ea2e3cc6b18f5168e2c98e870d4239ba2c9c5170d4239ca28bc5170b261a7c72845178a2e397a2c9c58507361a7471245858b061a6c707458389f61a646fd44fb87261a5c6f2439387261a546e7439386ae1a246de4357864e1a0c6d3432785e6168c6c842f385e60c9c1ab83931a850bce1798d7c864f13a4193867d1a0913a6238867b19dd11c61c8867919b50e461c4866719890e261c48665195d0e261aa859319410d561688389191d0b46134835518f909ee131801307920b42134c34d04f631b2016c00f001a09840238459005906d613185a50369099613289130e8a13a2048c2690121067e238819e82f711c40bd420789f6081a14fc29f07210ace14f8bf905661614608434d853e0d342c18bfa89cf139c2e346b189ce1ac2352c6a50d611bfe73f8e928def39f474946f59cfe3a42379ce7d1d211bc672b8e6a8ddb395c73446e99c320e7a372cdef1c0d1b8e6f88e048dc337bc70246df9b86376a36dcd9b1b611b666ce8db08daf36746d946d5871e361a16dccf905b51b4e67d82da8da3334467246cf999e3392366ccd119cd1b2e6538cb88017002c64c439197f20d3214fc391053e2f421c8cbcd17c90d26773834886c73b941a443539dce3baa191cee51dd502be0578c82801702bc0058c8485570c8c63740af8d960d4c1c88363015e0aac61b46cb864631ca35ac32318e10d26774834889673b6c25945c79d96171a358cec90b8d171676385c48d4f3b142e244e79d42139a352ce9f09cd162e74e858a8d473a6c2c545799d3215e2350ce5b0a2f1a7c726439f9c560e7a1cece290739135e71384d70a2e38d226bc4d71c851a7e34e869f1c42145c718469f89ae38fa34ece0b0d3737dc34ccde10d2f372c34acdb90d13368c341cd8d0b470bcc6bc438f9a920e3a1c5cd4707150d666a283588b0f35041ab42f38726168c2c38d3f05e635422c3c5871abd168e6b58d6c85b7343416d434f9a120d3a19ecd07067916266818326872719f41c985891a02168c68a45898b12348a33ecceb0cf7335c33cccc10ccf32ac332cc9d0b27322c1c4cc7906ab09ec634434d981e0aca13dc58504f60e241aa8c31181a0d3213dc27b18b516165fb8583979a2f82153cb61054d0e865af82a686930e841a485831de90d261a48efc87430e842c285831de516161a48efa89cf139c75a85851d55139e2738ebe8b17162c75985851d51162e2738ebc8af315e475885851d4d15e62738eba873f0e7c28b8e38873f135c723439d873a145c71b439d89ae39121cdc39b0a2e38ca1cdc4d71c810e3e1c7839b05e635621cdc5871acd0e3e6b58d7487170e2c1c782f31aad0e3e2c38d64871735ac6b9435986b20e2c1798d548717161c6b143599ad635c21abc35706b20bcc6a943598b0e35821abcd6b1add0b6e16d83570b4634721abc5891a550d3e1cf834f0b46346a1a7c5891a510cf61ce833d0b46346219ec5891a4d0c9e1cd83270b46345a193c5891a490c8e191838f015e30d41ac432384f6317a159c2b307160d5c1a78c32856709ec62e42a7867a15e4153832705660c8c2c545399c3e387429c8e1d070e387a29cc8d5149d09f600082eb009e14e413e4523806e0404029811305ca235431241698a462932035c263010e01aa095c26502d204fc095458d84c6164c2c6456f8e1e15ba331c26300de01aa1b8c9e913d60dc41f2457194961c4c2b8466184c602a4043806a865f0984197453d8a7a) (q (ReplayFast.packedGroup 6 0x26da4e7ca530a5a10024e2ca5309ee10024e1c5e70f721cfc3a544ff89fe29424e0ce15073926f648d8915080101260248600936f08f411b8a5c8fbf02ec1d243c187821f7a4d8c40907c926be2a9855505c526a6525854b10bd19c633885fe92bb2454529494f92ba1fe44a749a78416097a4d2c9f90bdd19fe3fc877104bd19a633f866893470f7c1f2813508a617d24d0c23b0361267e1dc83bb0485106e0a581470e56106a1d2c8d30749265605b80b904851ba637486ec92e725cc52885b9149d262646988c2930303e453a80fc80b3016402e81b092ff37f44bec8491c22135a0cccc8703323222106c20d12b622fa268c04b09a101a603380810361018e0318069036125e60108019149a09440b446278c4a2b2431347db8e261f6a2bec6b90f3225dc3c6420d8afa256c4bf897d042608344bc8061117a25bc1cc80f892ff15f403f897892fb15f40d8808112f31c644698a4f051e0d6a4bbc73d0e76092a3d3c021003e006429087a692e737cc1bb8df492e3302c604810c92df256c45e88ef14a125260318948865b367c1968da0865336841948d9e92cf367c5588da08d3b1a741cd4961917a256e42d8a5092b3012c07a494980d206ba4a3c5fb0bf2142a364c6c91232260a3f1c8d3119118fe41b80bb0fc518f631e8ae50c7d250e35f89b51232262a49fc921117924f612880f8922717842ca872d122524e64da893784ee260a49ac0e704a924c60d68065036524be5268cbd0b7624b66638cdc836f01ec0db487f9d1a1a8a2f4c5e910fd11fe18e8add08fd249e4638add117907ce157863083d307cc0f48a5c8f4f0f543d3452183ba1482221c81508851a1638786850e1112962528a4c888b29342d987430889248642a88590495247e42a88be922721642d9833e92230cc414182b90fbd24060ba800d058200c4480490d80620b8a2bdc28d0af5167e671859f197a331a484c0b90c012036425880c9203090c297860091ff158c356c6ad11fb152c14d48fb85661ed412f48f9909623d646988be91e31ab419744fd9d023a0c2b684fc91d30b9c55282e491c70e64181488b911611da294c4470a51151638c88d30a8a293a470c0a90156090a443c41f04aa25ac44348df87022972432c719118514de2f18e648887110c29b886507020e5413648db80fa06ba46acaa506c122ee2ce825e917317ec2fc824a916f03cc54280f4916b02242ee48b391d61772451ca1313b1225602584c290230e64408489392aa2b9c4a748918086137a447c7970b421882232c303060e1194178894a911b1cd44f589d8911722845284529857614a2444c1310359221e001825e88f7022423d4885851e14ea440c7fd0c61074652681d51502074243fc8d7117d21f609883dc90d70e14435487b8636297243cc9b50fe90c864df83208a6b23ac29a48778606010a43ac24b07f61ff43184871920a283c4ec486f86c20d9403982830485016e07b805b01e521b650885d68a7f191429f486b851e111c171486991ae230204bc1ad012e06c2433c28905d52196081810514b92186084825490bf292c33b89990be91d3e3df874e8993294c264485d888e0d2a255ca53142212aa337c66d0cde0a8a429ca530c8e0f141e484a08ff71c641cc88c68c2f293c4f587fa8a07293c28186168ee716fc3b945938a72202415387870742164a374c5390dd10e6e404853907351c0e2df87028a2f0e844048539054e1e1c28b8e7689af14e426b46b587421ad22c3c7870b0d0d663c3835888e30e84153847119e50e2e3c3838a8dab1e1c36a42ab87420aaa057c3a1015d0e4e153878707420e4c6f1432787421e1c153832685e70a9c1d0878705e519ee1d082a70cf50e461d082a7072113ee1538787074213ea1abc2a707421e1c1ab8dba84d30a9c1d0826889d30e8415384e8909b0a9c1d0847119d90d561d082a706a90b461d082a705a10d361d082a7069903761d082a701b90e261d082a707123322365c00b0d951a6e1d08787054e1a6a352c5bf0d49139e2df84e68d6316fc358458b8b7e162a351c5bf0d451bc640486f08ddb2024376439d8a720e721cfc5391c360e7a424c8091ca5178e4048e548bbf177c2f1824a9083050c1d3483d84a2197a41dc797105920e612a8531051a0f7a41bc16702d6090a41ac2550a620a2c1ef4833828a0752418c17302ea090a417c50719c120a652585710a9e1c4c414482d8f7e1b0c3c6482b949618e4414cae30a81209e0188726904b334c1008cd490470c4401982e89043293c03d835a903f16b4286481d949a284434886408c9b302c3268c0890370944056822e90330a9c1d082d10b9e142240bc8d30bca22fa40ac30d061e2972409c8eb119120460ef81dd0aba203e1d182950611203646788be90170c4c6d446ff8b7e39ec3eb86ff0d621a8c403c4b30d4e130440348058c762bcc2cc400b87423194402800a9013392448d8e4a874330b409a8c2e854f292c15385550741201e7768348900b0aac057475f8ebe293a401c45f087d00fe01f802f0c012006508891513b117c62f8855f0535082e10589528bdb17b42f8824a8837092c285868f083505e6525824b056a19ac0bc47fb949e0a442d085268a072b54281403d805e00f430047f5933a12623f8c7ff12ad1fbe0b687e384ae08a23f0c2870fbf0a5c30a4387870e) (ReplayFast.packedGroup 6 0xbce5378c9b05e519ee5378c9b0cf50e465378c9b072113ee2cf8c9b14de1bc427d426994de09a2274ca6f193613a2426ca6f193621321aaca6f19360d52168ca6f05a1037653780dc8a13326c2844389993629bc1c446cb99361b2a005cc9b0016329c65d469b8b3e326c53786f10d3512ce54684b289832a342604ab58b3e36fa559cc9b19492ac664d8ca292bf167c6e0468f8a161a3c4a5420f82fa0fa412f820f0c5d00ee01d86008edb1a1c4af89508ecb1db43b24aab91a6179c45f4aa994362802552c8d30bce204a1abc5e70f190c9e64d859f14de0c9c34a8a8f06ad201e54686b1100d2a8e2838cbc800f001c52e4aa1800a1f6a54fccdf195219e254ec9990d72261254cc1f914b9172648a85c88cfb19f419e4a95826206b2549c109013e0952548c07f00a624d2547c9671b152a365288ed5143a3b5a2cfcdb512b636da100cccd0b3d07f610081fd04a92a2e527883f11a61842417ca4d197e332c4174a899d12379c73a8a579bfa295a543c07503612a1629b8e7885c71554171490d870a2432541c251132a08ba10fc385043d2a0614782a294ff1a0c2c3452984aa00cc2944a7d851e0f922aac555149529ee15d881514ba115c18448ff851e0baa10fc03305d908762f288fe83e307c410e88928413082410f889294f329443fc8893043e141253aca510a1a2c443164631849624843184a7388c60aec17f4a71826204aa0ebc52103ad0d361a68a6f97922f2c05d46059966331c30241ef83de086c4494a6d907e2942535c7ab1b2d29a61d181f71029193609981ae869b0d3406e864d17e91d260b6874894cf096c3c282288f0311e43c0823092a3254458089528eb329343e2875894cb00dc02982e694c700ac01382e694c30a2c1f24a5b84aa0a3422743259b3e0c946d04a59867a33746784a5792fa39824abc69112ad019e319806706c90cf6378833c871f1bc41c745878de2161a1a7c6f1069d1b4e37886d285b71bc416d43278de20c9a179c6f105e50d5e378835694ab0eac1f24a4994222802523c3b3088e10fa485c8d70a32242c45f4a45847608c249bc9bb126d228e42b88a2948723742a986208f27012c3c94a4194a6215c2eb490f8bb21e5c3c64671921e19c251fc133081e0f8a51ec5b91bbd1ef6670859f0b761ef2492c453124a246c1ee4a1794a2286c2d98a168c0b141c66e46038c0a180c4154a3b92962c544a6479b9d123a2c28f8e590d3d0c567408e8312da1e6a06bcd9f1b42035c18a4a3993ba278c1fb45f78c722b342fb4a37826a0f723afc15302ae1d7a45dc8bb149d28d6388871507ed28ce002825e8e9f1cd43a74a3180ea034a517ca5107d227dc2d68350935b0a8c223887092f307740d9487181320f92256c4ad10e122ee45d82188f4f01d43d347ed8abe27d238dca4f11361fb2336c14702961aa4336868b0e3519be0428978818307840ed8a5c814b2944052847e817f02144c040a58662293c05285e711f10296337800101820cc45278a5110b6125c2488a0f017e02d405288d3122a293445f8927102e146405d839904961e0c128822f149608f411b89b51272126421b85cb085626644c8881507ca1074205868d12a507463578a4a827b29340ee813d03a126461848a7506091ce64c889ad131d1cde39b8739049519be1988a4f0cde23e24e3c46900960bfa4a1c25b0f721092337c5e50002294442d8a130cde0cc4527849b13b21204157490b8bca0aba337ca310662293c4f389c7000229444e4890b1496029406084810bca092c51781350cde0f74229894291bf0e3446f4a318662293c47c4a2f8d1617fa516c68f0bfd242e528848104ed1b46529890b0da128ae327865509c51bc667f847919f902be37880af145231fa057c0af192928a66438c89153a31da3cdce810d663a0a38dc71b0f35289e0bf825e814706b405181ae944b292c3ca885e932f240c4da8997131d288e52983c9080109ee470827a890b12145294a218b2e0cfa50bca510bba2c2c3164a1584aa148403c8a0d80c601a402c80a69417263457789829413267c1d348f582b623d2503c5d90f1928164be8dfd1bfe16e46ef8696940726ec24c452f847614bc115470d936a1f6c357870c94031a444da894a93fb01ec0d647ed8fda140a4fbca5107d2097c3fc862a865f052419749f58f8a0ac2368c84b0da127c642b88ef11790cbe15a832e93df334c0fe8cd493db26644f4c9b5093108c61158a8b04611b464f3849c8d9b1b443668cd319aa332c65f8a9f1979204631181930c411bb611d8234893b294c24e8af90b85050609881408bc723ac408439f873e178a1acc39f0dd90cf619e83588de302bc64b45e38bc61bc22c2c5e31ccd135e26b8df91c250e3e1cd8787054e0e842c2438b87161e1c1c78d8890930e2c6c247ab8716360a26bc4d710910e7670b839c8dbb155436e44798f56292a232c47908c90f0600a83c09223052409c893891e308ec117483b8bb220ea38eca4f0e3909ee006827a8837053c20d43bf877e2442443c55f11e11ace2108886853f0e0c14f466b8e6219ac35985fe8ccb1ad433244818b2e16cc24049e191a6176c46140f9810a03e2441c7e9110526c622989b0900b096c12888051499276e50785c293af03ec54580f492b3095c4ac49d588a2113452e49d3816e182a4e8c45708c2)))) (q (q (ReplayFast.packedGroup 6 0x19945774925924a260a40ec4f71096294a254c9150951158e2b18936837b293434881650b3206f432044a9949a284434884a9103a05940dec18903792bee2da85ea8a07140c45d4a199b160c4c57d45d38b3a174a3e3c7b90d862d5a004c8ed14321f1c00447eb88222952281c7eb0a0506f64a9820b037a097a5acc8fb000607f21a9c35306912bfe2f58aff0a192d5e3cb835695932b24605439d9bfa0e72159c2b30aed2c7e4248d9686c7167458f432386460d8a59fc691167d2d56343894c96a726542ea4abd957a10025a8c0dd0b8d2d3e2d58642969b365c5a5cdad15652d266ee8696961f2c3c6e84b4787362fd25a2c07b03612d0e2628646863f092418f4a058d3228125a0c03b04852cfe50d87ff14752cf6021805e95f332a4658866715f12cee6f68e0094d332a41c88a7f154621320faca6903ea205259cc021010a05a258bca4d04ba0f8254cc15502a222ea504ccd319aa080c54c45d384be0fa42e949018026282213dc013002a09ea0f9c149029a07ca473c13911cd19b60a787410cd905061d781408da70044007890087171b4c1c542db85b60e2a36ac6d30da9257e16d86d486a712cc1a9432389660c8a36fc95f0dbd2aee4af8dd69567257c6ea40af815e2aca1a7ccf7069d2ac66498ab0841f083c52744438892110a256c85709591a0e3418a5293f32c5c529492f9576292a3eac0bb0fa91d7e0ac875e8e9f23ac1cc804b06051cae2f9874e865f04e419743c180220f022bdc021003a15ea338c72b0ce11aa605589f88cd31aa433446dd826a1b72302c605125d2a4e0408a928d070f2432445878d06161a595c99f16551296526873d0b661ee425248918202224259bc06f03592cd603786608cff286c33f479b8f363a0a149c043022603da041c2930c2901ae039806a80db020c036484d909a161a599c41904a92b7e56f8e80900f3a3476188068347068c0ea405d839e01740ea4ad999ba19f2302cad90c092cc65318a6509bd11c66ee8de6867b11c419e4b2f80b60e8a596c8ef11852cae1e4840096531c8c4aa4b27933e1002592c5e10bca092a591c3a304aa0a4c18347cb91d6249a33fc7cb0cfd2c865808786903f3a0c271893b103d26f61e489bc8397072c4a64b1f913e18ba58ec5090ccd13860aa84e08d0719ec2838682919f233c4634b1793c6170a58ac06f133d2c4e50d87fd122e2802587cd7f15f52a963618aa495b32c3c66e46bf8d7e2b62571cc0b02263022473c14b15c5232e46588e7118d2b26604811515912886510824a961f16ec65f45638ac6142a583cb070b0d15ce7408e8309c6108420f8572961b09740794b0b883e0f92584c5851cf118862aa8620960f17143414b058bc22c0e2f2850a960335dc6c583130d112bf64b686b295f7364c55a4af9925e141c66e4af7919e22fa579c45307c92bc667a834e95df32445584aed930e2c5c4c148678616219a575c0c103612ad66d48ab495d301d41d1480d817620322d2ca531422126c2b5458d8b4a1632570ccdd15c12b962e3850895c7178447a483d815a20f215bc30b056d2b866c98cf1067a35fa56fcac71d052b762848cb2924b24944c345c58a1219e2260c5c509812b6e6d48ad9956a37423f4c7e915692b5e0b28776959707f400288fa925f32cc4974a9f8a6e3b0c565492f997a24bc6638a9e95ab379c4bf4ad399e20cf2568c25507460ada566c5091966331a036c06d0c152b2e73c8e8d100f1a8c4034ac9822e297224fc91b122a127a4d3c6bf156913a627485868eef1f2c4d345938de614dc3bb8592958f107c210825495771c3c33a85fc93f300c40164247848e0e3413a49f3815a08ec2ea466b8d1a19aa34ac9f913e6297a179c2f306261a52446c915141e2232344c6890d292a3651a87088cff286c33f8a008e5b1cac396824a89c3054452883e90b5613823f7c7f915750ac61cc8a2e82bf2a342f38a51107e117c21b8433151a02ec114825b14961fbc35789b50f0629343428a510862108c1588a1b0d2205940af8709145e1c442f088ed11ca142c4c7895313321dfc4b483e4958b021412a49ff93fe170a3e8ca4b096a1f42561c4c10e06171216bc131074d061e0c382d68d17152c40845ff8e821a2c2ff4ac19496154c4ce81be957725ac4a645058ff21412339ca4b0e1e19cc31c481f94a2227c40f4ab78d0e25b44a84aa58f721e32546ca8d107e2942546c8d3117d29be3d987c70efd173648185cc93c3292c389854f0a8114064b585008fab179c3c146bf9b1635dc18987d48ce31afc3458670918b1ffc554481987d21674295480b8b16201a3f4cd8b1b02364c4054705907e2a92293c7e90a4d07f666981fd19a9058e0b1817f0e0900ee017803a9013058c30f479b92ca25a452f468f8d1e092a3c3cdd31bcd1dce4b5825e8dff30244b88a6504a91bc67368e750f351a9e35384c08743234c41f83a08b3f294c26386468b0727ec1ee43a18bb623bc462439b907e23bc4f0438f8b3e29bc64d838e854f167c5378c9b0de20e6c3c382a70742160c70645bf951a1bfa2d1cc9b14de20622c9ca8d0ee515e664d8a6f0b3e1bc42c945398b3e326c53786f10b7e0e8440485390f0e0a9c2d185788a2f167c64d8a6f0de2145a34ac59f0d2911c65378c9b08e11b7e2cf86de89b3167c26c43938b3e29bc64d86f10725) (q (ReplayFast.packedGroup 6 0x24544da898e97bb294441f8aaa97b722745454bd9888e057c21f42818502020a585ca1d1426191a498c843108e1002420c13110810a361468b0a85d30a241744641826224c22ccc02100460aec1d1829508be26420c4c64103121662202c4051cd92f5e09a84869467287450784a087bb0f941ee80990a761c6412a881114652f562ad871307ad2d564b68b5497a7096c12b877097a3287432348978b5a227c44b40b38f2a251c5524049816600c40244bcf8d722c6a20aca510b6a286c20a498d931a0ad458d498d922e26325e6ca53099a294c279864697971abc4dd892484eb1abc4da898a8483090413a44dd88a613745254aff95fe29423fbc5d100061dd227fca5107d21fdc41f84fe8947287450984a2837b293450d81bc979301ec04b42a5851a0a941ad4bc794a60eac5c2480f901e09525e2c9b505f12f0e41b84e48ab3114c2238b1a8a9315242ac829a969326cc4c14af5941e276c57a85d68d6f25f45a48dfe8a9b1adc2a6483d8a122a6c41e4abd94a62af42504bc18d5e2e625c8ca2b0f35121650e8484944f192c4088a2696df0974025818e96af15543144b43807a090a52fc34d14bd168e2d18a4a881f28fc553840e943b28745284a1f8a0e1ed452645d382ae05440aa85d285c70aec1714681815e31941554379949e294445083788337292c38b819a833b292c38b819c82ef09e40bb44d5949a287c26a4503949e2374281417f82fe292a1c4c14b0d010d561aa8388809300440244a2d828e28b2593cb2714a5241e5ab8a4a8fcf241c3f345d98bb22e4254ccb6f14a504be007812e94e32d0c529436386c6293a3e3c7290f8d22360ab8a9890db210c44644a394a6128a31ec63d14991986199866090c7096c43643b5876a29c20f9c86303e51dd63ba8df296d32da452549db93b6294a5dfc45316352ef6391825f0b4f1fe4449458f8b1e169a255c4ab14a5013e223804e8957126c255485f90be293a3ecca5114361f625ddc26b0ba119d633a82a894ef0c1c53b83088c5704d424343d387a618aa2f7c7a90bdd2ee6527828f06b92ede23c8799045d202e7448ec110151dd66fa89730ee918b6044862c8e3b293c147871c976b01a4299485f850618ca3dbca4b0f42217a340c6810f6d2ece03c81ae85ff013417f4bb19366251c4c14b1b9636261a5cfc46900962e7c4e34baf94961e64355882883af075c526466180e219825d6ca5111d6283c3ff8857031923fe22388fe96fb21643e54ae59366282a09fc167026204fa28ac3990a2a249a52fcc77149631942e78ae493fb08ec4fe48ad96fa1432452c8a5115a297a5ccc90317312d5e3d086728fcf1f9c44042b396ae0acc53f47f5936a24543fa42a787261a741538bab8b7237225d4c3e90c552e9e12a828b089d1c0e34f870294070abc4ce8a0289ff294447584fe916b0a1415140fd916a03f25d2cdff12f92dc61418298935b07745b84875851e26b229ac53514a11056477841487a304f42ae408187a2065a032c0650101182e42b887487970f2c3054ba380ce14ea5c2cb8514a52e8617f8b9f955a0c025cec98716372c6c4c24b9b80f201a41b34b99936a262a59fc24308b2012246ac91b136a282a024c83700910d7e52788d506bd0206527808111aa2e623deccb1105e33343de41cf8d261a440e749bf937e2cfa312c5a111a618925ccc08100ca0d7a596c5db16591816147836687130d3435a8c7f15de32cc1c4860506790cfe399833e961b294c1d58400909b32fc426479b8f363a02557c0871619187e2ce861e8b4f169c19f447d86022abc183431b863611f25cbc00d079201cc3054afb94a223bc57d4af98b9e292a436c0890c6a03ca39fca530e7e21b22a8ca5310ae1542520ca53141e2902551c1a90461206e52984f70801142611d881a867b0d3435a8c7f15de171c2848af919520e4419e8aa30cf92e5641889f294870aec5214b85899e11ca30fc8dd0aa6187a521cb850bce294c47c440f8266103c1ef45978b2e290a5c9cb6714191e1e193878697231efc3a54b8f826602541ed4b8d8aa615025c5c83f14a12e26098851c970f29fc5808696970b05b41d8846309ee111c21f4b8381922642438c87107b902765c18242812b027404a818e945b0fec5164b8391c201b2061c30301860bfa203c295080d2ba60998ae8815702ac3004b81828a29325bfc53f0c4d21ee26c86e089d7165c3134317880639b2187c30f0b21091e275824684070e6406a41f586160c440fa41fb99a6335410181fd03f20c5c43d41f583f607d25bec2f102392dee4f083e88a0b29441f4850504bd2de614a8254941b1484506825484e309c452e4a078f32281a25cc1dd0971240602283028973077c2944245873212e20c8c19114b904de52e80c1048a06c2097c12f026e24025bbc993131d07960f2881496eb23bc2f988bc83f707fc0fd825496e714b421f4b71827607625b7c3bd168509b6082826c82ff153c325817f10552db62da83e90ff2286c44b4a0d80ea28322d8c5b10bb92dae17887ff060920ce52684cf106524b60998254889332c44968ad2848f11241234b698cca173c57740bf81fe02fa5b3c1dd026614725b2ccdd069d2d8e48d8982969b1eac5a64b619262095249bc34d126d2d7e034825496bb36b436f4b5b94fe16ec5344b5794d219ec2dd8a7e926f) (ReplayFast.packedGroup 6 0x1b5a57fc8491b311eae3d586d695a71eac6cc434f99be0d3a394ccdf15a51a063408cb48d6b1a0465b400b8d02002a057c0af196919ee0578cb68ccf02bc00545a38b46199a33cc5a30cf119962d18cb2869b0d343324477869a1ad206ec0dd0cc90496092847686ab0d5433d40b38e5202ca35ec7310d7922b660a8a528f5f0aec5f242a5854a293a3c8caff11591e3635587af0f221e323d6c7ad14a12fc600f8c0e8db31b645294427884e29325e8cbf114a11f663ec8a5089ff056427f44dd941e2f42024c2bd00910e2622384dc829f053c1c447dd87561f72516c74114592afe55f8a528bdf266c46c85ee8b63294447785b0825f059c0974bb98d9a2ee25f7caf105b52ee660882da96d31abc552c99d130918765268cbf0a0e1b3a2b0c0dd0d690cbe2b0832e8c37293465f8507171901965dc8c65055602bc30d8bb918ca0aac057800b187632a465a86cd0daa1ef45b480dd17ea01940578ca9196a18746658cbd154a292a30ec0dd17ea1eec6028ce1104a292c5f7873b0c39186e5268cbf1872141c36a8ce1199632d465b8ca916d20374602861b17e920ee07f807701a5186e41d873114a223bc5ee893f0be3186c2f84aa581ba2fd43dd8c0504762fbc39d861d186e077c552461d81ba2fd411d8c3712de293c1c2807b0c3a0a243194c3b8f8e2ee261ac28b0b212ee663282ab015e33a44af8c3516d2301406e8bf5187603544608927149e1c644ad807b177130ee4778a50987332fc526800b0a0e1b3a61bc0d511ea18dc1974c35801632dc3664c338bce2faa618c8ef127d2e5e39e8a90944f210c528484d805609522c3c58716010e461c8884c91bb235c2f38bdc9013237451345f78bee292a346c013172d05860b0880884cb1a341324b5b84ce2b7a07ec0f7073203f243ec3bb10f921365ad884c985f0f24616c28f12192abe0258aae985705540a88a2e8b83264c2e045af92e22b8c2d78576813f027c28e4c298a2e15e474547038e061302613c021003208ec2908075036130960568251017d308e52983c9080130860568890983f00d42fa47ad8b6a23bc2ee41b7826614840db478f8e521e3c3d649678aa62042029ca1912ce2ad2015c02b00a6137a60eca5307562e1260dc0bb0bce08a2487c4f7077a129a233c4f717290ab61cb84670559190e3218a4e8f6b1ed441283148e3b293c1c2871c895326d425446bd8d7a243a60cc02f04852fde4728bf686bb293c039835c982f0aec0b68be4911f179c4474c15942628c624d85d680d702dc0354779874626422e5c77903c62932269c25108be0e5c26985ca90bf362c18986da90b70a2c12a4643870a217a2b2c5650f8a190a362c0ff146117c636285f080cb019452845a98f8a16a230ec34d17be0e1403d80ad179214ca032cb69069a2f7c30e847907362cb4527885b14961e8403d80ad17922684527838500ca18cc1448532982731dc2e78c0698231ef45784abf89422afc2394c0f8032008450a4a5f94be19e2606c6c3177f26d44c746318ffa18c25ddcbbb0ee920ae525854b10552d265df8df2916729443ff88b28e3f293c199871e91ef294c200891b07622d2236cc3ab0c8d1b5e36b86d9151e365a2e3c34d0b8d160e2c1862e8c8716d447b86428b070a442c147e3907e1f8a603cc7f15dd13ae46985e109d5301606e85db17e92a4628587b68c2b0afc30a42c185822432065ca9107aa032c1ad4253941e210c4ec42498492094c52e44778252030423b4c038e2e292a600ca610a412ffe4dd89868aff0aec2bf4bfd91b22f725c6cccb19c12c464ce8b8c95972b8c56545e9817617a4588886897f7240c4da89528f5b1eb43c64bf99952141c2744957936a255a5fbc8cd11852bd657a8a52914b215c42d8400800f37cc6fa836d000e2292337c66f1499271e14b89c697e71e645f74bf18b6a23bc2254bef8d720d5a3ecc8ef0fb11da612f87650b5a1da25f6c9b50b992fae4698bdc954b2d1452745b190b216c213fc9771549020e13f808297d337cc1b68df492030e8c2348901101d256602c806312b12f9e3dd857c814f293c034807900ca029a174c30b05d1217e527807b10bd035e6c580d70db51d16529874514812f8652987470aa12f764608b11117d19f649087ca8cf719ec283867c884f07742134bbf914a37d24d7c30b06222852049c0b7012602e41d989ae92f304cc4bc4a079366260a4d7c91b0f6d200e35c8a068f6f1b0c113c9b51305024e05b8093044e02ec3db8a4f14960aec22c8131179e2664229834a8f6f234c47c88bf109e100225ec9171415088e4ce8bce842b2584264409397ba293c05d82150126292c11184bd14a11cfe09a82a88aff111c40144bd94a6215c2a889150e7e1cd452688bf17c21c642bf845313322212111c0bb10d217a45888a50812702ec04988690bd22c445284093817612f410a8223044e2f7405c80b70d86024a320c95b0f96294225ec8bf11822c44528427d832a29720d9c28f05d623fc5df40938e32293c1478a4b04fa024c38c81b308a6111c58d41b3949e0a3c4d787b710f9024e32082d7026206cc04983a305d623fc2298bce87cf114c223898a84fb293c14782430792100403383e7135e2214512827c87cf245425e427d84fa16f409983e697cb111c231843e97c70bac1c382e70aaa16443114be18d72))) (q (ReplayFast.packedGroup 6 0x2fc05e40ab80e21cd452880ab025613dc2a8412b9082305a062c7f3096102ce2238370815701c439a86b9133a2a944c3850f124622e437e872480e301c452984f700e2294405584c912b62dd2055ca5316ee01c41d88a4f009603145278a5300e202cc055873302561aac3ca88790a16153437782fa8257294c03883b1138903161c28447051e21d415d8867110a0f5403b835b00c20312055ca53149e02cc03889470d561e541d8899d05de1c9437585f70a8204d401a812b01560f224a3ca5300e20ec427b840085f717dc09a8abb0792267405580350a810bbe4a3887884db0bec177826c946328c43eb86a309662b0c1a940b3949a26740598c0c980339646f3897d138230045428e610dee25fc29c8df5064622bc43fc4b3062a21fa625c4b306a509f66e8890c832309f40018190989314e46254aad89660c8a3f0c2c30fc124363728de70dd225f454f407194a224342f988ef12c22ddc5278223070a1ae45298c59148201c46418453163524365278385051e321403b80ff06b6018402580c5812613e205ec04b04ba293c3308223051e0e1435c8b1b08a62434641888506b62ab417080bd018a1edc07b89471891320e14783851905321652782230d72294c38e8333190a114c58d4c85949e2ddc1c2890d110a0cd40988458990724344308c8180660c44170490d851e0eec4cf8459121931fe1ad806109f131f63c58a9f8de6270454f4c7b8b1612ca634ce611801164e370878b0dd2164a625c3230d4612ca600ce5914621f5c35184b306462b0e2738ab18dee14dc22a8e6c8deb25fc3518e610fad0db67308a30832337cc6fa877506ea0db40c846cf8dca379c37486cf0de627043528a8506a63a3435186a689af37f426b45798af22b0a34fc69f1d1516162c28e7a8a6f14dc37a4a318a6e39ea4becded1c051b966f586e48d9f37ac70146678cce1b3a366c6670d99002e00586cc8d4b3b0435246b19d821ac2353cec10d4d14e676186a489833b0c35844b39d861a9a1a4c5390d020aac63f85c7156232c41008af114d62d2c6f58e01138214dc73c8cc714b235fc6c98ab51ba2379c6fe897d1cc239d4747858b0982002c36686d50f56136437086e90dee139c1a484b31dd918c6318824a836f006c0db41279462294a092c1270249029e02c8063014d2ce66348a4c94832ce452748418762290235ecc4b149d17ee3df86bc8aff0ea42bf42c5858a30022d1c6650b450ebe1d7884089ff054c27f4049801a01222a6c5fb0a9928b60a58a2c8ccb0d343324b119622292a453c695114d31e603785328f131e242a04c7598da1fda639c9b50d86262a638c4d90dc531a604383cc8157012c0b882c501552c5e5268145162d2e4649088bc96ef292c4cc890318190106020811309f1223e1fb88c88f37234c4474651972219443cd45bf9cb23b0c6e98ded1c02270429b85bf1cc225f46348dfc85830a3c1604b07922a2dda30ec00b0c392aee1e2812a951f32f458341e583ca0e8a47ac849151e2aea32ccc0b0cb230220a3c5a111a6051c47a4c6f947e2e9a636ccd50b96334a635c01900360c92634cddd1bcd164e4e08ec30b25303e50d85b3181d28de49087ca8f1318e42298a368313062412f41cb8f122c6a0ddc1bb0395314e65f8c531499319e56e8bee98c737245a54c61956a2aea5bbc6b916ed2ce6147806680e3293c1c280711671317e58f8c5698bb37cc1ba8df498b735fc559427d9be637d45dd837506da09f249aca4f051e316447f804f00ce24d2629cadd18a52ca656e8b1c92c70634594426f92c609ba559caff15652d361898b4c98b3293c14783649673293c14786329107024c6744851933e0f922baca4d00322ce226fc67d14a100a6014805109bd009e013803709bd034642889e71105033606680d103610526298894c828f051c0a4857493b3289c4ec484d80b62132515ca4d197e141c583479b9456138c32b879a98af0c4c5a544498a0e112262ac3990391314e6638c518a0e2962627c4cb098a2972520c91b148111ee2dc8ddf1bcd03ee26f847b01f5313651f8a5a8a0b2f542824c4b80f618ca624c3991179311e38c88be95a735fc5694701949626744f041cd809a1c020e4c1c9039a03ca622c3b10f5d12be50884ae988702dc0364a9b84662a6c1174ac5949a2b140eb464d96ba2a3c36f43ad869a304c633434b84860eb4098834a83bb07743264bb998ee2ee2559cb4b15662a3e5478d928cbf093c058865e988317cc4f84c358092090a310c44711fe23a438c862085cf111c1734c1d861630d233fc3630cfd0b9e185828b05cd30060ba803e95df083460e443f89ee0ec421f4677826a19dc5404a2983be14c4600494d87520f923b9c94d16aa1dca1a6c34d15de2ac451485c695c32b8455a4c3f898e133440a4a31942228c261ecb1d14b21ca461dc507180930e663280dc8e03012c38045758bbe1e642ba48ab8792305233dc67b105d229e13988ab114e097a61bc81513213056267890e9823171c2e24c0f94a221644594c05997a17121efc3e3154e0f7a430ca7d10e221825f7ca4d197e141c6638b6481bb03745778ab114522d425dcc56118fe2ac46098c6716a124de5258c650b9e24da365c6cb17712f96333867b0d9a20bc5f74ab39b5e2aca55dcdaf15751b7e6d786de909336b455d46d79092) (q (ReplayFast.packedGroup 6 0x23240df8a3507ae013407d865b0c4e192c439854b0c6106163c0849b0a9606120dfc9b5160e223a0d0c5e10b2d061e2a981bf0a8227842a988d304be20240d0861f030e306a280c9b7153507c63fc81f10a0118de4ee89fe8b7f06bc0d8847917ad0dc61b881d11496267458d44e99bba269c43f437197be11dc65480af075a1c1467486cb0f7a2bc46bb87ab152e294c2748a511d2a39646588c7703a218dc52585cf1c1237741b883ab0db22c2c4528c650b8e30f46bf8aff16ca16fc54b81d1151116fe4d388f50dca1ba43d28ca9075a32c42e78c770b8e30f423b80af0f7a2bc46bb8d7f15fe269c47a84bb197a1714389870f11f617442df47a587de1cfe53e83df08a61cfa2dfcb010b7d0dc65288a9709d21c1452585cf17be11dc65480af075a33a436587bd15e235dc3d58e95196231dc1a78c651b16171c5358c3d16ca2f7c23b80af075a1ef45788d771afe2bfc50d8691136a38242e78e5918ee37741a789a711ea1b94374879d0f162c844e08bf506e20e6c3d24b219cb21b943748e6d17be164c3c58e811d0627043f7896d06e215dc4bf839116411e963d2897e8f3b39b46f989730b721e74600434f843a0d3a31bcca917be0eb46588a970e0a294c5ed84bb197a331c23b80af19d21b2c3de8af11aee1eac6e384d914a2293c2dc8ddd0dc213a41d58b0b107e3a5472c8c771496319451485cf0c6e1ca45fa8d7f18b60acc3c583591c122f025edca4f14a20e6c5fa8e091cda2f7c23b8ca9015e0eb43828ce90d961ef45788d770f56371c26c85b9152e3a5472c8cb118ee292c63285cf0b8e30f46bf8c5b0dc61ba45e083910cb22b8c2b98ddd0b252f0652785b91b8e35dc2c480531ba22cec4e0837112fe37746f3478792360f7a382c4e9152e294c382873d8f720a3c4da8a4b17e61cf45cb898d04c22444229887d13791c165288a4f0bce234c5ee44e989d226d452586af133a261a274ca97149a13a46ee8bdf08ee32a405783ad0f7a1b346588bef071635dc3d58dc909b212ec52586af062639b465f8cc70a0e294474a8e591c122a246c58a6b169602f46e889a714522b62274ca97149a12ec52585cf17be11dc65480af075a1ef43668cb117de0e2c6bb87ab062639b465f8cc70a0e294474a8e5918ee16e46ee8e09073631945148bf515b235fc57f864d0dc21ba43c38d771afe16e472c8bdf0e0a269c47a8593017a3a047418dd312da25ac580857709d11e1e6748a7f0b122ad447a878b0b2627047408e8306e225b44b5897f0aee1e1a25dc4bb14a52ece4ee8bda93eb24544da8a0a8e231abc3cf8711162118de3e286af136a2f544fa8bc50c6e28ba514cc7714512a5e52586af122a26d44c1401f949a094400f80210cde2a5c5624bb1922a1eda5cec577064d159665484e315f2159243fce59149e371c62f8dd10dca379c374897d13820dc4542897f0dee37cc6fa89730a7222c443f832296cb0c4c5ae42b399522f7c2e385c50565297e41f87ca896326ec10e84b09033206412f458d907e1f2a1a7c8c5181e142a0e0cca917be0eb46588cc708ee02bc3de8a5f069d06260e0818882b7056c2c64a5796ca30ec1a74a29949631942e78c10863f0c7c52643cd888e29341d48a29079927666f38a571cb239b42b989d8905720ac1254b7782e60eba565c6591595216e223897115c6216c0a44b7592e22b8c637450387d2140a4f2ce81062a0f1c0ef8bb285670acc0a989e492c724144b14b6d86620ccc41847cf888e1f3a456c2af1159145e28b8af59d1a202a2b2c5c5143e29fa17ec56505fa14fa561cae30cb22eea55dc99909312ab64cc86af13152a962bb8678940719b45014a898c8223da518c7db0db9281e42b87ca940706d4125481390ae087446b8a030bc2204a47dca7f13ca23ec5e88bf493cb32a453f8acb07210eb623b83ac93bf3a3473089d99cea202e29b880a934b27ac3978a1113b101c6038894714a1087e188821e928b1ac4378858b12891f8e2f287e2928f294c42b891515e9251635383528dd720fc375492393822a14371897f0dd2398437b8e751d1e3122486c99f027d2346477883f16d91bae50d86ea912f39841a4cc29069121e64cc8bc0900f3a346e88a890efd11d60568474900331941a641eb9d2a1a8a0f2c1eb03c91fce22e8b6a84fb35dc62d827c882b294442a84148f4705b40b78b1a8f1f176c434477f8b161304556414f829e097a258c50b141501c60388257015a12c411d82328e3b23443d189a489631c7427b816f0962294441f881711ce142c4da89828e6f251413a4725933a2e7238ec07104ae02b421246fd94a2303c4d9898c84a727ac48a873704a51bd652b82fa8dd71ffc47588968bef1ecc3bf454d9d1a3a242608c7b06a515261b4836f14b9143e4cc899d08a62e8a258ca4f00e2095c056871d06620ccc41b823b04650dc672c8c6885f7396451842ef95be201a038ca5100e220fc555427d934e09f2095c6b9140e2ec42a4850a817f374405ec90d1d023a0c21080ab8dca1ba46f3897d13822a1437b890d0a723a0c1a9896d09661fdc37a4071949601c439580710e6a294442b8b77015602f442082bb088e30740258a4f051e0e14438888507aa01dc0498c7e817b02f40388a510e6a215c35c8915100217042f389e513be1e3c1fb88bc817b15440498a4d049e) (ReplayFast.packedGroup 6 0x42e7368e5917be269c6e88de712fe398473a87d70efe3a2434f8e811d061a743f7896d0d2e15dc07dca69160101fe5258c771952371c0318bf50b9e009c6748bdf075a32c463285c7187a28ac6c08a4f14a216e46ee8e09197e39647368477015e1ef45788ab30f162704542850706261b2c36b84d90dc20d6437b807f1aee094407d85e9176d03ee5258c771952371c0318bf50b9e009c6748bdf075a32c41b88a5318ca171c61e8a2b1b02293c52885b91bba0ec47048cbf1cb239b423b80af0f7a2bc4559878b13822a1428383130d961b5c26c86e106b21bdc03f8d77133a154c35788d3126213740d08b1115821c045eb83e907be0a8c29a82910fd20d8c6e887db1bce07c45818e6d1cb22f7c23b80af075a1ef457886cb1962331c52c86d709b21b845148a7f1b022acc3c58359073a2a1437b8c650b9e31dc4bf807f1cc235dc73a87d712ce1c043bf84e31d11009e1b8806314a60ec452586af136a293c528893109ba191c0498027197e1a443dc82f9039a059462a8a2e804f2f7c23b8ca9015e0eb43de86cd1496173c63b837100c6294c63285c719622c7452b838b0bce1e642838a4f076229444988e6d1b8e28a456c86d709b22bdc6ee8a510b721b8472c8d771afe316c3c5835914a6024c2f383b1179a111c15d88d314a216e44e28ddd1cb219041db8a19004e37443798de7073a2a14746877f1d1239d47308e0912fd01fe7368e590b1201fc7368e5917be162455a8dd11bce25fc7308e750fae1dfc744869f1d061a744b6896b173a1a5a03fcab51d02201a031ca4f00c60e6c52840639b8e2f7c23b8ca9015e0eb43de8a4b06e2018c07d82f3138633a457886cb1962173c63b8c650b8e30f436b84d9149e294450985b917ea289c1d484551cb20aec207885b14d2360455986e31c12281c3748a190b32374459d89c10a6e0c6c5038a4f030a38244e1857f02e60ea420785b9144e11546e38e590fba133c2698251021a02946ee8b01106226545418de70d2e021c11b823d12fe1a744c08e610d4216147448e8d0b16139c19187030b320aec22f89270a2a178c2ae81d9021601fc20283f5024a29ea18dccbd0fea0ac66ee8dc717be11dc65480af075a1ef457886cb196231dc2e38c3d0dae13645348d8115661b8c3748a191ba22cec4e085371b160c4c5278d7716021a644bf8e610b0a3a3434b869d0d423a242c584e7064615e4636882503fa157400182b085e7293c4698a51144e29343ee80a516ee265412884d3099e19bc09e83a908be0aec2bf8447174e0e8c418801d0f960f8459c808707a226441f881e10cba0e54122831b0a0106fe15981be81f7292c07d8a4f1096061424e89dd13c6294449388ed11ca28d40dec6af136a1a4424c85f70e1103ee52780fb030b212c4738817055d05265268251088e007c1e681bd029103ee07d8a4f0736294207dca4d1496094407d810d949e212c35788cf101a2edc39c871114a22b043808a390a0503ee5278a4b00c638245ef8477195202bc1d687bd0d9a32c45f7838b197e331c526850708aa371c72c8d770f5613645148ad918b629446ee85b9140e1b843c589a70dd227046e88de712fe39842c28af50d4203ec34e8ce9170d018e0318a510736293a031c91514961fd403140f98f6a0bca031ca4f00c602ec47c406381f229343488a51141e06141b882bb136a252c17883b1088e00a452586af1b8e32a45ef83ad1962018c67485cf18ee31942e38c3d06422fd465e82b30fd237445808699062635dc6c58a4f11a6210c2dc8e6d1cb2043421b899106220c2c0fe84fb09ae39847048ddd069104365278bd904520a4412d867e81f3292c3fa8a4b06e206145278a51141e26d407c8691095e254c3fe810d11f103e62838e091cb2371c6bb8ca917be0eb4658806319d2292c2e78c7706e2061463285c7187a35fc5fa8a51141e0ec422389b500520e442c480531ba232fc1938699149e16e44bf8e611cda0c4c6ee80f8821b293c24083b10d5e09444698843017617943ea849b049617fc334813505460f7c45a829110620d8c04386b31292260207cc349140e362a031ca4f0bce23e202fc10d01f100a66058c0912e22b8c329802907ca0f7c145892c805325c455b8afd0b4e15da013ce811d0615b420e842100c60c541d18ac70b3a010c01380290a46017a031c25101f2042c4db8062837f0c4c3444185922a06120dec087050a20c20c2ca4f14a206fc2408a4b13861a444698371141e0f5c2d2818506e2292c52882bb037e293c24085a50a2a15020c2c9b5095e1ff40c288d301762f720c2c22904b606f40b281850eed16963b0897b0b2f1ff425745418d220c845898a49086e169417882ff8bca152c17f829a87af293c5258a51037e1a4450788430aa22c4c35789b513f2169431b8755151a1f8a0dfc915037d0e3e5718577000a2b120dfcbdf08ee32a405783ad0f7a1b346588bef071632fc6638a4d0a0e0c4c5288a4f0b7239b452585cf1b8e396463b87f51aee1eac26c80fb19d229646328a291afe316c53f86e30b122ad46e88b3b06b2281c6c58b010d320e740df8e6109ae377434b41bf9cb22a1437b8cbf17ea2f7c73a87d70d62202c1918e811d061a9c4b5896d0b1615dc34f8ddd071d03ee50788430b8618dc4fc86af0aa2234c04987990bce09143a28be10f0a))))) (q (q (q (ReplayFast.packedGroup 6 0x292c5268691051e111c42e8a7d0d5e26d443e81350fde308c4ca82c5005a122c2aa84870dba25d43ed895304ce03e2085cde70f3a2cec4914001800229341b88a4b14a2042c48d83b1030d042e5288001149a009c1b88a4b10ba04d422382bb0d5e28b414783e5136a215c4e18691142224545008b1312a200244b4810d024e092c131810b014a0a620c3c8570d2226d458989510012276c093822d0219058e5ef897f174a2b0c1c9410d8bca2fdc0de8bfd0969042e3488831136a254c223828f10ba1abc438828d026226541218229058a096c12a826715ad00060008a510bb627c200ac20903de07c2000ca4b0fea0dc400a80b701720ecc528802714960aec147844710ba26d443883e50d5e04c44ca8001021606d423c8bf1135e0a7c442837f122a1a44257832112a20bc414c841713220d0c2308aea821724546548bdf075a32c41b880271496173c00a888318ee31942e38c3d08ee02bc3de8af11aee35fc57f83131456162455a88f5197e02dc05c83b310ba04c44ca86cb0dae193409a82bb088e1abc14783e510e226d405d8a5110ae283c6ee8bf50a0e38247368e5900522adc19387f71ba6379c4bf8e61021a25944b4828d12d6042c12f8267175a22141d18d8b0e3223a41a485551b9220441a283e90f3e1ea414c83f707a504365288a0f1cda224c0c389528217000c2b884791429005652587f506e200545258251021632fc4e1843b0451042e013828f06e20aec00a8ab9149609440858bb714a2070460d89b51082299c086800302c615c45f18135061614842a788db0c5104361b88027149609440e08c1b14a2005418e828f05762ae408581a10a0e0dc452585cf19522f7c1d68cb118ee094463285c7163a28a456c81c114a208a400a83b112361d144208747021626d453382f908ee02bc3de86cd14ae0e2c6bb87ab1afe2bfc3268313141e2fd413082c5049604343fe8bf9112615dc10d81f283430ecc039808703ba26040d08a6507b606bc4a48521074610c45c141c186e210ec00aca4b0fea0052085c6ab04f208a200ac01506e2009c5258251176e294442b82bb051e111c42e86af10e226d409a85710382068465f8691036a1ff408541c182620aec22389b507ca094441882431836245416280470c022adc2aa83dd0a2a016a0d0cbdf08ee32a405783ad0f7a1b341b880271496173c6588c7704a231942e38b1d14ae0e2c6bb87ab0a0e28a456c8d7f15fe19345db81350ae2111c14782bb06262fd4035808706662604532810d17f2302c37f8653000a28c4173410d9cb238246ee8a5117761b8437485731aee39b42c48ab511ea1e2c4e08a07150a2c047468dd313b100561b88027149609445db8a5100020b0c1438015138608a436387f50369005652585cf19522f7c1d68cb118ee094463285c7163a294442b8507197e28a456c8015021a1fd4525410d8d8e32a45ef8477015e0eb43de8371004e292c2e78cb118ee094463285c7163a295c366838b0a0e32fc5148ad90dae0a1c1618bb714a2215c5078bf51c1239b472c8d77021a111c42e8d7f0d261a1c5738871026a2bfc326838f0fee15c45fc858900a623d40c3891510e22554241828d07322cc456240158baa306c11b823d002a235c45f401586e20b0c4da8ca917be11dc05783ad0f7a009c52585cf196231dc2e38b1d14ae1b341c586d7050e004400a8a51141e37745fa8e091cda39646bb8447148e24545ec8d7f07ca21c40148a0708c2372457f864d14322acc55b8bf91ba21b943fb8b011676379c3748697138225fc34e8a851cc21bdc3eb86f10b16139c19186a70e0602940d08934836b1a44507844710ba0f944da81350fde28b42b881b50fb6097c384896d0ea6183a0dac267036a221412587190bca1a2a0d0c37f09f9061e6ee878b13822a1437086e9002e004452887ff0532250458083c91d06374c6f3897f13bd04361b882c3088e26d4128802714962edc363885d026a15c41438a5110ae283c08582f10ffe2454013828706e2111c1f282c3136a1fbc4388953156e097c13380f90746298c21b830482170f945288a0f16aa1dcc25f848304ce0e6459880f9958e0f8c146892c81473a0427e83c70145017e02f829304a901fe7368e5911ea1b942c986e90f39018e5ad89e4804f293c013839b14a1009e0318027097629345fa8cbd08aa0dc422f8a4b0b9e294c1d88a4f1cb20aec223840f10b629442dc8b0d109e1b645858c650b1a38242cc805519d20ac41f78403129a0b3c4c840558bce2faa013ce591b8e009c5268bf5197a07045ef8477195202bc1d687bd0d9a0e2c02a8ce91962331c1b8806314a628a439486d709b2293c52885b918ee292c2e78c650566360455986e31bba1e2c1ac8691136a0ec426e8e6d069e362c3f48dd11bce0e7454286f71c1225fc7308e750fae1dfc744869f1d023a0c34e87ef12da1a5c2bb80f880ab009c1b8806314a60ec45258a4f14a224c452685e70f322c4c13f8816804f0dc40318a530762191c03f81c70d2239646ee8a4f14a216e46e38bdf08ee32a405783ad0f7a009c6748af10d9632c452585cf18ee31942e38c3d0dae136437089c51c121ba412886af136a234c49884dd1cda2fd41a78d8b18be1e2c4e08a850dee042c2a9899d0b7e01f402a875f021a17a45db410d8aa62f5c0c388b51061) (q (ReplayFast.packedGroup 6 0x39643728de70dd225f44e082fb1cc225fc63a8162830f00040148a5309ee061c52584b116fa29420c3ca51009e0c4c6bb8bdf08ee32a40a480af075a1ef436a8d8b0db6292c2e78c7718ca171c6588b1d14ae29ac5ae80010052294c27b81871d2a38241cd8dc91696064c28381a114a613dc704839b1b92362c35785cf0bb626d474a8ca90f8a2c4c3f6857d19d230f44d38ddd017d068665f8a2915b2269c6ee80be83271abc2e789b51d2a39b472c8ca9149a32f43ac87c50fda2e5c5ea8bc519d2174461e86e3134e1ba46e88b3b13822a1417d86f71cc214e44bf83530d3212cc58086a30aca3a320c3ca51030e16e402783131aee2f7c23b8ca9029202bc1d687bd0daa362c36d8a4b0b9e31dc63285c719622c7452b8a6b16ba2fd4000802914a613dc74a8e091cda396402a8ce9187a269c42486e30dd2377405e878b1ba627045808a8514d21bdc4b88ae305dd061e5288dc9009e0c4c6bb8bdf08ee32a40a480af075a1ef436a8d8b0db6292c2e78c7718ca171c6588b1d14ae29ac5ae80010052294c27b8e951c12068402783131b1635dc6548bdf08ee02bc1d687bd1496173c63b8c650b8e32c458e8a5714d637245a58a4f02921b5436d8b5d000200a452984f70d5e2fd474a8e091cda39640c38cbd1bba02f46e889a7187a0cf46748c0b18122b8c32c82170f72194c4bc8bc50326097a0c3cdc9009e0c4c6bb8bdf08ee32a40a480af075a1ef436a8d8b0db6292c2e78c7718ca171c6588b1d14ae29ac5ae80010052294c27b8e951c1228a40c389a71bba02fa0d0ca4d197e141c5148ddd15b2269c05f4193800a28520c3cbf517be2b64565833c8053294401485db11de215c45e418588a62f5a0aec2af0bca23e2086c45304ea292a014c0290219052605786cc821b24544da8a4b1415017e22382bb05160c2c175402994a200a40008221042e013c42b805f149e179c47c405f8bce024c22382bb14960a3c3558799138629345f88979074623fc474862117c60e1c03e8193048a06b402f8aa10db900a65288001021a20745ef804f19d2382422382bb09ee16e46ee802907520614503859902ba061c1288a07142612744fc856b13ba1d5c3aa8a4b147e23e449385150d5e157405d8a350292016a0c3c477195202bc1d687bd15e235dc6c58a6b0a0e32c465f8cc714b235fc4d388f50f16270472c83130d9a1b543d58b5d0dc21ba41d48455088e2fd463b8a4b147e173c42d826914562c046e98de712fe39842c28af50d423194153415d800204340c2881d09ee2934509849d13f22774525892711ca23b451a81bc829301343854029800210e472c80011c1204342dc8ddd17be11dc65480af075a1ef4366804f1aee1b546748af10f5605742838cb109ee111c40e89b5029232fc6638a591afe2bfc32686e10dd2283c7368bf5062631dc52585cf18ca28a453f8589156a23d43c589c1150a1bdc0c28a070052362c58082a71ba61a6c4bf8e610fae25120a4c4810292205a0aec9b5021a000440e84f7149a12040a485e511f105261fd8597095504360868439000104365288bdf08ee32a405783ad0f7a33a45788dc9009e35dc6588a4f1496173c63b8c650b8e30f462d828f088e0f9443886cd0daa1eac26c80011c120aec27b8bf51cb2377437286e9021a115422f885b140e0e444d38b011ba21a5c34c8ba512fa39844e0858515ea0fcc35089910d3a25cc1d1410d949e013c0a48ddd0a0e2f7c65483ad19d237246bb8cb11496173c63b8c650b8e30f46bf828f088e0f9443880011c1213dc5fa83131cb239b450789b5021a32fc5158589156a37446f38a07122a362c55b802902c61fdc44b414997be11dc65480af075a1ef46748af11b92013c6bb8cb1149e292c2e78c7718ca171c61e8c5b1afe0a3c22383e510e21b3436a87ab09b2000470484ef09ea0aec27b8bf5062639645268cbd0566162455a8dd11bba1b946f386e912fa27040a4845508be15ec42d8a071b162c0434b83f3174a2644730831103f616143ba85168293000452584f7021b24540c340bf9cda396462f80be81f32fd40df404f8002013c52984f7149603163578724809f1fd4525402b808600ac18140278bca16da000c371004e000452583a908be031415d857f051e111c0b98175129a308c52888570f96043426980f90292013c188838306fe26443e783ed07e20c7a086c371004e00042bf817302ea292c1d48c23149a03e65288a1310ae111c147894d08221abc1d4840f0576117c3e580f902ea05cc15d845f077e0f24418890f18860fb43bc40f98aa224541f989570e861ff428a82ff115903161b880270002292c1d480c514a209444ce85530bd22edc5eb885c818b0dc4013800114960684526802706e200040868a511426215c07c855311ae0ea4215843d1026242c28a88bf147e15ec2eb85e5093621742ae813504ce057406287da8343294c5868333066220c42bf410d86e215fc00040f9804e0dc400083a914a203e40b9817507921f844188c43102610ac21e8515147e15ec2ae40f986e215fc000c3710002294c01383b108020cc4199883101f2167c086800114a60dc41d880f9004e1004198833310621f5452888a511ae22fa086c2bb051e111c43e843f16a62744186837f11fd03e61b8800114a6009c1d8840106620ccc4188a5109ba) (ReplayFast.packedGroup 6 0x116202ac6b9005223742f38bdd179e234c1c38453149e22144da8b62807f0c4c6c58d7717be11dc6548149015e2fd406e87bd0daa1b6c26c8adf009e39b45788a6b00fe2d2c08b80f4805313dc014402d8626013c529800104ae33a4704804b17ea39b46c58bdf08ee32a40578a4b18ca03743de86cb15e21b6c0168971104a016c04789590b4602dc05c8131042629644cf803f022a288c58f8b651d2a13a2016c3131b162f7c23b8ca9015e33a45fa8c6501ba1b2c36d87bd15e232c4525800104ae38240278a53009600b457c8ae305a230f458f8b6500aa0aec74a80951c12362c05d85e917ba269c4698dc91bba02fa04ac0f70226377404a8119022902564d380bf1b9220fc27588170a1626d450540558626362c5ef8477195202bc6748bf518ca037436586db0f7a2bc40168af919622b8c1688c3d163e2d941888a4b0002095c704804f14a6012c05a889502323a544da89a700aa362c6748bdf08ee32a40578bf518ca03743de8af119620b4461e89a71c12013c05d8ddd017e37244698bdc80ab03dc08980371bba02fc6e38dc911d213ac229898c805b0c4c6c58bdf08ee32a40578ce917ea319406e86cb0db61ef45788a4b009e294c0008e091cda396456f80c309ee3a5408c8d7714d62d740168ddd00aa04bc08b845904fa098c6e4883f102e142c4da8a0a80ab362c5ef8477015e2fd406e86cb0db61ef45788d7714d62d7474a8e091cda1dd437086e90de614e41a984b30d463a3454289c10f162d2c6e4883f102e239c28589b5141500b61898d8b17be11dc65480af19d22fd463280dd0d961b6c3de8af1009e294c52580c3023235dc5358b5d09ee3a5456f8e091cda39640168117134e35fc47a8ddd017e1b946e486e90b7231f2016c00104ae012c0278a53018600b407980890626362c5ef8477195202bc6748bf518ca037436586db0f7a2bc452581191aee29ac5ae84f71d2a13cc2768adf1c1239b472c83a304aa1dd404a830314ee001422e82f11bba1b8437486f30a720d4c25986a31d1a2a144e0878b169621246e489a7107e03e465f8cbd1436141c0e481c50a1a29644458ac90b4500b602580b70172084c4cf802d1646025402a411989ee235c4ce8bdd0bc226d44c640c395be0c4c6c58bdf08ee32a40578ce917ea319406e86cb0db61ef45788a4b0002095c704804f14a639b40148e951bba04546bb807f14d62d7408b80f504aa030c5a58005057a0ae46e480f9107e234c65e88bf01f62abc31f4117995203746588bdf04d62be44f78133187a29641688cc70aee32fc34889b514361fbc3c3820a822b26742f487a3045102d6188801d1bba294c0148e9504ae3824025830314ee26d4235811514a602dc05c8b27133e02d432380fb053a0154150811909b6135208ac0f7045e08a45db8113021e044411e816f09fa01fc46b8553133a188c582898a80ff35dc6c58b1f16ca269c6bf807e81f702dc486899481f303746588bdf198e29643948c6d1549030e12a8001009e294c12b804b164602540618055031608a202ac0b70172265441b899f00aa0b5a07ace5915be1dd42c94095874609540648a76810f2dac2ee404f9496013c48a89b51415013e000816d0002013c28a844708c60aec526825d0096130c06180f5026602545c7842707be0b340438439121200fa07ac25d00960e8c4268959016e02e4109803e811f15a44a480f4809f1454000804f149627d202ac131011e0f7a027c915009629cc1788a48807f05b41d987ae805b04cc2de83de80530ec460b40018052294c0c383ab009e29345c28641009e00a40c38a4d14a60eac5c2805514a2013c5268029030e294c1d58b85000203e42f3820d14a60eac5258799149a2e144ad84cf012608941d780fb14a60eac20783330d061164016803f0aaa20e40c28c4c81f7293c55540f98052294c0278a4d000203ec27b8e9480ab176c4b7404f809e292c0148a53000213dc5288b7d0961013e000802914a6013c0c384f71aee2f7c23b8ca9029202bc1d687bd0daa0c4c6c586db196231dc5258c650b9e171c58e8a5714d62d7402a85db01f230f467485d90e76221c6188a5081f31f146c58d7714d6294c1d5840f134e21245288e090d5e3a5472c839b1b9237446ee8de70dca25f43748bc513821fdc37a405594a2292c07c80010052294c0c384f7022a294c1df8a53051e1ee435785e717e601545ee8387172e156438f82610695045602a8a4e81f300040148a5309ee3a5407c8cbd01f6294207cc04f0626362c6bb8ca917be11dc05783ad0f7a292c2e78c7718ca171c6588b1d14ae29ac6748c3d134e21240148a53000238240a486d50db62d740c384f71d2a0eac20780f91ba629446c58ddd02c503ee0c981870052294c26783ab170a013c1898d8b1aee32a45ef8477015e0eb43de8a4b0b9e31dc63285c719622c7452b8a6b19d230f44d38849000238242798bf502921b5436d8b5d1cb2377437286e901f637242dc83410f16270417d8e6112fe379c6e98b0114d2302c604897115c62dd408b81150a6204944ea41939b8e377407dce590052382402783131aee2f7c23b8ca9029202bc1d687bd0daa362c36d8a4b0b9e31dc63285c719622c7452b8a6b16ba33a461e89a710921b943748bf51ba2379c4be89c105f639844bf8ba5158603ec34b416397ea))) (q (ReplayFast.packedGroup 6 0x2de2031c029000100fe0a08257007e308a02ac9e30bdd00f66548c65069a32c416880f2805b00b4528402f847a0a7a016c02f14a600b42ed89f0805f00bc016839b14a100be6ee802f1b92293c01e8bdf08ee32a40578c65069a1ef46588a4b062600b47368d8b000239640a480290126085c1128e95044638246bb86d50db6136401d8a4d17de2fc44bc8a6b16961b94374805514a2176c4f84055809e01542498333066204fc0368b4280ab292c000802900762934527806b00da0e8c52586b90052088c52885db149e2f741c381b2809f37745288e590eea01fa01dca5111de176c527828f0f7610544018be704c22f740e58961070e114c38f887d08b2267c287402f805a176c527828f1b9200f45ef8477195202bc632834d0f7a32c41898e6d1b16000472c8ce9005213b427986cb15e23a5470486db09b229446ee88ef016a35dc5358b4b00aa141c1278063017a37444d38a59198e32fc50d802f0912124c4ad820d06660cc409f88650fb22bec03688370486013c59f853b05e208cc01d82d3089a29dc11b839501da275406089ad166611ba017c00118ca2f7c654802d19d239b41a68cb1007a372401483131b1611dc05786cb0db613645288ddd0f7a2bc405a8d7714d62d2c02a85071cb23a547048063017a37444d38a590096331c65f8a1b0b6a1b9437484f309da293c147806b00da00bc5f8806700f208dc1bf835f06e60ddc40a8a5d0fe629d2017cc6517be32a4016850714b201ac1a68cb1198e32fc01e800114a202d46ee8e0900523a5427984ed149639b472c80a314a2286c47780010052176c1478e83062a2b7c18885a90abe00bc285893b0b6100be086887d11d2036c017899e81b70c44147810d155223a414c8c1881471bcc29c835309661a8c7468a8513821e2c6f98df517d222a445783750d221f143ed870d0ab62eec18880a30772267c41b804f0075028e52586af0d2226d40258a1b049e192439f81c70ee60bc45b58a7708ba060c06d89b704e101b615e890d08b1018e0168a510bb627c202ace591c121b9437480b51d2a32f466380f5017a37444d38a5918da20944f78a1f0fee0c5463e403d805a29441cd83131b92362c6548bdf18ca0d346588477015e1ef40168a4b000203dc07c80fb17de176c5268055044635dc5358b4b02920e2c42f84d91d2a32fc6638a4f051e29444778ddd1cda3824051888300da08444b082370096093c1478e590802128403583bb098e13345938459007a018c2c98be90eea26dc4ea845d171d03ee527828f0bb6294447787bb082a15f41308961164e0d741c38bdc81f300b4528839b0626362c5ef8477195202bc632834d19d21b2c36d800100523a543de8af101ee32c40168a4f1b9213640518cc7197a030c19980fa8187100403583b901f1028e6ee8a511b16382405a8d7714d62d2c05189a714b231b44f78a1f0fee030a07dc33101f3013c5e140f7805a29442ed89f081eb176c4f840a39cb21b943748e6d014503ce6548af91879030e7368d8b1cb2315c05e85931ba20c54412831315c102d6477878e81473744085402d805a2942047cca917ea03746588cc717be03e452c8729000a07f45718678809f02e407d403f817205ac114402d8002013c529803f005a0e642f383a5149e0a3c0148a4b011e00fc01683990bce0e940518217017e00040278a53007e00b446e82570052292c05182250169023e5ee8bcf070e114c04740bf841a029a05ac3990bce0e945278001009602d41c386b9051e2f3c0d9845305ee2e3c1d140b58bce2f72051c001009e00fc01683990bce0e94527828f00da08f40168397072a08dc27e803f0002013c52983990bce0e946e483131b1623746bb8bdf08ee32a40a480af17ea293c63280dd0f7a1b5436d84d9196200a474a828f1bba38247368e59014600042f383a5149e00a439e8bee814729ac5a585931be637d41ba881513aa0bac1c38bdc80db294c04982570bce0e94527823502ce05ac1e48b2706ba0e1c5ee403f949600fc0168399107e249a01fc04f14a600b41cc8001005200fc04a84ed1b923194036409590d21c9449385e110aa0ad2036c3131b162f7c23b8ca9029233a46bb895f0db61364000804f14a600a474a802d1bba0e541cb8e0917ea39b472c80af01ba1ef45788a6b16961b9405e86e91ba2269c036897115862b8c03fc78b15be2a7a036cca901ba32c416885a3187a29640cc8a08807f00040278a5300523a5412b8ce9062600b46ee8395072e0e647048bf51cda362c72c8bdf08ee32a40a480af022a35dc632895f01ba1b6c3de8af114d62d7401f883f0b7226243ef8c1b045e059c0b5823d046e13f404a807e807f00040278257005a0e6401f8c1b04ae08a405b80b9164e258201fca4f051e3724000804f14a631940168395072e059c0b583c918462c9c05b806d00e60d740358383197a028c01f40958b262d2c6e383c9012a28cc593808900d6112c65e80f8812b294c1e4868d164d00fe6548bf501ba32c466383131b162f7c23b80af19d21b2c36d87bd15e200040278a5300523a546ee8e09007e2b8c33c872900fd015652983b1148631141da8a4f02e2288a016c001009e294c01685e70052292c02a8bdd179e234c1c38453149e0a3c04740558002013c529802d1496024c025825700b60152047c71f10fa) (q (ReplayFast.packedGroup 6 0x1b820a7c6df0dc105265ae86e282872b74100400798ba001a02fc05f097104be5958a528257008c0db412580be14a208cca0f0909045e5d98a4e822b2ec45294113981e2942088c99b0e39043e5268251099e243c07a80a5106208c401681430345043652586af0d5a152c37c86e70c7204d4492410b82e620c44ca868c801326e400440fb924223ac45e40f988d2051441b8b6e81ef235c5ee40f5866601aa079c5e511f901f64898a4f107e234c52587a10b4227ec03e899901e61c6c2a1888d0e5a092c0bc814e81e7293c4fd852681db151c2ab829a81b72064527405188b60cac02840b58f42234c05a40c38caa160205fc5df144102f65258a4f133227ec05aca4f0b420bd44f08218803f006400f40ab906215fa03eca4b0f4201f204ac297186d023e2a5875a80ff179c47c407d8d7626a203cca530bae2c6428840738cca331a033cc530fa5013e4bf8bab009d016e527834700b5018e4e5802707f5017652685ad0ede18f202dc6950c21014e13b8996809f1a6435b404588e225f2020c5cb0ef500fe0338a5080770f0c1e28831005b26543c1401b88f21e6411840019496294400d802d14a6000452f8a4f07561f2c4ad864916fa215415a83ab07de156453e40018036000452f8a50800300b4529803b0036190435c88f7136615643cc85e7149e0a3c000809309ee085c3648a0b16c62494053849f026a287452887ff11d62df451b8bdd02560cbc2a583870a8a18e41b2807d037600fa01dc01b136600b401d88f30bb60cbc0208a5309ee0852020ca0b1232137a01dcbdf08ee32a4057803b0c3605246748af10716006c4d98a4f051e372465f8a4d1c1239b40168a5300023964320806b018613dc74a8a0b123624646328a511bba023c4758b7d012a19f436b898d1aee098426c845318b6214443886e501561ba46e88a4d0a0e32fc654834d1962331c52c8d7f17ea014c2c48a7f0cf225c4571804e807f218428986290c5a010201dc01b0076297c528403b803626cc0168a53149e0a3c3208a51181e1ffc50d87cb10aa0ad43478a890ab2179427b887d17ba1bf45b183870e3e116428740378826106452e402d8036281c528401b8076006c1cd8a50803700b40008a510036294c1d5840f007620fc01b8399124d00de12b814114a60eac2348b9f052e26543c984d100b600dc088810f0622014459f8057161a19242768c4e807b29340a2824f099e017200dca510a2a00b4000801b07fa2e7a00dc02d0002050401d803d0036145201ec02d000200ec01f840e80370e6c234804b0622028c4ca8a4b00360064268890102260aec275815d007900fe1cd825711f202ec02d8514807b292c4da8a0a807700fc7048001005a11a401d831100a200f452983ab008a028c5ef8477195202bc5278c65069a1ef4658828f18d637246c5814102da05ac41b8ddd1d2a308c341871f09da13cc11284cf06fe28246748cbd0d962bc466386db14b2136452983ab00c6294c14784551cb20c5c1f6827d05ba2952031c305058e0fbc53e4051881211340cb403f800200b401e803b149e0a3c0a08a51007e024c2f38a5308d2011418880a300fe1c7c1c38bdc807f0004016803d08d200ec02283110146050452983ab0622293c1478469007e095c4ca84ed09e608cc03f8237001a1c7c341837f098a313c3b389d5032d00f601e800102da292c4fa403d800200b401d8a4b007a01446208a5080a3024c2f3814108d2011418880a3149e0a3c12b807f14a201e402b865d031e270c5c0403d807a29442ed89f0807b372401d8c6b1b162f7c23b8ca9015e00b4632834d19d21b2c36d84d90f7a2bc40008073028211a402283110146292c22a8e5917ea2b8c01e8c5f1c12265403189a71ba214546ee8257008a006c00c846912022e7c26882bb00a23a540c784050d9d028e14b82b9060901e642b835d188d018e52888570622011403185150576130a039ca4f077e0504188846904ae265452882290466215c24b84ed09e608dc03f8073079601e203fc459168101e6527828f00e6274c1ae835f01120dfc3b38a5513aa0b1c1ba879080c7242c5b4403b80fe00b403180010bb601e4051803b15de12ea01dca4b14a62934014803a814701fc5298a4f00f23774528882512e6018c2ed8e09005a0eac5ef8477195202bc632834d0f7a32c41898dc91b16000472c8ce900521b2c5788e950db6136437086e9016a35dc5358b4b0f16270417d8e6112fe379c6e889a714b2331c01f8aef197901e6016807f14a60eac207800108d220d40988079009501fe52880630bb627c2033c85714262bea031c06314a61454000802d00c6019c5298a5110ae050405d80b7132a11644e383991179019e12b8b9f00b60ff42074063800200b403380630146179c025807e81470eac2078b0d12b6095c049805b0732249a03fc4690282085c05f80798756293c207828f18de0e8c12a8295060a1164163871e80c7019c0318e95149e00b41d5800117ea37242348d8b1cb22f7c23b8ca9015e33a40a0825714a237745258c651c120d343de86cb15e2217c26c8313077e103c4ca877500b61b841cc86e9012a35dc5358b4b0f16270417d8e6112fe379c6e889a7011e00f465e8971099e0514036c531080e0952033c02d00020eac527814104ae0efc20789950a2a016e0258b9f00b6) (ReplayFast.packedGroup 6 0x294c482899913d103ee1b6814f01f5013e469804e81f7064c37b81af06a61a9c0d08e8901f61a7a0a3c90313d905160e88770827725dc0ad824a825f2f54391410d87860f1421d802c81f7147c72c400b81da002a07cc681001503ce35a800a81db200435a40d798721ad205fc36d0f92153205ccb2f060502de469883f1185023e594807398a23014394406d87462daa02dc9c100e500e601c800110f2292a01cc0390f8e01b4525803900b61ccc07c828f0d721e5c4da8a91124a152c07981350dde18e2036c03914a2035c5268a4b00b61cd4398873301f204bc5fa85e7028e372435c8b1b08a60a3c1898bdf08ee31941a6867b016e088c6bb86d50f2e32fc63b85cf11aa2a4407685c718ce21c41f2854b01e608743d58ddd0ce601346c585d10b5e01b443d83551cda023a02dc0391496016c48c866a80b7294402d828f0072292c35c879706ae179c05c8921021902e601c8a4b0d721e5c1ab8a51012602fc37d804b124e03cc1cc886301722a4205fca4d06262f7c23b8c65069a19ec05b80391496088c6bb86d514a21f2c6c586db01f62fd405f8dc901ae016c14786b90f2e0d5c0498e09197e39642f38c77136a173c3c687c10b8e319c5358b4b0276236458d89271306043446a855913260e6448a850b10e22d246ee8595067e05243c588630dd2270402681bf0ade25fc2d78de706aa2c3a09dc5e717b903ee01c87970bce20b205fca51007220fc555405b8072292c35c879706ae294404985e7149e16843cd88d3107e18941d2839b0222153c2a5891f17ee07b41cc88ed00b626ac2e089931232142c05f858f0112218c3c9804d0ade1c54107826f04bd03e601c8a4f0f36152c54840d790f2292a05cc5e70b2a216419f40b7997e293428386668137142c0be824a811f38245ee80f711a635dc6e487d318be2b6c3c581d880e70e7c0da403994a200e44898a1b038226d4348800900e60a3c047891b1232245448b850b04ee2c9452580ed0f4208742a586ad17fa241c4d1804d00da1fbc3b2825f0b36204431488cd0c9e06e43e8896904e61d343a887690dce18e2047c9b514961abc4c1407394a200e4489867100cd01b61f983ef07d619244ad892707322e82035c691136a286c46287eb0fe1019e4818a1b122224e42b386310ffa24a44ab404f8bca023a01ec53706da063a01cc039018a292a01cc0b9149607041478a51128e01ac70484ed09e60c4c5268d77009e093c65f8ce917be11dc2e786af10f239640b58bf51bba019c7368469099e051401e83ab178e0efc4198b1701f202dc3208c65126e026c6c5867b17ca035c0368af115c6014401c8a6b00e60b440c880fb18a61ba43e98c610f1627040df897f1bce2b6c6e4834505c21562033ca4b0d5e26d42ac80670bc217942858a0a80cf29440e0813b128e01ac0278a4d0666124c033813f08b1019e528894700d604ec24981c1149621e41478871009e293412786411b1612242ba88850e32019a09dca4b136a06ac2f085e50a16282a05bca4d074604ec0f281d480cf35dc6748bdf08ee24dc33d8af114d60c4c5f286db18ca05c40b58bf5149621e472c86af0b9e02e43d081c11c120e8c4748555120e20442d780b705a2019a0d5ca510382292c35789b5051e2f7449281ab0a8905c652589b502e217842f2850b141505c652888d317b905ae5288a4b02d62464097416b936a282a097c8ef124e221c49040b9922a292c4da8a0a816f37246ee8b4b02f21ba456d8171008a379c18a89c112e6072a035ca4d009e29444a380b703de13940b381c102d60f24097806a816f29345288947009e07040f780b7017204bc4cf813e83d31bcc4e081e883df292c48a89b51415005655b801504bd07ae469808f123e094a0f4ca85031f061c0cb84b306a5053e736818f08aa2bd207dc14f02c61f4c194832d03d22962027ca4b018a07ac525887914a239642e78bdf075a31dc67481ef17ea07c448c8917164a37747048bdd11a63724632804f043a03ea0f8ca4b0d5e26d44c1404f862635dc5ef84770cf62bc46c58a6b17ca1eac5a581790dd232fc52685c718a61f4c56d80451bce27040df897f009e2b0c2c341ef9496294447785db03de24644438b9083df292c35789b5130507ae52586af136a24544c141dd936a240c55641b398c205e40b886e91b921bcc2dc81b283b327046f3839f039725fc0dac1b51cb206fa0e4c5db16fd071e4e081be8383294452788d30382246448b8b2517b9070652589b5141505f658983ab0ffa286c4da83891102255c148841107c905860e08a4e8187293c41f811111a61e842d087130a9e05840be85810cae030c02d88ed118d070610c83e90b05030e2a7816102fa030a0dfc36d1562061c0df835282b30c540ac41bf8966065c0d184551cda1f220dec56f159e0be2071c0e30f05066647785db0bf624fa0b8cc6115b605c4022819883770a5408d41b794961f6c33a825e82e337740b841998dd227040cc41b596121bdc0c383530966147c0cb41b38f16061c4e081b306a5066654285370332065c62541b3950a05660cb84b2821f13dc087415382a6056446841af9d1e1ac20d1ce8f03d50686747858a83333a3426041979d1a07aa0c9ce631ce9063e73086a0830f3a5429c41859d2a1a920bccb5d0dc905c636f86e482df1364372416396ba)))) (q (q (ReplayFast.packedGroup 6 0x1de0038a4b136a2454505883c80c3292c00389b5122a1abc4cc898e807f26641d58009133a114c0568a4f007e0a3c52a8c8110e2103429883d500ee0d6c030836b0f62260201fca4f051e0e141d5800908a626c46408a7d10e2296c2058a4100ee12441ad8a93030201841b5803f03a6092452640bd814a0a141e040b5928e294204dc15d11a61462035c609090d00de05282850c29001e00380370be629440cc85f117b900de05a803710f2292a01bca4b016a001c111806b0136309436189b5070a294c3308037051e294c33084590ab221f201bc03708a6261a05ac09b184a01ac5298661136a001c36180710a5a292c3ca86770b9a0aec1c2828f088e21d444283a3133a307c176409b800e1f1c526407d94a6198429684f708ce005c5114071808e1b4a035c007149e29b45278aaa80130e3422884ed0481001e04d800710f2292a003c09b136a02d45288a4b070a001c47780091416245c48c85ed01aa25845204009813602d41c28a5114960a3c357876300ce001c4778008806f2214616899e801326d4357828f141623542ac8917123221842f680d512c23162003ca5300d613b4279809b016a0e141478071000e29345288a4b0d5e1d8c0338ce918ee319415585cf180e1ad44178af117ca35dc3d583131cb238245fa8c2504a2198403e8ddd15be2b4c05e80ad070a0a3c357876300ce002446a855904660f94438888510c208e412a826d006d02f66c587d3036639b41d5844f0ab101ae0038a4d0a11019e2ac8c8080131d8c357828f179623542ac808b08b22212003c00701362944489867100cd001e5258071000e0024528402f933a261a004c6af0f8a26d43488a1b083610540618bd50fda1cb44908bd10ed1001e5258a5300e2026c05a81111b922fd4528806b1b1633a463b8bb901e6173c06b8c6516a2050c57882db10be02f473683ab0d5e02b414785bb070a001c52c8acd197a08ec095807b184a14cc00e8559089d001e5298071013602d40888dc917ea29440358d8b19d231dc5dc80f30b9e035c6328b5102862bc416d885f017a39b41d58691136a0c4c6ee86af00120a3c7048c5f005e13cc27680c5163635dc4c989b113361f4c0038adb02c100be52983ab015a109436c802f14e2096c12c824d07fe0fbc20181cd102a29f4180839513a902f635789b50d2202f46748c771772173c06b8c6516a2050c57883131bba00241478e59070a38240628b1b0ab224946bb89931336320409a8a6b16922d2c43d878b0dd2270454286f7030e0d4c25981970ae61e842b8406b94a602d4528811300d60874285406b93760a3c1c4806a8223026c5258a51136a044205aca4b14a2293c0af89fb0d5e266405a415f9496293c528839b02fa01c40af8ce917ea01f20acc3d502b105f66ee8a4f14a2057c6e3809b00e239646748a5f1b160c4c1cd85b91c122fd42b08bb901ae2f9441786db15e221ec62f86e90f1627040df897f1bce2b6c3e987631aed05866f3897f1bce39640b7897d0dd2071a03eccbf149a01f4628415f82be292a086ce0918e22cec08640ed820203b20afca510136293c4da811082b303b412a4111883612f44698b2517b9043e6f38dc7149e38240b7897d0dd2270402d8a8512fe1bdc6f98df512e6061c458815906a5043637481e88137294c27b809b07860f1421d852e81db00cc1888b3c813703b452984f7013503b652580ed149a20f205aca4f107e02d2076ca4f0222294403880090d5e20fc52984f714361a444da80bd015a109412d8bd3100a0be43848a2f0b5a1c544728a350fb61dac24a88a6811f2d4404740b994a613dc11d80b91035030e35789b5037902fe5a38b50817b1ecc25b40b996da08aa04dca4502ea05cc511407d977231dc5258c650b9e2d44566404f967611ec4be400b94a200e44da800b1436251c3e384f7009e074452587a10cee15c405c80bd1502111c1d88131154629f40ba8c23079226f4397852500ba0fbc00a404f94a2251c0058913149e20fc525807d0836013c04d40bd949607440c840b994a2251c01c87c709ee04340c9885d057606a40988aa3051e2a0c0ba8331077e26f414c8aa88017294401c8a4d128e13dc005819315020ec40d48131017229340c98a51128e00e41d8844714fa2a040998131035213dc08c8a4b0cee07443d0846d0ae226d448a80bd0126179c2ea817d02ea22ac00a40bd807213dc5288119149a292c3d08251021e08bc00a80bb02f902e62648a23066205d45a9400b94a2293c41f8aab02be00e4528894709ee2934527883f031e030c4698a4b097639b46ee8bdf18ee03b430d800b075a31942e385cf18ce0e2c0e887a1017a39641d884470626382412885b90b42371c6748c530dae21ec37480bf01761f541178437035202e40b040bf9bba044470488d314a216e42d080b70eba189c47588ed1aee19446c580be8327292c0e881919332240c4da898e817f316c37987d30f162b6c05f415f949a063c1288a51149e20fc46985a1007227ac30b8a8b02be292c06183e903d602ec05c418f94a20e6c527417d80720aec133859b07461882016cbaf105209e4016417187922dc205fcde7138225fc05f40b994961abc01c82bb136a2944135856f009a1f2c46383990171030e52586af0f4229444f08993018505ae499892b0bf9056e418822a829f) (q (ReplayFast.packedGroup 6 0xf20afc47f14a5057600a8a2282b7270c5294159802a2afa0abc7f514a5055600a8bcc827b005455e412f8b92294a08bc60b14a5039600a8a9881c7005451140e19216294a06cc015139d03560f98a5281a3111452940c5802a214a061c49b14a5030600a8646817b247452940bb8e82294a05ac74314a5029e00a8400814b0054239408795b6020e0418a50810b090c04e8c78810737742dc8ad48103025c5af4063812e2ed201fc07b0476025c0568bb4802b005401d803e80bb03fc0808ba680ab08ec0af8b15012d00fe48a822680771abc525401f984e2d9c1d180330e4e0e04004823b134206b40ed81e10182275422e808100c1005600a84f70762305a00dc1b506c10056528803f000202b401f800100aa00541d8815f088e13dc525823b0342006c52689430076044400f8691136a1114384871701da017452681650d220444002828b03120f944e6841f12a5017612a826700c62b5a01dc03f00aa000400a8a4b04760ec400d8a4d022213dc223815f0076273405689430342007c15d8c1d0d2226d456b870904ce1c5c0ac403b807e0004056803f0002292c27b86af003629344a184a9003f015427b803f000208ec115817302ea005400f803a80ab006c52689c3149500fe52581568077293c1e4807b012e0e141af80a70c66036429940378096022404283a30e9e021a016c2850b21006e528801b149e289c01f84f7141e292c016800101aa234c0df890513ce00dc00d8a4f005a000451381bf11a6035412884f7149602ec3ea8bb704f21f6c4148603033100de1d889b50d5e1f6c3b688bb0a9e05fc5d7815d02d611e40b9889315060bc401b402d805600ec27b82bb13e608ec5258b6700aa0e646108a0d0fea00b202ac83d0bce006c5278a27117900b62158c1c8037294401d80f5005613dc00d8399005a08ec5ca8c2117920f0c05282c301062832016c0011496055a00dc85700ba26d427b8857007e283c15d80550bba02241288a4b01ea241451d8963095e1a4c0e7800303ae146c24780831062266400d802c80bb13dc07a800101560ec405e8b94805b153c016862b074d015627b80f500aa1f5442b88bc80ab05d40b988310a5a05c201dc03f00aa00044828a5111de283c42b84f700ba03d452582bb018600ec05a803f00aa13dc061800100ba0aec525825114a2215c4828a0f14f223bc2ed815502a213845d6818d0b56191417887fd0bd6069c45781c90e32235c062817502e60f2443740c58f06038c118801b01ca038411e823716ae18a423e8c3f05d2152c1888a0302d102d605a827902da05d40b9883107920a0c14c85dd112618d409740b58002292c528801b136a26643b680b50d5e2782061ca4b0002241452888ef141e215c2ed87bf175e09943a589c90e8e030c0c680c50ffa157c256405d949e294447785db016d01561d8823b09ee02b43a48055149e03445288a0f144e13843618a4b00ba26d40de40d1944e13dc0c7823b0456292c13c8bd503a626d40de405594a2215c4778055002202f202ac4f7047600ac5a280ad01a213dc009817300a90346068800d02ea0152068c24307921a340e184a680ab01540ad40bd94a20e1403d8017014a070415f872105060bc41b388a107a5015627b809303a21bb201fc01f149e305419980a5007d00ae003800a803f294452f801f03b208ec00384f70afe0aec05e8831166e04d4528845f088e003c1de840f015a292c0d08071144e166447c86090c0e1834493851500aa18e42ae8a3518860f2408b401f94a207640ea80ad0576117c00f80d111f1007e526813d003e072c18c820300550346525866d09ee26640ec823b015a06844698b250c12181c306892f16f603420ecc0011206292c4cc89e8805700ac40741d5874229420e9ca5111de1f3452841d184a229344e18a4a82b708ec0ad41cb8bce20f2047c08f0bce33a2047ca4b18ca023c2ed8bf48303240c0c041c784760f641428b370485070652783c90c8506fe52789e70e3506e62e78a4a836f245452941b581b21af20d7c039133a2c6c0d741b388a629820d7c6b904f206a20d5c85714a506a611d8474834309e4355822a833302cc5278a4b0a56226c4cc81b683270e8c413419186262b6a0c7c25b0f7e1092020c1e3008229320c0c6ab13322efa0becb3508cd05864a1877c82bf026409983de827b2934267813c82bb292c00d882881ab054406a4157920a26d455d400f82e6003c00984f716e504ae003800a8223284c52840f39aee0c4c03286da81b72224121408f81ba31dc2e7808e81af02b4362409f84b61ee454d40998132027a000c00b0001030e528800b00021c8c44987fd0d82292c3cc80c281ab293c528883f11a6002c00080b382aa055c06d400b816600e4014800a807713dc01d40c582ae0554528853f169d030e5258a51016a224c38787fd105502d65de8a508167251c528408b866a022c1e440ab82ea1aa203bc831148d0186226830e80bb1aac3df8504800f00543e38007002a0174527886d14a1017600a8007122a1edc5258a4d000e1fd41c2828f002a1cac61286c30e6a111c09282e314a228944208870807f13dc055401594a2001c525891500ee29344d28a4f051e0e14056872f1146283c02e8061136a1abc1f387f5016a1264505803f05760ec405982c1002a2e8c5e983f90791) (ReplayFast.packedGroup 6 0x1ba40118dc702fe0e1414788231bba1e2c4e08a8502d63a0456f83cf185e2e6a011cd8b1aee1f4c70480051cda01ac72c8191021a013c7408e83138225ac20f8a8516b21bdc53f800b1602068c50287c88043098c03580390042129402581a9015a095c0c58167084a116427981210e9e2dac50b402180d60e6c12e804b025600e45b3826300d6008c0ef81c5116e0e6450b802108b20eec09f402180960084036402380720974025812b16ce16cc03588451436098c5c48459004200dc45b8399142e0d445b588a10f4e0e8a010c0390306062c07681a90bf2008a00eca4b0d5e1a444da806b15ca261c48b8a51022613fc50d883f0dd6158c29a88cb0e1a2274537400982de28f46384005875604742078039001204dc090800501fe040402e8aa7020600d2002c06b14a20e6c0108005006600ac01d8039015a0474525823b00d6294441f83ab003a2e4c07680610e2e234c02880b6803b00ac00e8005007600e4056811d149608ec1d5840f00d6294441f8a4d00ae047401c8a4b01da1c5c010803300760eac0358a51107e234c0288bdc80af095413380591302096c50d89b50d222f145e981cd13ee0e644eb40518072182430686070c5e0a443c44021803a00ec01c80ad14962944035889b113e227444c87db004201440358a51005600e400280ad047620fc5c98061124d0146035883f149a286c4da86910e121c1c12d8a6f009a1cdc07e4021873601aa00eca5100d60e6c01583ab023a103c0028a510096007412a803901da065402880ad026e0484004806b107e134427c8395189e029402b87cb0145007601c80ad047601ac41f805911a62cb427c4005803a0084002803580560eac08e840f106a04c401c818d00de116409a803b026e048452880cd019e1c9c236860d01ed00160358a510516103414a82b7114200741d5811d081e008441a813514c2113401c823b149605440028033007602b409b8121001220fc0d2811b11a62cb4154803514a201ac01c823b015a00741d5811d081e008441a88d3107e2cb414a828b026e048408d840d056e22840988033025a02840ed8379130229341bd837d011205ec048808d001a286c52f85eb07322e7c0bb8c33046500d646f8a5d01a60e5460f860d0c32184c3d488c30c2228d43ed823f0ba602242d6893d149900ce015803b007202b41d581370242047452580090476103c528806b00f60e1414783bf02fe03245a281350206041c01a803300620f2404e80b906ce0214229844d0162152400282a90bea02240fc86130ba61f6a081c05d020604141ea844d0376297201ec06b14a216e441f8ddd1c12316c3c589c1007a020c56d87d31166362a09bc4f309960302090c00903ea0624574818c823f096427984cb0559028e23480a3028230d208ec8791495021e6e38086813b0a3c1c2807b10fa0f2404e88610c09045641f8aaa820f01ec1c280d280ff017c01188910732080c4b0806b002e05f2011c02300fd039e0b181790b72318a06fca4d197e1122035c039149e00ac03d806b070a0a3c41080df002e1c7c073823b019201a405c84590325039e01c8169149d037e525895d136a282a06ecca903fa1484547406b8072293c525899d14a203dc035813502fd032611d819880d718340354061873223bc44840478d222b5a011c02301ba2942012c7b90d0a059409d825e8047008c5278025107e2942012c8d3117d008e02f807b070a045401180c90212037c083836706661b0c525811d0576116443c81208047009401183850042047c092805f00460e14012811f05121b0c5258021008e017c15e82b90cc2090c0738a9d130a114c428404785d2219c0188453008e017c1c2807b0512031c1b383c901ce31ca023cad1008e246c2298c72808f0a240158061008d04862ac887c823f2e2c57b4115804a017c1c2807b136a045408480df06ce256c5554115822a256c5554115823e1b0c08a84310866029a08fc9b502ae0a24361815a81cf246c4818184808f01ec1b4836f0682029c0528121023e04da012c38500f6006c4ad8025073222f2012c05f070a01ec144835b018e0424073801b066600944da805f070a01ec144835b018e0424073801b066606cc4da805f0d86045423e84231496011c0c088508367055c361815a804b0c041848025149626d435c85cd02b610a4428418582620f7a0adc98715da2d8c5794157884610d443341158f86261a06ec8eb063223044b08a4f0e3201ec00d407f805608ec5c9405f9496001c0ad8a4d022a257403f89b502ae293c55d82bb000221ac1c2805f0199016e7048a4d0a0e32fc52885b91bba32a415580af0c362bc45358b4b0f16016c0418adb0fa629640f380dd07362fd2058c0b10cc5005e0088017038105a611d80071791002e005816903090216470808480bb01740004151933206ca06dc007038d02e600380da802b005405c413b917204ea059c1510165035e11d80d6815702ac0004147828e00020d6c0151845069e00a86828333001c54a4197802a2af20c7c0071341063600389a08313001c28e4187800e309a0bfc00713f905d60038ca90d0105c6365885e82d71bcc0b48197001705ac1a94007800e002a0b5c6a7002a12ca03fc07f14a504460888a52821b0054086410f802a043a03ec01500f9016e00a805a82d300540c3403d802a))) (q (ReplayFast.packedGroup 6 0x35c06681f50b220a440208881102e00e2008c0110076293400b802700262942008c017149a011c018801080270054009801d0fca00d2027c07100010136000823b02e608aa01dc04f009a005c52680470076004c52887e700a5013e0008007009e013416c82df05920b54527838500f602b411d882100c60004527838510422944006807b00d602b400b823b149a011c15280c702120f9429a8991085e10b4115404f8002293c1c2807b00d602b411d883b01a614cc14482bb0002293c1c2807b00d6111c06582ec809b01340008a4f070a0494035404d8002293c1c2800704760a3c0348820802f005c528404b800213bc120400d801a017a024c00d036d011e00681108083003404d8a52807f003407d403d801a057a01dc00d00f100e60068126806f00345278a51108e0cda01ac00d022d00ce00686d080630034070402f801a0352016c00d01a100ae006853c805300342b5401d801a030a00dc00d0179005e00681aa802b003405d4013801a02d2008c00d0bad000600680011496053a006c00d00520012007c087149d00360068a4b028d0036528800f000a13dc522800d015a1094075839b000a293c00b810a801f024c0078013149e00340028011149e005c03d8015070a001427b823b02d2031400e83c5091a006c042401d800a13dc0628a1d00f6063415d824714a222940d687ad02e60bc4376825901e203bc0fa830680230044526401580e20012009c00f149e0014009800d0be61efc52888ef000a00742da89bf077a292c35584f7014e128c4ad844b05f9004e0088a4c801f00342f98a51107e23bc46988c2801b00340098a4b000a007405680710a5a005400284f700e214b405682bb048e166422f811f01ca003c0198a45084a20c41268094802b00ac00a8bec8057001427b802b006610dc522402b8056001427b8a51023226d40388031003a293c46980b3149602b411d81a1005a0c2c1888b93149a240c04f8046805b001427b802f00e20aec223802d00ed003e0028071015a08ec27b82bb005601ec1c28169168a038c01f853303ee110c0074013800a13dc0098641032d004e056800509ee294400e89bf149a14240e5807e801b01bc0548013001a0014528801d006a0f24330827b02b229340448a1d09ee057409e894312361a4431d894f028a01040c7403594a2293c41f801d11a602cc0548a4b000a00cc41e84f704762934478822b0342027c1268259085600d400284f7005e0aec009800d048e0074072881501b6164201ac903136a286c0234033949e294441f8aaa802303d400840259b160092018c00512b60362017c01d14961abc4cb401188ce004403e40259aee2d3200fcc0301d900765258a51003a009452f8a4e803b00140128a4f14a220fc00f800107620aec01784f700520464357801d005e13dc00084371489007641e80ad149a058454d809f028a013400e8bc5145e0484471402f804a293c5288114804b00141d88001005601ec00f844710ba0e1414783e502620aec10f8025000a02aa012c3c90c0a04240404021873221da00fc23b0001007627881230181002e2238c1c800b2944002806b022900160188ce9000e0074012803902ea186c578801f1b1632a40028a510042037c30e838b10be293472c818716ce0c9400587631495002e6bb800a804301ac5a38bb8803f01ac52f8a50800b00140d78a4a800b04ac0178025006200745268039030e33a44da8d7700760124632801f00de197c4c38453000a371c5b1802500720e14147808b0c0a019c4304005803a2934012803900d629442dc8ddd00ca32a415580af0c362bc43d580051cda2d9c0c3832510f6016c52f8d8a803f01ac01c8a4d14a216e46ee8d7700ca04ac65482ab015e186c57887ab030e2d9c1d18049047600ec0028e6d064a267c09f815508b2008461a845317fe362c535816300b6371c03d83850792181400f8281010100c60ee8a4a805f29440358114804b00ec0974023874607d4543401d803a25744da803b130500764da801d007601ac4c1850b14a220fc40b402188b200b461a400b807202b40028e6d00d629442dc8ddd1c12001c11d8a6b01ce1ba43e98c610f162704542816b0dee3a04741800b0842107c0d183d50f92020c56d8dc700f605fc1c28a95007e041c1e386050062069c24481ac803b29443488a1b003a00145fd892b00762e6200ec06b003a00e40158023004231dc65480f90d02362c4da81b9015a292c01d8c65055602fc6038b290286295c1c5885f005e01ac0158ca918ee06e463282ab180e2ca40a68139029600e4047807319d201fc0a98024805f00bc6bb8a6b1c1201ac01c803b015a001473683131cb216e43e98c6102921ba4019813102fe371c56d8ddd021d00ce6bb806b005600e45b3818707460c4c72c85b3108a286c2dc826308b200cc41383851b8e00f456f831500c230aa019c4591c1200e411d806b005600147368e5900aa090c6ee82850f1616444e08453150a262c0b58e811d06207c1e7841f00062d82011c02118ee01ac00e8039005632a434083131cb216e41318d8b197a129467481b90476292c7048c65055602fc6038b29028601cc2e2817114ae2c7c3b18d770fa631840a486e90046371c03d8a9508b206e40158ca90b8a382401c823b000a39b41898e591b1635dc3e98c610292) (q (ReplayFast.packedGroup 4 0x3452580ad0476293404f8a9b04b2000c27780130012003c12a801f002a1a4400d89b50e121d840168a50802b000415d8011001600ec001800d015a08ec54d825909de004c004800f04aa010c15d8a4d008e005c34884650ff5003e000844705761644148800d015a08ec54d8259049a001c03a81b103fe237c22b899105e2005c5268047009200bc01488170039002600084470576004401d800d015a08ec54d8259000613bc0098591051e371c0058d8b01e60c4c7048007195231dc3408ce9149635dc00b81b9149a011c65e812505ca00644b98825019a2e346328af105560094609800903ce29643e986bf008a27041cf8a511bba003c1cd8bf516a2037458086970d3a00fc0158e5880270004003823b0045000e000800d015a08ec54d82590576111c008800700260e3400a80010022013c006800700260e1411d80ad0456013454d824d0576002c14282cb048601bc0d8800300020e1412c824d0576006462181ff006e237c19d8457033e0a844c8819d08820a72001c2550086009c00082bb0022002c12a80ed0006294401d8017149a011c19d8339033e081c0cd812908ae08144c880210b960bc45d44027806e02c4074843706050056011859080270004008803b001a001c52880ad04762a6c12c82bb088e005c526804b024a) (ReplayFast.packedGroup 2 0x280030002003441e40038002000c003823b0012293c03d80968013000400180ad000e08ec526800d006604cc04c8005001210ac21d83e2801308ac21c83de80070014000800d000605b40d44003800600f4528400380020aec008800b0076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880080004000000800020000000001000200440a0000824100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880080004000000800020000000001000200440a0000824100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880080004000000800020000000001000200440a0000824100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 50, 53, 59, 77, 79, 86, 90, 101, 116, 157, 175, 202, 219, 231, 235, 250] 0x4000880080004000000800020000000001000200440a0000824100080000000 hsat ?_ (by rfl)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j3.mp hpred)
