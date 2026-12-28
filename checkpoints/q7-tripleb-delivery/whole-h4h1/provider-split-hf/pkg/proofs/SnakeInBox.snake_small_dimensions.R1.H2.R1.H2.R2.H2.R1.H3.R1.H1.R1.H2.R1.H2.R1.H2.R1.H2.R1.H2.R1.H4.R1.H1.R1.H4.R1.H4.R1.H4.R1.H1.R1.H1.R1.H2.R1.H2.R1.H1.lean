import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d432855) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1bc33863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x5d03a)) (.fork (leaf 0x1422644b889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1141bf)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19224444809) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822844e899) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0xf617c2d81b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x102a03) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba35469855)) (.fork (leaf 0x1d61ec3686b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d633c668cb)) (.fork (leaf 0xda1a432863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x11318f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1de39c678c7)) (.fork (leaf 0x1622a452889) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b21642b849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43b869) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a433865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c437869) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2681d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca19422825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca12422843) (leaf 0x110a1f)) (.fork (leaf 0x16a2744a893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf21d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722d4598a5)) (.fork (leaf 0xb215c2a849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3a473867)) (.fork (leaf 0xee1cc33857) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4e89b) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842f851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x19626c45883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf61cc35863)) (.fork (leaf 0x14e29451883) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021f43a86d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2844f81f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3346588d)) (.fork (leaf 0xca18c22825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1d239c728e3)) (.fork (leaf 0x1da2b45288d) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc5a899)) (.fork (leaf 0xf21642a819) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e635469893)) (.fork (leaf 0x1d21e434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce33c63847)) (.fork (leaf 0xe619431823) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc217c2d84f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1b43282d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be33c658c7)) (.fork (leaf 0xde1a433863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c470881)) (.fork (leaf 0x1ae2644b893) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da39462865)) (.fork (leaf 0x1ea1d439835) (leaf 0x139842))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb6565234)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf21dc39837) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x79072)) (.fork (leaf 0x1b22e44c889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x11e23445883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238440861)) (.fork (leaf 0x1c22844e891) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x121812))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021f43d875) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x130830))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c4d897) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1a224447889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1622b45288d) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0xc21642a849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e434859) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a432829) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744a81d) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x10e18d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0xba1542681d) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3946686d)) (.fork (leaf 0x2022043e861) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c69857)) (.fork (leaf 0xe21b43284d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1722d41c835)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be3446784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12a824))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc778bf)) (.fork (leaf 0x1aa2744c895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239462865)) (.fork (leaf 0xea1cc32855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb4561234)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc53897)) (.fork (leaf 0xc21642b849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21a433865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d81b) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842e821) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b23544c859)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x134838))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xba16c2a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021fc3d85f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43582d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3446684d)) (.fork (leaf 0x1ca1a432845) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a626c49883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1722dc4c839)) (.fork (leaf 0xba16c2981b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x102169) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31843) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x10d1a7) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe17c2d857) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f899) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12b826))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x87)) (.fork (leaf 0x16e27c4b893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d432855) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb8569236)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39867) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x6a054)) (.fork (leaf 0x1722844c889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023045f8b1)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12581a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19226444809) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc35867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1422744c821) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x104a07) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61bc35863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba16c0e81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219431845) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14224447889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc29833) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1a233c668cb)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b21e42c857) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43a869) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a433829) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x19222424809)) (.fork (leaf 0x1422744a88d) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xce19431843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c437831) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d81d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2022043f879) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c63857)) (.fork (leaf 0xda1ac2682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1a233c6588f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da3a472865)) (.fork (leaf 0xfa1d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb355f2bc)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xb215c2a819) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee39c53867)) (.fork (leaf 0xee1cc2b837) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c66891)) (.fork (leaf 0x1ce19c23827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842e859) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e634c59873)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x2023c440871)) (.fork (leaf 0x16629c51883) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21742d84d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021fc3d877) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x15a29416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca1b434865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16625449883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d639c71863)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc728e3)) (leaf 0x1da2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe1742d81b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2744a81d) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e27c4780f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61d439853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc217c2b81f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac738cf)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1da1b43284d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f89d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xee1bc34867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x85)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea39462865)) (.fork (leaf 0xf21d432835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11b806)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1dc39857) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d893) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19631c61883)) (.fork (leaf 0x10aa13) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19623445883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844e821) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021f43d85d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba35462855)) (.fork (leaf 0xf61ac3182b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x17e2844f88f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a23346584d)) (.fork (leaf 0x1ca1b432863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16224446889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1da2c45688d) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642a849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e42c839) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a432849) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619431823) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2444788b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfa1742681d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x2022043c871) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee35c69857)) (.fork (leaf 0xe21b42682d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de3446784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ea1d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb5563234)) (leaf 0x3603c0600b115c2a048030))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16e2cc53837)) (.fork (leaf 0x1b21842c857) (leaf 0x11e88c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c32849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d88b) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842c821) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744888d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746a89d)) (.fork (leaf 0x10416f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a81d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x620bc1682b)) (.fork (leaf 0x17e27c4781f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca1b432825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xf617c2d853) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1de3ac6586b)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235469855)) (.fork (leaf 0xf61b435863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbe15c0f817)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10d18f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61dc39863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622a453889) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x114a27)) (.fork (leaf 0x13224444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3582f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844f891) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d42a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb956b236)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762dc598a3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d432835) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c31847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x6704e)) (.fork (leaf 0x1422644a889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe15c2781f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15226444809) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc2782f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844e899) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf616c2981b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x10317b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d61b43582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e3346588b)) (.fork (leaf 0xea1a432863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x115623444))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d22a452889) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2dc53837)) (.fork (leaf 0xf21642b819) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43b839) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x15222414809)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca35462845)) (.fork (leaf 0xe619c32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744680d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c437851) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c658c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f4768bd)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb2d5e2ba)) (leaf 0x1e22c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea2d459835)) (.fork (leaf 0xf21642b855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c53867)) (.fork (leaf 0xee1cc33837) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ce1dc33827) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d81b) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842f821) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235464859)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1d239434865)) (.fork (leaf 0x16629451883) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc21742d855) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec3582b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda19416825)) (.fork (leaf 0x1be2844f81f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca19431845) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1a22c448889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da3ac728e3)) (leaf 0x1da2b45282d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc5a839)) (.fork (leaf 0xf617c2e85b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e635469853)) (.fork (leaf 0x1d21a432849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2f44e895) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac33863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e23c4580f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61d439863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2b84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee35c4b857)) (.fork (leaf 0xda1942682d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f89d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ce1a433863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x5)) (.fork (leaf 0x16e27c4c897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da39452865)) (.fork (leaf 0xf21d432855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb6d66234)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3a473867)) (.fork (leaf 0xf21dc2b837) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ce19c31847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2102202402803004)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19631461883)) (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13623445883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd219c32863)) (.fork (leaf 0x14227448821) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x121892))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021f43d86d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2844f897) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d633c6588b)) (.fork (leaf 0xda19431825) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14224446889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1da2c4568a5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21642a819) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434839) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2844e88d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd619431843) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10f18d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf61dc3a873) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043e841) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21b43282d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3446788f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xea1cc32835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb4d62234)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc21642b819) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee19c2b837) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21a433865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d893) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842c851) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a8cd)) (.fork (leaf 0x10116f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742d855) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3d83f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b435865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xde19c17827)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a23344684d)) (.fork (leaf 0x1ca1d436865) (leaf 0x129822))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1a62cc49883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf61742d81b) (leaf 0x120810))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235469895)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31823) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc31853) (leaf 0x114621440))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1101a7) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x18628c41803) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844f899) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1a433827) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xb8d6a236)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc39857) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee19c31847) (leaf 0x12c828))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x72064)) (.fork (leaf 0x1b22844c889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023045f8a1)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12589a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1922a444809) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1b235c2c857)) (.fork (leaf 0x1822844e891) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10a17b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xd219431825) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16224447889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1d22e454889) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b21642b819) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e43a859) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a432849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2844e895) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xce19431823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c436851) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45a89d)) (.fork (leaf 0xfa1742a84d) (leaf 0x123816))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043e879) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3646b857)) (.fork (leaf 0x1da1b43584d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2744c895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3a472865)) (.fork (leaf 0xfa1d439835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x11a804)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b21642b855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc33837) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d88b) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842e851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x109151) (leaf 0x2023e440879)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742d81d) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xea1941a825)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1a432845) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc54839)) (.fork (leaf 0xf61742d853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239454869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635c69893)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2744681d) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61dc39863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14624c41803) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e821) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1a433827) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea39452865)) (.fork (leaf 0xf21d42a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xb7d68236)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642b855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d88b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842f85d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e638c698b3)) (.fork (leaf 0x19623c45883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x1c22844e821) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021f43d83d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19a32c6284d)) (.fork (leaf 0xea19431845) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a224446889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17a2b45282d) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21642a849) (leaf 0xc658523e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1e23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a432829) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2844e81d) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619431843) (leaf 0x12781e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6789f)) (.fork (leaf 0xf61d439863) (leaf 0x13583a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2d857) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x10e1ed)) (.fork (leaf 0x20220430841) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43284d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba15426845)) (.fork (leaf 0x14227c4e899) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f470881)) (.fork (leaf 0x1aa2744a815) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da394628a5)) (.fork (leaf 0xea1cc2a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb5d64234)) (leaf 0x10e1b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21642b849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x106a0b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c234467891)) (.fork (leaf 0xd219c32829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12222408809)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca354648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744888d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746689d)) (.fork (leaf 0x10a16f) (leaf 0x110619268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742d84d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1021fc3785f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3282d) (leaf 0x131832))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3344684d)) (.fork (leaf 0x1ca1d432845) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2644a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf21d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722d454839)) (.fork (leaf 0xbe16c2981b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d61b435863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e334658c3)) (.fork (leaf 0xe61ac31823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x11018f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e639c728e3)) (.fork (leaf 0xf61cc31853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1d22a453889) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xbe16c2781f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4768e9)) (.fork (leaf 0x15224444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba16c2a853)) (.fork (leaf 0x1c22844f891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ce1a433847) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1942a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xb9d6c236)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d8a1fbcb81088d0fd649a81d683eb07d457f428f9b320a3c6cd43f3873211321d5c3ab16090fc61b48b7706c90fa6109862e87cf1eb458343e595fa217c57e86a114ba1f621f1caff0306162413643d5882a10440ec41ef83de2bfa1e7c9d713b2075a1e1c6130b9d0e9e4bc83a6877f0ee41dd81d4875706ec4ac83a792fa076a1d0c6150b9d0e7e493892b03ad0e5e2e78395876e0ed40ea41bb960a25540dd8958871b0e941d081d486c70eac1d481d486af0dbc1ba81d886ab3f047e842af855e37f21a9c2af1bf50d461578df8869b0abc6fb4341855e37d2117c22f1a250ce61178d10865f08bc687432d845e3432192c22f1a1508de11b8d04864708dc681431d846e340218dc23719fd0c6611b8cfc847308e467343178472339218ac23919c50c4e11c8ce0862308e466f430f8016335a186c24919010c2e1248c7e860b092463e42fd849231ea17ac23518bd08f611e8c4e85e708f4626423f847e3102126c23f187d08c6618824d0462308a177c24d183d0bb657c86ba85d72be435c42e795f21ada172caf50d4d05be579816e85c3228c58342db959a0b664578a1685af2bec05582d58906045a168c459088d0b3e1d881d4859b0c1c1b042cb8efa1dfc58a42bf82362bea15dce0f1c220c22157cdf1000237ca136c1eb15fd09ae57d811700560472134caff00ad092e57e87df173a1f72121cc5718b2024e3778093160908e666d81e919b908de67c8cfb030b061457f423399d22d54675422f9a0e0824684422d8e322c0210dccc7198a2d3464d414f995e0414658400b801633046578cb1042e002c12382491982053c6388c811926002c12482351982053c6618ca71952326c6478c7f04d231ba10bcc851696321a0a7ccb1195e319c59f8c68801709ac0a782491906091c63a824318ca08f462a822d043608bc1198237042e002c7e78fcd17c9002e0058bf2842f085c6004237846e302a119c233183108be1178c288437086c61c422d8472311a0a7c249048e08d411e823f192e32646428c87190231c46398c6718d231846278c41049608c41168c2118463074608814f181d092e6188c2b185a042c125426b8492091c11a8cab195a326c12d8c93190231cc134cc5f18ae2cdc62c425b993632145a38c86849b093460681dd181d09361168c1084971d5457d424998ee07dc63c4247846a090c6314235848e092411a8231045a30cc61a8c2d1842308c60e8c11029a303a124c23f1885091e11e8c508487090c11f82391889090e11e8c52847f30ec0018c3c847b31240f28c4a8473086c11a8c36843708bc10d8c26845f08cc1178c16846708dc1198c08846f08dc11c8fcd1f962f8a11cc00b17e108de10b8bfe846b086c1188c24843708bc10d8c14845f08cc1178c06846708cc11a8fcb1f922f8211ac00b17dd08ce10b8bfc8463086c1168c12843708bc10d8c04845f08bc1188fc91f8e2f7a118c00b17d908be10b8bfa845b086c601822d045e3f147e18bda845f002c5f4422d842e2fda10dc21b045a3f1c7e28bdc845b002c5f5421b97f2085e57b8bf480172bcc5f3400980122e6c005421580122e64005421380122e5c005421180122e54005420f80122e24005400780122db40054005800a2c940034209800a2c8c00341f7800a2c840034003800a2c7c003400180022c7400141e980022c6c00141e580022c6400141dd80022c5c00141db95f22bd458841d995ee2bcc58741d795ea2be458641d595e62bdc58541d395d2002a0e8cae70015070e53f800a837f22ec00341bd916e001a0ddc8b5000d06de4598006836b224400141b3911a000a0ccc88b0005065e443800a832b221400541938f8e001a0c8c7c3000d063e3e08006831b1e4c001418b8e06001a0c4c701000d061e36d800282e71b54001416d8da2001a0b4c6cf000d059e366800682cb1b2c00341618d8e001a0afc6c5000d0576361800682a71a3c00141518d1a000a0a7c68b0005053634480028297001c34380048293001c3428004828f001c3418004828b001c34080048287001c33f8004827b001c33e80048273000c33d8000826f000c33c8000825b000c33b80008257000c33a80008253000c33980008243000c3388000822b196c00441138cae0022084c65100110406316800881f7169c00440f98b46002207bc49d001103d624d800881e7126400440f189260022077c31d0009039618c800481b70c5400240d78626001206ac30f0009031e1868004818b0c2c00240c185b2000205fc2d7000102f616a800081770b4400440b9859e002205bc2cd001102d60ca80048167064400240b183160012057c1890009025e0a98000812b053c000408782920002041c0c1000901ee05f800480f302f400240778176001203ac0b9000901ce05b800480df02d4002406d81660012035c0b1000901a6057800480cf01e4000406580ee0002031c07500010186039800080bf01bc002405d80da001202cc06b000901260348004808b0194002404180c60012016c061000900ae02f8004805301740024027805a0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2a403e44d583ca138a268c17709a9133e5128a2709a2133a2fcc20f131e26ea0f5c71503d5116e0f2845a8beb092443f45f388162cf420241cb8e7e2e943a241c995fa07245a881ca8bdb175c5c285d28237046c08f45eb90962c02061c1f70185001e00388888bd31f8457e43d787ae2c122f1c001112508461088a808bbb27f4583421384262b722e7c0051179085610a86528b8b213458045c190922c022dfc1f70e1516b64ad8b048b53255c58245a7830a2be43db42dd80020b722d2c20f137505560f4815487b30f6458243db87b62c121efc3df1609127e107849e87bb0f7458245a383ca01f22d0c1dd005d066e104819a8b3f08442d441ed83da2bfa0e7c1cf15f916760e48afc80e3000c03841c5838a2bf20e6c1cd15f9166e0f4879685a7001c169459993fe2c1a2c8ca01160d162e3ef8afc8b0f1f6457e458594062c1a2bfc21515c900260048aea8af7213c580457593f22c1a08cc11915f5045e08b8afa8ae71d9c57d457183ca1b722b7c76b15f515ae3b08afa8ad31da457d45678ec62bea2a6c76515f50c564258b00860b211c580423f8012198a10bcb0714ce17c426b40cb862a032c667821b198a331c6688777196232d464f823f190a08b464340cb8a9a0c146588caf042e0c14657854d019608fc6508c8905fa147c12182f3049a14c41778c1b1656307210bcc9b193e085c11f40cb990a032c64344b79d6612dc75a456390922c020e3c1c715f9158606980d103a9157e42e86ed0e81157657f81a702fa09b2232c6a108c9156e57f817703f207d22acc39907aa0f8208ec11d15f5155e1b0836505f201740ec4553948e2f1c51f45318a6230ba182c3051971149e2938f948aa3149c7c9454d860a32ea121c24318b5147e28f8c6a8a9729c4523454981560b0c13945459ede29dc7b845199cc20ddc73143a583ca0e9428c45439b3220cc6cd45419d6625fc75a40d78686035c1a2453d800a076229ccdd70492375229bcda71b5236646cd8d8d16d6361229ac991162914ce2228b45089d114e1a58b29068d10be30d80a304e50f9e52b851283e707cc57f430f92f625dc58a430b850209ea17ac45308e2113a164c58f0342155212dcadf0d510926580824905922bfa124c87d15f5091e37f8760847305ac2634237885e25fc582423583ba1a4a0b5c16b07ce2bf2119c413081e2c4a117ce610706398a005c2330a6608bc11b823d19ee08e418582f5001608d4123824919ae331466c8c8504b60c3c6438cc70e3e3162187cc5f18e60c3c6438c85198e33146338c6901fe1d2457d430f990231bc63f8c95194e053c65e42f585ea323c187821b19450c2e187821b0616329c65f800b19b114ce68a8d1e846734cc69885331a4208cc6914533847a33cc1918339062f345468e423d862e14cc1828cbf047a0c2c654453399aa0c1465c8caf1962334c6638b4f19890c1611e8ca51946096c11fc231191508f611882f5192108c618285330a6a08f411f8531046114d61218c5c8a67147c636453195fe30b402d8c2a8a5f378c0038de48a5b38740028e1e8a573bb42428eee8a5314a45838f6514d63d9a294cafd1eca15e47b345279f2217c47c745259f6208547d9430d9f7200247dd430b85ea3254186851f048e31c217ac30b0a4a090c17a45258a3e31ba290caff03fa012c0f742a99b320aa46cd451f98ce02b4634451d998a331c3c5878503b5146e47688e714411466044807c8a2b076c0fb81d88a27291c5e48a408963118c22c84b10e81144652b8a448a1f1184223450d8e1e1a5c349450b94aa2912284cb0713fe2ef4500450792a62c12282c39307120762281c27b04e6028c0ec829105162c4a280c0b109ff028c0ec44fd9d663ad420b899716090b3e1d682ce89f701a4036825289ef100406a840685ab2bec13482d489eb271c4e481d689e71f6c57e44f195f61d940c484ef8ee2076a276c863056a2bf2275cb3904ad13a6141816304b1139e2fb828704a913960c0827289c7087c03e44e19192232c0eb44df897e12f40ea44dd960a25645de895a83132bec3b281890ec1136e1ab834489b3255458244d793f62c1a26ac28304f502c613982790162134e14281d889a31e1c3c48b14899f28ac5138a251452076c3c08783162913367a18a2d1e89132e4c9899903b50866001821901f201c2264ca55118a2902263c253166a095a14ccd990532366a262c78d0f1e2c520f5c6e30e7902be57f848d0b1e10f41b081eb018e02bc0ec44c39f2e18747cc44c190be212225bc98b130a076a0f8cb5903e112d64e989d103ad12c63748b04895f353c6b244ad9b320a246cd44ab8ee61dd423644a997421daa08fc11f15f5129e4ae8b04894b05cc0c681d68947286c5e08a1e8943164c1b3449d8f421e5a24dcf7904223dea20bceb3082e3ad224ccf431e8a28cc51a81da892f0e742e9411b95f62cec08d44959d0a3a6a249cefb041e3bf2244cf9b091112464de8b06891f0ebc222448d8b1e0d9221cc4391f49122621c8fa288fb289c5128b1488db2b2c5628b1488cf17645b285ce88cb217c388873e831f2bf442f8afd0fb6063c3ec445b8e1a1b7222bc7a703b5112e2f784438442175221fc5ef0ba910f657f858f03dd10e67cf82131f4110de5c2844c8807100c57d442b901e20340eb43f5926e0fd2201c7611756) (ReplayFast.packedGroup 6 0x100a03fc09d00fd06de0db8a168ef31dec3bc8b148eff11dc29947139d323aac389437d86fa0762042c5f100fa021412e82548efb35241068d4a8ed734dc301424d9d2608c67538ebc843708c410d824c8ed3023434247679cd61d9671f8e548ec735243f28d4a8ec33d0c51b8f44840335241008d4a8ebf3acc2138eb48eb72bf43d287e50b151d667918f368eaf2bec3aac0ab022d1d4e18b83388e9f35c46bc44cb9d66132c75a413f827e07623a5ca5d14811d264508a048e27198433f86631daa19941a887128e77166c0eb420b8416167a39bceab1d8101fe03f85a28e5f37fc1788e008e4f0154019471f88ba111a38cc58702ce162a389c6691e2a1c2c793870d9e763d3a11bc23703b11c2e338852b087218d418b848906711c2641881da8e0f35e46c6419189ae06442c247058ade2ea42a646bf960e29544de86be8e072c144508ac309b11c0637d85708de315243778185142d1bbe30d81830a911b863b786e70e811afe58386b70d7d1b263648400896311843b784b08dbf033406781d485e30b841788b048dbb09dc5ac82788db7033406781c68db32bf406b86850b391b5e30a84668dab185422546d3955a17c411085d48da31a6411a46cf89da1712366c28302ee1a9a365c1a303a91b2605680ab0ad513560ad817f02a90ec61d880cd09a91b1e0ad819d02a91b1614286c3814609da360c6e90ede1d0235fcb070b0a164444e86bb8f52076a0dec591037a135a35cc9c11386075a35bca291456076a35ac2490b891aa657e81fd007a0722353c27b168209f20f8caff03e207ba34dca5714951a4e15e82c516251a4617182dc806700cc067819f0b411a3e18182dc8d1b08ac11481d48d170924182468983f207f41ea468782fa05520e3c4bb097207520e2c1c516ba071a342c1f903fa076226ac0a9010a1352341c71b0ae11a064e589cd03ad06d645485e2836706cc0da8a168cff3b0476184171d4e3a24749467d9e3e3ce21a6cf0f1dc60d3233dceb91d9919e61a08ea88cef3a3c75446759d1e3a8a339ce671cf9190615d8e508c5b38ec728452f9c76395a296c52f0a5918ae6cf8db48c53367c6dd462787263622312cd751b11188e6ba8d8e864b0c946b2405380a63502310cd271a81185e0298d3a8c07349c69d46018a7218b475d4539868218ac7524341868218a474843418636189c73f431b85e6189473442f3857614e472942bb85760bcc18d83411c0d0aee15d8e3c85e717fc17986231b9917fe2fd86211b6d17ee28a86171b4114561c986031b150e4e1c986011aed0e4e19285ff1acd0c9618885fb1aa10c4602983251a79014e18c83111a5100be0ee8053005d0e261c9891d124a0e2428a461f94fa1b02294cae10f75149e57086be8a4b2b7c3f741718c3e05c2118c2310c8109361188cb5049a14a4666431984620c642928cb68937126c293462f8c5e149a31dc49b0c7519c6317863a8cdf3d047aa466d9e7e3d52335cf411ea519a679f8f528ccf3c5c79646659e2e3caa331ced906a519867588ec68cbf3abc763465d9d623b1232dceaf1d8919667428e9c8caf397473946559cbe39ca329ce5f1ce919461978e46855f3704157464f9b860aba326cd971b55192e6ca8daa8c93365c6d646479ada3602322cd6f1b05002e0058d5c8c87002c6ad4641996a0c62118c64104623232320cc8919410c367d4830c86733e9c18643239f523eb218bcfa71f59032e0658d4485df032c6a1400b8196002c6a3423d85de34aa065c641062e0ce419180cb047a33d2320c2ef1a5d18fe1778d2c861b3eac18644399f3a10e2293cf8d0a4d18ee7c585268aa33e242a846359f0e154224dcf63093518be7b0849a8a633d7c298452b9eba14c228fcf590a3d0d4e775835286a33ba41a844939dce124c2958ef48927124c781462d9d4218ae74686299cf6189e73286259c9e14e615d8e38865f3834197432d9c160cb218ece09063914b6702831a85770d0429c852d1c060aec709452d8a5a388229cce2b1c590abe6e982ae8627374418942fd9b9e0bf2297cdcb05e50d0631183410a5e372429c8dd88a5f14bc6f346239b6618866ce86179b0e180e6b986019ac617fe6a685fb9a720c961888d248633332c12643118a5217ec192831919da332418845fb9a2a345a294ccb30a4b322464e4243983a090a1aacc1b04850c361aa830d0a4a3eda186c30d1f7d0d561aa85290a4a3ed2294c30d1f79126e24d8f770a523db224dc49b1f0114c62988f750a523daa298c49b1efd147e28f8f730a523da228fc49b1ef90d4e1a9852b1df10d4e2498f0686a30d442958ef686a3124c782434d869a14ac779434d89263c02197c32f069a0aec70d434d8a5a38a2197ce2b1c690cb6196832f05763862197c52d1c4d0cb67158e32863b0c7419682bb1c2d0cb62968e24863b38ac718431b86360c7415d8e14863b14b4711431b9c5638ba157c2af063614e46f0431b8a5e37ba189c353062614e46ef43138a5e37b217ec35105fa14e46ee42fd8a5e37aa179c34d05e614e46ed42f38a5e37a2177c2ef065e032c678831c85df345468d424d849a0cb418d831319dd093668a8d1884870bf428f824305e609341778530872f18441cb45359d663ad427e853480fb0794042807c89d70a0c0b184eb09d114360ee850c893b07a424e44e383ca))) (q (ReplayFast.packedGroup 6 0x30a135cafb08f609aa02cc02b00b207b24a2c39908ee247a4a1cd230c422bf46a98d55040234d4301494195aa002249fc8770e2215ca49ecebd1d7e150474f867482c32bf434e816092772bec43a87730add24e6134826c926702441284925913e1c4a0b0c16109e51ace35986b106c1248e22f8b12924313bc2b7491f88b2113a48ec7d10bc51f0e374876f0e851efe5838aad0d6e1f0c42887a70f7d100e57d89b30805246e12b8b3904b1246658283dd16720f7a48bce6b0a31245643b83048c9b2aec10946498c9a19246cc8d9b1b222dac6c2418b8e7e062c39e49138be22ab444547e18022005c16782ff08ee1002364c22d0b81199e583847d162a2aec2ee46658c2a1b221a9c3530ccd0c761a9866485fb0bf418e42ef85de355a065c0cb1ab1199e3f08666865f1f84794432d865a1cbc1978e48921f0cb4722486f865a390a1a8ced706a1165e2cb8afe856b0ad44378afc815f017c05749038286240a482c0151209178e09b85e28f871f0c58348e7826e239a486c477089917a60d385e88dcb1fec372868289ab067426a43a989720ea2310c63f0c41242e16e81d49213137c2e849079daa0d42481c903160d24160e3830092071adc3d485dc92032bf434b871e91e31e8c2cd48ed933a11f2473c12b124e22b42f148e38f720d2a470c99d0b4915fe560857e9127224c58348df8d2a08d208fc47f08a1047657d811d165e047a331c6630cc906b61888325095e080469a405b80b62bfa0b8c171035901a6034806d04a923764de8a750d351f8e75e84938fc63b4424948d9916639aa468c0210032134c04f86dc825f04bc3bb8afa919f01dc0418254919b01cc03c8254917f201440181d6917b25344a784d69177331c662812f0f922bea3e0cb071e323c8c79e866f0ce210e43c984890c6a1f0429548b180e622c245cc87715f522de55f857e89db2c0427688b5862a2ee42e045e389ea22642f148b39cc22dec731467b8cf60d32458c07904a5175e2e88b830bad22a657e81cf165a0732451cb01060a2eb42bd42d994ea0b62449c7ab14ae135a448c0e503b1223e128807504ad22366c68da289a70a0c269488b8c2608842f643a987520b8c180436786ce2dd41b24889868e2dbc1a248878fc23c9a442cb6f07b5220e37481da90ff045c5a181188aeb05ac2ba487d900e2b445514405880e2dd4202486389822c0242ac0570919212e4258b0690a702ac203405f95fe013c2c7836500be10f2428cb07155a26fc42540fb850203ea427c85d0dda1cf2426c7fd15662a8a425c5dd17621612424c807159e2a8a423c9990d6e210e001842103b121060ac8283098d20fe45685e284ef09ec59d82769067056c1588250906320c40ec42b985720942418c38f08d200ec1a240fb81ea03ec589478d960e075c340878c905b26fc5668aa2904b02ac08c480b857e01ac08b4809807e15b41a1480189061ffe055840089df1dbc27747f595f615345d385688fdf094405982548fd70ba41a5479787360c0c34840ef81de076238fcafd0f56295c2c3438d871a1c7a3cac5ef07ad1e0610481da8e272c143c085a8847b0d5469b8aff15fa348c100823d1a7e354a2a2c5450f2a1e5c389470b8a8a1c2a317c5450c5d198e3ca8662869b1e5c3ca834c8a3f151428f44938f2a124a31fc3550c7d14b6397852c85770d5439782430576395a18ec72f063917ee1aa82430bf636ea196c72f06591946397865085df0d5417747e786aa08f2029c24306aa014a065c35501950d06121872f06aa0d0475142f386aa1cbc12182f28c83090c1aa872f0c81189e1aa82430c4d14561aa82430a2914e6121872f06aa14e218dc24306aa1cbc18d8e7c8c2f090c1aa86168bff0d5412185fe8fcb090c1aa85fb1b690c961aa824306490c461aa824306210c661aa82430631086e1aa824304350e4e1aa82430726363a323c00b0c8d191600586448cf30d5439782430cf119c62a286708937151424d463b8a8a18ea298c5450a6114ae2a2852a8ccf1e5c33346658f2e19921a8c79506a10d4e3ca8edb06a51f8e3cb8f128fc31e5c78a47df8e2a1c5c0eb47dd830609ea3edc4ad1b4d1f665268a5316291f5e0ed86b7114a28723e9c7b9093e2c4a3e8c92f1262075a2f4c58902fe09b2279cafd0bd22ec427943899cc20e2473147cd8836108c58947cb86ea00ec1a444438c2a110a3e4ccc70eee3312126cb051d16105c12647c78c36060c13a47c582d61eac12c47c3937e1adc2c847c1899a3d3a3dfc89f03b51ef657e869710d2161a3ddc24306aa34dc19247b986e20dcc58947b786ae0bec1b547af81160a1412c47ad8a3239ba1f9c45d07e51e9628c8e6a8f3f10e431a84890f250fde23083f708911e4652a8a488c87226426b400b86aa190c3cf8d350f321e44005479f85de002a3ccc2011a411e5e78489d51e150d56674816b19d5090e3cb82430d460d523cbcafd06aa010c12147959dbe11ac76e47939f5e0c323c8c23d0195128618384a08f1f2b3c4e78aa28be710442f941b7836e287a3c6c89709ad1e2657e81d70f3e1c623c3c7730eea2c523c1cafb0ede1bcc2b742e1960a0b8437684d88f032e9425346f995f6076c35784f0808f2bec3b786f30ae500c601880470b41116e37c845a8ef722bc511430186020b72235c46b134a2c12201cafb0dfe) (q (ReplayFast.packedGroup 6 0x1e842704243848614e474f85410cf52b6e366850095af00142774ad58d3a1dc40e543a1875e0e82146c28d0db91bf627781ca8d37201437e45d1958e2c521e6c9bd0d350f061e083cd0ba12b4611185c095532ed45544acb9b5e28ba562c37500e12b060b2874083cf079c08b4abd89ee02c23b3ce4d1c6e14643b34abb83d2138438b87df073e06d237ec6fd12952ade19481c894ff1c4453f4ab588d611220dac89903691c0e3768702956325ac13d4aaf80f60762555c75f03b2108675984211d6926d652a88c1149520b6494882c8f4b39347208e550f4900264da8008955305140a484a28df3011c37c427d850209f2421ceb31d6a1d7c42184ca954f050c0a384a2954b228426c46cb960e227c3654aa18b1e2bfa54fc92511052a0e44c84d8923b203440784e1085622ac48e45dd856a217c2ee4a778292051c277856f1742011a51ecd990546366a46fcba90add1ab635688df03ad128e35b8a21094622943d981da82ab056c0aa49f589de1d024afcad905b1206e3d984a28eab11ec3aa48198396010c1538a770e811e4e54181d68da31ac4368473b8cf6090c397c4171d1118d640d8819142d180631a848889870ebc3bf4355856a17021a6c4c30f2506b651e89f50359090e39d89f5147a257c1a6872f04860d543008ecc8f83130c3e047bb947a27d43dd454589861512385c4c30e1519ce39d8672857728f44fa895f057517ee4fa8a3d0bf5196639d8658892b1cec24a405393ea014a1a0c73b13ea28f44af834085e727d451e82f28c8327d451e86408c4f27d451e86268a2b27d451e85148a731cec51e89f512be14e230bc9f50c2d17fe4fa8a3d0bfd1f964fa8a3d0fc90c964fa8a3d0649086e4fa821a895f28f42574393947a27d41c94647947a191a005ca3d001635b46c146798e7628f44fa895f0cf110e626184388913130c2444a9d8e763a0254dca3d1ad52a6651e8d68952f1cec7414a8f92462c4c237844e951b203440784e11495238e35288e306951a964d086a50e791c0e4d0870294f321742af8a7903952a2657d887709de12a62548572950712d43da8a1695032b644de85d9915e28822e8c5d916ce174253fcafb08fe111250ac4471692113a471c46b142920be49188e28e1320bc3844a7d813e046253dc6ed10ba1c4427787450abe29e60218a7788d60d0a537c03701a600ba536c03700a129ae2b0844494d311ec247431b947a1cec4fa82f30ce6293c18d479f898618ec3cf4a63947a27d46b88515095a18a22eecafd02c622a405a82568aeb05ac2ee8bd30ae9298652b8a4094bf15e42ce4a5b955a02445824a598c520bf2240ca55138a2902059c0b30d4d05d6240823e82af05d40ab8154949f22cc7264645947a35ac32245379b2614da153c741173e1d12151c2a70546076251ecd5f044635823edcd851b221f6a51cc03d068927be582844f08c627ba51bc46113f928d601e8375111128ce23d8afa9463221c79d46cb960e28a42c241a5834a1b2a517c62b0a59010e351804315f92856021873c942319d433d440988122d042054a0f87aa0e741f046c38c2a1b0a506c2ff06c1280e6b884ad1af22232500c6b7160d27fe23f80c9089127f623f89fb819211324fcc6150a910c464fa8afb195e1f2418849f789a609f218cc31913eb32141168c86930b35ec6c6898493e721bc72c49f1960a26844f7c6ed0a0d27b646288c703ad27ae30a839d0bde174c5c8844a93d307544f3c0a9080127965838a550b0927763fc87fb03ad0a761ab829d0f71276e31e894486330c6410d87c91961276604980910b51275e50e8bc3143d27360b584d69397069c0d483be932706940d183be808b011402e83468053010401483469247115449147818842264c3c047ff8c361ffa4ddc3070c3620024dccb010ffa158a282ce610a0a398a4d8c2fd1b4636e24d5c0b503b1025604a8272922f0d6c1a343df8a5e245a03bc3d700ee0f7a17ec95f05f914b64af852c8627257c189464f92be193a157c95f055d0bce4af82f28c83257c320431b92be0c6a3c0c78103b10bde17b82dc8b4311a4582447588ea04cc091405181a601442d0476987be0f6c17487689353177c2f2894e934f01940338272934b060c28b499f881601bc20049979cb61eb23c9ce931d5a198433186690ce210e43c984890c6a14ac7a78f3b110e241c760867f132b150474f474f9b4e14dc2a1874e931727241f347e99a921fa46a54985895a368a10ac5e70429218650b8bd1143113e627c8f2e845f3984731822f06f920b6556882c8ae3061405680930ae21a0242bc85710c22c52441c883160925e600281da92ef022c07e488391060eaa492cb0512f224924b5c28705022c4a0bdc28302f609da4b2c59300ae0d823fbc7b50b351e3e3fb878e81c3038406f83488a77165c29d8a468af315e45838a5715f91f0e3e18b9d0d81258e055847b0801226e44d898d0b59257e6e382b51b89032e0658d371a7d1cee73c83b31ced1a06340873a92bb28ac58286b70dd20eaa4adc04302a20d1c2bc85651481256617c840b01ca0da205bc251016e094a4abc71115f5093e04882b104a22d8c1274955938a2c1a4a9cafd10b61c7a38ec71b0e3a075a4a8c05708fe0d824a7c1ff03f62c4a4a6c9c508562a8a4a5c6e30ae125260ec84d3011e251e46688cf00d2) (ReplayFast.packedGroup 6 0x1faa472c8430fc523664838ebd110e124c3e044978bde125a1dbc3b713cd20ae1ca890503a920a67358a9c8ea70b0c16b42cb85961ada2fcc57915c10e161c2896a8adf180c25745598122156223ac225044e0752014c4750051151615e82d2895701b4041840488eb165c576855281eb0ebc3bf402995fa2bb4014803f0b2e291c2bc8ae080ff033403f402980520ebc30a80f513aa273c23340f581ea165c2a9446d814e100222dc8c115d110ce10e82ab82fa15220dbc47b0ac211120d6c807114503d658380f5075e00a457f8b0115fa11dc2c1859506ba2514247844f045a11ac22f8455044218544b589630812100457d80ad0866248c4a7869305560b4c3bb81ad03be1a9c43b856f127d06b601489451d1238dc69187e70196191454d8c9b0632250c54c8d7f0c922bf457f8201075e03d41ae861512c60c442578d7b0a6e193c32888b3095a11dc247822d1602113c2358afb08be165422a8b070442160c4b584090866253c49182ab0d260b4c3bb855f1ae2188c6d18dbf062621bc32a8495195e267c5768ec9035a0ebc1ae861512c62bec23b859710ee28fc47c8544835b36143e4858308aa117c2ca896b095a11ac58384cd1e3238dc57e820119363cbc74f8d231eae248c4a78693035a0aac16984d102d61ddc2af8d371ae2298c2ff82fd0a5a38fc29789971cd62a5c54e8e971d263aac75386610cfe198c4838669110e3cec7a7852b093610e43a984890aa2147c7a58f371e46124c75e8eb51556211c0db8b0a8867178421284dd01261bb410cc25316a209520dbc5790a1106b622a845f15fa248c4a782ab115103d630a83af005211dc227845f091e08b457f8b33163214642ca85831c9a2bf45768e3716023b2469187e701962a6c64d831912862a646bf8f2f1eae2c1c78c84cd04322c2c51e82211b5e06dc6c287db01ea36f4055831315f621bc3e481ac84332bb42cb8579148d06b60d68e591cde2a5a089c4af1af500a62cb80290922154a014ce371b5e348c3f380cb1536326c18c8943153235fc22d87db1b7a0c4c4378d8508ea185411084ad15fa2bb431983af02262bfc1008b011d92165c5238579005228fc46588c9160e133478c87e70196191454d8d7f0c9236bc15786511e5e3d5c05680ab062212bc4c28db905fa38fc4cb8e5b152e194c32c8219123a27747c28d711622189454e862b0a5a14bc46c421995f61c443e48caf147e232c4648b07148e29345298daf1eae228c4a585c110e634dc270885d1ae20aec1798e6d153a2c9c7c28aad129a11b425585f8808b10ec1a140298dba10cc41080f50052011401e82188bf326744d785690d5e23cc47285f90b4a1adc4c68a1d0f62076a219c43308de2bbc07c896a90431b7427b84d281eb1b742038281050e03d44b5481f92462bba22dc4750c2a2bb41d78b010b2e116c51f88c9119622fc4518877104e2bec3c9830912c5116e38a86e3100a116c4a58afb105620a44b18309142d11d657e811315fe08047648c9b0632250c54c8d231eae2ccc2c184750c2a088457683af036d11d669b8b07099a3c643f380cb0c8a2a6c6bf86491b5e0abc71b86511c9a146432b87db1b7a0c4c4378e591cde2a5c32c8d8508ee185411084ad0c660ebc64d83191e5e3a7c30184af130a36e417e8767153a3a645938eab1f0a198433f85c30cc6241c57a8669110e3cec7a7852b093610e4191830d0912154428f8f4b1e6e3c8c249872f0ce618b4296862b16120b0c4fc80ab02fa1b7455e856108ea25aa0dbc47715fe2ccc58c8afd1602165c5838a47147e15e458584d3036e0b0c05587e104fe077c0be817714da158427181d4836f2bec388887711462074410881f036e06cc50f88bf1456054c49040f5924603d45774b2b895e1892594c3d509fd2c9e7978b071e3213345884a778de629da592c51f11ff1544244456f91fe15ba591ce411ca91e064cc8780964302b42b74b1f8c4a28ba58ece551d4e2a967358a9d1d25279612e825f08011e963d28a9c93732ab45524665914227922a2c35d11ee19920d6c5191c9a38dc69187e70196191454d8c9b0632250c54c8d7f0c9236bc15786510cae196474f8afd195e06b44c28db905fa1d9c54e8e990a8a3aac7c286610cfe198c4838669110e3cec7a7852b093610e43a984890aa2147c7a58f371e46124c39786730c5a14b431586251ae221744dc4b1b8aee2c4a58cc2f906de0da258bc16306ad2c4674f8e99160513fe205840705f213fa587cdb905f9020604085a281df102c4cf80ee89c702a427184f701020762586c2ff08012c2e01e8375068d2c2664d8afb195e1f243134b039d56198433f866315f3241c3348af7910e3cec7a7852b0f3d2bd617f82dc8f2326f43c842b38c0e17842ea421585660852579c03d06ea0d22578c76715392bbe1a58b2d06912bb64de8b0695d708844fc470d81a2029c08b470b8cd2221c386870a894f27842534ae9937a29d43c84ae781920fda49ec7ab0b211cbe74a8ea7127a1cbc75e48f18f6a23c2572c0a1023908d638e81d70d6208d209fc9bd15c904ee09d813e8f371e6c3d8859a8a4f149c355478f95661e3a572caad109121fe055887e8df7075c372c6fb0dc9190632085190ce521364e78acd10992b8e3168672912b225441f4ae188c20d0a56fc87f15f51c660b5871895bb)))) (q (q (ReplayFast.packedGroup 6 0xa451f4099875e06da014c029027e2c040b2871509c20f7c57f822d0e22088457d847b01310f7e3da895e83cf0ebc4aa416582ca165c5838afd007e17e204ccafb058602ac0f389f88103034404c808085fb268c45b4297833e06740ea428f8fca14b211ec61504f105965838597147e00a42a08b01027e2bf41ad8aef08b23a2471b8d230fce032c3228a9b047a2a646bf864919360c642b78d7b0a6e193c328851902ca35c43118b2d1b7e0c4c4378655092a2bfc2c185950b2e118c14b828f1b0a189431482fd1c7e265c54b8e970cba154429683df153a3a4c7568ec11d92241c1a98f57119624747c28af68aa336bc3154297915e2b644af8a810d362a9c3da84e1148a239c25387930d5a0e9a0b2c35b15de1164231884f0dda21742af891702ca15e45838ac3153e257414b413f95fa04fc01f8461170513167608ea711b112262308a37069f2e144ff413f8b2e04fc51f42dd9cb239ba0d9c19f14d904fe580813f045a1c4457f8b330ea504fe58384cd1e5e00a42a08e4d0a3238dc69187e70196191454d823d153235fc3248c9b063215bc6bd85370c9e194432b82dd1ae2188c5968dbf062621bc72c8e6f152e196457e8aff0b06165409f828f1b0a189431482fd0ece2a7474c865d15963b04764890706a619a469b820116ea06cc57d87c91d920a3c2668d7119363cbc2a08f57195e131475e8493065e3cec7a7852b093610e45c984890aa2147c7a58f371e463c620d9cb0b166611fc16181b2853f023c06141b384422c645bf413f8b2e00a45808aff1a6e16542c18c9b063215bc16e823d153235ec6b88623165a14647268e371a461f9c0658a9b1afe14dc6df831310de39647378a970c8a192432786510cae196409f8f8515b2133457e82011e5e15047ab8b75042a0a7c1a7859700522c045238a5315b221dc00486ff114620744eb84cf036605440a981cb0eda26b415441b3836622fa1a7ccb1069e275c51087b3114e147428a8a7d1e31131628c8e4d1c6e17fc2968b391d2a36bc33c434f899a3cbc5158a291e32147428a8a7c8553219442c847c853f36646cd82a9053e20ba16ecb0115fe2ccc16e8711045a1d4a16ecb0715fe2be43618afb058611fc6588e4d0a3238dc69187e70196191454d823d153235fc3248c9b063215bc6bd85370c9e194432b8d85130a36fc189886f1cb239bc54b865915fa160c2ca828f099a00a4580884d1f0a21745998d3704023cbc2a085971eae2dd45238ad114f22934529812f10321fec3fc82dd03ae22b41a784cd1e5e28ac5148f190a3a189c53e434f94422b4c56384c5198a189c53e8f1885bb0b0c23f8b3303ba05444278463086e2bbc068834f06ae156c0ce83bf03aa285416e85b709a1206642e85c08d872be458080290dca2bfc57e859716ea291c53c8b0b14f620643ba82091456275c0c287b1042a2dc442e8ad10b06165457e8151109e118c5778357070a1b0a5b8c1d7115a2dc45104af996021fc442e85c094fb3b2431482fd0ece2a7474c865d1596198c7608af88aff268c2bf412f95f604bc53e4a7b94f61dc43b78b8716da11641bb8aee95973ab474a8acb1671247648e882c97273ebc1864ab784e601b413d4ab5864e2ada21bc463086e2ad2471c8e3068d245e1ad88e3122d2e3e6d18a58971b0e8c5a64b5396a626121c2c38509a52db61d386b716da076a5c5c42b10592e260b5825085a30e8c1684b87958624922fdc5fb05f922065838a551142135a30fc61f11012e0e5ba8342970313ac2f7894896ff185456d4b7d8dea16fa46fc24909e32bec27788df09e11c2e4838f2f160e3c64266870a96f727b444a81d696f312bc3114b778c4e12b43154af79e5e13343348f1915ed247e1d1891e9693221c7918f3b1e6e3d3c7a5852b1691129e4ef84a696eb15e429d8b73937a2c1a5b8cad3158e1f625b7c4cd069925c64b8896f10c12db645385cf913e173a118c23106a12dae11e8a9896d315ec5d785c096cf14bc4144b659cda2a725afc71110ee1e025adc2490af52d5e46588c913b92d5671f8b3096a72d046d14b5195fe34dc100831a969f0e645a6c45908992d2e1ab8aee826b331c09a8cc49693126c28f84390aa20c8c244830c968f21743ef85c08e3b1c7448a4b4583fa01c25a1c4b50aa51d4e3a98afa9683150c6c248f191e214b24fdc1cf02d6135a43fc87f15f5207e1a78aee8bf326f42fc46bb8d76142214cc47b13f50a4e1618116851f0a3c14c8293103d2cfe01b83468faf052c0a281490fad0a5e3d48508852736646cd829705260d5a2fcc5f9148d2cf61978f3a85db016c1764b3b89c2250a478cb2b0c551fce3f988f0967338dc726851915c50f7e71b83de966f1abc3fa4ac195821cf259ac6070ba5219e57f8d370402145240cc6ed0ee6219c40c456f9a462bf457f8d37040215ba598ce5510512cbe59780c911712cbe1168304965b12b46d14b278b9216c4128446d845a0c12212c47b08d910767598eb5083a10945894b1184120762584c039039d2ba615e830a94d315845344ae19b7a0c4a531c477091d28f67a18a2d1e891e063f8885d0b89109e2138780805300a457f8592842b18cc22f821493d322fc43b88a293cf071c445498d807e2b824aac47b0899252e6a98a989287290c5e98a3e924715e44aa8a4692430b3c4f4490586de) (q (ReplayFast.packedGroup 6 0x1e9c3df84570be2175430e851a90332e1c23b83af0962217c3888ad5160e295c3df86d689631c4442f84b1089d1a8e53282fc867705f42b0402f90be163c11687110e2a2bec3b3847f13960eec1dc844914ae0cec25f84df103200bc35188dd15ba161a19dc71115f61c5c38a855509ea0cec0288abb03a90ca611185c0864f163c116871115f6015c23f8767091a11244e583bb064e0ca45b88554972b134c13f4b9389be1b5a5c3c63d01e9114623b83af08a12e0e1108609050e09e214dc36f06ea0a6a17dc2fb06de0db25bdc94f03e50dfe269837f12d51fa636f84468ec71d8c3f481da8b17216c3d5858a8f4f2c1c3d38a2b0a112dde1628af685370a8414d4b7385f20daa5b8c02f09bd2d7e439830e96b70c24457895096ab0ddc1b24a8d896212142274457960e1adc2c886cb08ad1ef63de81d684eb05dc14182748c3311dc02b80ab0586158409143cd89c20f320bac61902e9251e269894703b1269630d89a48ad329d454645678ad22ebc2b349a5860e26925a1c85f16852d26269814112d52d0e3ef85c09683081c0ec4b2d84922cb259ac04f06c90af65838a57138a135a13ec2bd04f908162b0844c840708141018b1296631b7c22642ad962625ac1568254822f2d6c08b4b2d90be1c442f5428b85161ee247ec1d906ae013c1b644518dbe118422846fb873e1bea0d3c1a9034d0ae60c2826c854b216c15c42a1854a0a840ec40bd875e02f213fc17704fd21fe1618aca89ab089426a40bd8c7a02f23b5c76b0da71e644a544f395f6015c161887e817b02f425f80bf0da629ac57d431f91fa23ec473416d8d3a072c0b684f2817b1b4c57d80570b1e285423f8331063e11141b6855501a6034405e81a680fb089c03e46d3875e1b4a428cb070f4e28ac2cc46d3960e2cb4388885f15aa0bc431e885113aa11dc30a844f0da611ac42586c10d6d146e35b83fb16da146c1bb836a90a318f4428861508cd2cb631e80f4963b22fc38e49478116251a252c4d7094a1362585c0db09a52c0e3068b128ab70504038431d9d2a3c642db8ea709263b0c483831d0ab52be611086150ba50b2e5128a2705952bde30681748ad7016c02b856a95db185436943f987f60fe41b64acb8c26060c13947dd8c261f72446cd79111a2c3a164c56505911dae310876b0f25091e43b824690ff2bec241887e86a33a7c2db867f09260d445a44aa98a022a9e027837506cd2a7e57d80570c2a1d4c05587e10ac1214654f885f0c7a0bc455380bf0b9612fc583876710a229ac57d8ad50d6e1f0c2358477089d29ae23f8a6a954f0ebc31e8aa70b1e11fc50a8057088a034c068831f06da0cc405e81a70aa92a9e57d8a9f0c7a1d9c42f8ad5160e295c55341a7834e0752553c4770f7e113c23587c2953f18f407a4a9d938a21f2525c8c114aa26f4525457b8b822ebc2bd49799b460c4a41bc8c716850a8e41b897905452a6e3da87f713c6288a54ccb071e3213344174a978af22dcc5244a818d1e075253fc5e11669239e5108bb514391f5e43788e685db149c176479d82861ea43ce473f937a1f5a34fc69f0ee21cfa34cc7170d3129f638886c28df32bec43b86f894f7233c0ec4a79952228fa53bca910aa527c65e589f08e7739bc32c4543945e150c1c5434186821cea536c1f9115128de230890c898b3c643f28eab0cbe198c26249ff8e0607524e9ce4d0a322cc2285c9ed0a150c8e71f8b1c861b0c8c1864985875e26122fdca59168217ea014caa1005126e618488af12c5261623d885292bf21643a0495d958e19324aac90f1cb124fe1aa82508e17198c38548538c2a214a3d1c1d70d721e8c26b491d8be22ab42eb42ab8c2a08a4155479d8fe21c2440a45d98f3a166a19ccacd0bb10c5e18b83389033158453788188faf2aa43eb4917858602ac23d8abc921700dc26f43b78c2a0eda21fc39d087d1a664d08699109d1bde37586f70b7d06d64e381b49207086c30148e79cb2236673787e491870efc48548b9874622de22c8a14914f0efc1e1489b874610fa445cb551d25220e2f7809104a900a6014859315fd08ce1ce8233080d21ae56c88af10c120be3f98b02903b35c46bc8623165918167568ec0871735c428a84ad145d0e162f7888a853b18142f085ec84ef25ac1c58384830315840c0827685370a7414d87b8827b051c09e88828d371c5434d44c59d261312247c477091d206623f83bf08890c061dc83008d5b1c5c09086ac8ed32c1423487688f3729dc57d470f93a61fe43cd46d191861c3c368464f960a266c44d432d8c9e0cb2157c2af06591946327865088730abc328432388720c8a18bc439062d196654b86588fe72a5c74c47e5952e3a5a177c2ef1535032e0658a9a862736fc18947939aaa2a622acc45d0ab11c7638e8b008f0327a45804767845a29fa397c2230b811c364dc8b048e071c3457d46c38f022c020dac9270369191649f8afa8c57051c48145e38256178a2bfc86b0afd18a65af8b008c4f270c3f942158aee08522ffc703160915d62ba8b068a7715e429d45e98bd22bfa2fcc80313861ed424e416f82d605ba175c05b05d50b9e02d82e68b6f1cbc126455b910e1f02296cb770a59154625a8b7a805300a44de8b06849f17bc12740298b2e154c01443df82d622020b2c0c91172171209fc4cf0b4a11f2014caed0b2e) (ReplayFast.packedGroup 6 0x12ba5f2c4e116052d9e072861e926f0e245b34701926e1c02059c17701652ec657f81fd1761161e350858696fb1dbc4be8b7c97c711dc2274be185e216125efc59714ea0d9a260c4c116012e66582808d17312c7e58f859c97bb0bc419d4bdb82fa27e25eccafd0aca07e40e44bd585d20d225e9c56f0f7d2f4657d89b3048d2e6e1ce83d508192dfe580885d13ba1702449cb07137a224a37bc709074e1bdc0ed489593a22252599caff03e62ccc0fa4b618442131a522ca7509c229124d5c47b169d05e64d5817903b115f62be858d16252d0e5058f2e837b2c1c3d58a5703791ede3db81d8867329d419c48e3805e0b2457e470b9e323ab433088e30e1501ae03586dc9607273c53a8a3e934b2c141cc89a495d7273c53a8a3e95373a4c4c0483f8926105c75e429f81460a7a0dac8c903690f66187883f07b103ae0758c9a952f06143da8aeb15fd2a061108b7e94cb1ff442e86b494b3186c4904a33856a17aa340c139025a05ac3408b06927f010c3a247a38e2228cc5ce4025839200940f846078c0e2c0a3cec61509fd1776350885f0e8d0bbe1778d4901961f9c6918d2116c2352a172c04305c90f1e42e85dc85ef0f1c17b44e393862a6a10fc21f09c5168e43b85a28bf717ec257418d831a24fa0b6c16d15f90b3e1678a8087271e8c5834325864a0e4a1e7c129079d15a64e785688d5b2d0c580414b82961e720b2c22d02c904ae09586ac934b2e6c582481d959a2072037c02100dd206640c8afe8113089c04444539382114a495ca7514c9248e2c989a4848f091c57d41498aca2a5a09ec149027922d62b28922912b249c44a484d92522132436ca591601159e2b38afa907322d458046a390da1a8a151c839054515ee2bd8b00860312e4180469b92561a6a372c92b0dc908de11b8eb2979f023c1ec4bc9803a00643be4bc58046007c3be4bc396021ff442e857a92332c1417484111231257e2408b06824f1dcc4af41238096049c091426b95f60b0c13549b594ea26d2525ca7514952f061ea8408976b0dac020836084d72bec055826a80cf018c0338218903f0b8c40f8690838b071457e4097976a2c1204ac097012912de10484b6977f2ae455f8b14977b165c52345f58bea2c125c4c0c10c3d29761ab861e935707cc01689aa8c3f0da4599836a878b295c22b42f785e20f145c484d685bf0b7c17b45f58bde0884582809107ae0f6c3f780db128d063e57e8a5d0d42063a173c5f50c3e0b9a0cdc28303f2066a5ddc2f1139908de75a875f046d2ee64a781ee96a7068457e45dd90be17745a94bb785c615825dac2e307ad24565808807045a24525d8c04f03dd2ebe57e88690e3d06b60d68b00975b163c4a8424b95f611fc02b880a841b0764342820d04952eae58285ef07460f5a53eca7d16012ea6110896b04ad2e9e580885d13ba15ea102c47f04092e961b78348805b07cc016826c94b30c545db8304948729645214ba385722e7e5ae81ec973b08b42264b9b811e2e6620a83da972f11744fe4b8794ae00fc57e4b7395f6120c08c4b7186ae0a6c4c4c08f0431260675686610cc619a4338830d0c0214ac7a78f3b110e241c471c4171d81225e00b8011072a1854200483f9302262458a4453912e20fa1c7c66906a109fe75f849281630a0c13f406f803201bc058438788a6238a13bc283050a09dc1c3838f03b1267e047899f04310de61bc896a927f05ac49f4933856224ca5a9c6a903b12d0603a899e963f1a243b44aed82ee140a572caff0342163c40c4add8562134c4a38163098d2aee1748a0e955318544004a658b2e09a41b04a5997ae2902442c07b00d6101a1eccb05110a0f624cfcb05010622144cf476b8c7e2bfc69b8d3f0ed51d3e6bc87db1b261d3a4e5c01f003202841ea8406933f020c03a83d8846b138411a497588ee1ffe183899e8ccb1994583409d813a07521c9c3190c7e34fc4a58d7b07262d4c257430386061ffa3cfc52b0f3d247652b8a4091bb2bf40fe803913f50b2e57d86b705961abc2a64425861210922fdc5150bf51bd657d812515c90a3e6c2828e852726cc37a8974814b2bec052829283d726840f5459f8702167a2d1c7f10609022600683630112168a3becd491a962bfc3be8b408a9305dc2a4481d8c3a02ac27b481983fa013c0f847bf9ae236142568b1e895f0c6431f8d3f1296180c257881d1ae214542568a58834b06942b285548e07184c2e945d78d9a069c554455183c20d921c1c46b14290df61c1837c8a370e7c2a844b1967219d2233c42d07c10f3e1e787f687ff0d9406383608573092415c43f9877e29aa1d6c4610dbe243219dc3ad15e900be31e802e865302a456541a786de2dca05ecb0714ae26f43d3402f805e069c57d80bd0c2a10cc54f40bd817a217c45a41a7960e069c4ea8b87017a217c56a8477075e12c45768a5708ad0c9e24a865a834f2e1c05e8b070442247452b885f15aa11dc1d784b1137a115a05ec22d0c7a123a017c63d005d02ee11086dc805f146c57d802f097a12fc534402f960e00bc28d885f017a0ca457d8057075e2bd419d858f15f60ebc2418057064e175c15984670bce18341ff83f90f720b043818119034e02ec0f7433b93f20cec3a94327900e20b2017c02f064d146e5838b8710be163c3888ad5044211dc1d784b1103227542598a57160e))) (q (ReplayFast.packedGroup 6 0x221408e400f802e003c00984df107510462f7863d0966176a1eec82916ca293c31643cb81221fba1cbc36f06ea2a021c8c2c515ed0df66078b0486672c146078474812f168404b43318b260b3216ec3310666071216cc9bd0a2108465128210845f10b4214894e82ab12fc0aa420f856213a20f3c09109cd070e116830482f73acc4c88eb4821f165c2c4894280ef2e7c136406f967e0752026c1e719360c64580885d10be36144bb8a030c7e032c6bf87db0626002c324832d1d92070c026806f1d1204fc24a8b051c9a18541108f85045e396403b817b1b5e2c3c5838f190f5a1f9449b82d880ef079c64d83191602217442f8d8512ee280c31f80cb1afe1f6c189800b0c920cb476481c3009a01bc7448b05041e01dc7268daf161e043a107c221126d01de09f849500ee3cbc7ab8e9f19360c647c287e5041e36bc587420f85ba36bc10742dd898a3acc75a88431332050c24c834d1e3108be4878daf161d04fe72685190cad043e48783dc80ef0ebc4dd406f9d3e08847c282b5073a17bc275894913d626ec1178f2f1b5e3d5c2758b0f121e083c16e8659153101360f38b011d92070c726861519360c6431f80cb001625dc6bf86490fb6361442e8a0306260cb4110885f1f0a0ad449b806f1b5e2c3c48786531cb21eb432c810f1b5e18cc31c8221126e0ebc2d7804d15fe0ebc24186150156088416186cd17b6234436e80570c322e0c102828101e601dc2ab410f892e2c1474487e5160e3c6416c86ef15fd01be1d784830c2a02ac110886510b2226c1d08b0513aa2c1c4b18445142a0e5c0608111021e11ac206827904e601bc1b08369001225fc14181850b2e0df44eb8971027d0b667ab8f2f041e2dba07cc4cd160d01367ab84830c2a02ac7c284b901823cbc5838f19081a133410787f31536120c30a80ab04423e141a68e8909d62e6c20883cb176a013410c836901f20dfa107cbd30f49070e110893715fe083c5828b0110b221942d580ab044221fc4fc8185092229d400482d913ae25b456389670a26070c58a899d094e2c1a107cb0110ba16ac23d86150156088415a849713aa083c57f887f13f21b740c2828914ea1ba44eb822109d618545008b8117360be2107cb010442185424b89d50b5610fc319863915fe11ec4d98615015608841618bdb10fe27e436e818514ea002416c89d7158e259c4b98a6910ba0a2411082b5075e185443288590af2070c3c38b15041e25ac1c8846b0e6616fc5008bf8872316941c8891108b21faa534ca491182116413b8b4f15de0b8c2b04a01800628022d5cec903ce326c18c863f0196002c4bb8d7f0c921f6c6c28b0110ba280c189832d10be088464d8319126e16aa4b1c615015629a42228111012924de31e8a1b097a20be25f8a688b570ebc30a896306123a7c1108f850b563cbc2488a7515fe0b0c36689f91b5e06145878a1d121e194c2b787bf1c82265c32c8f57160e3c64266845b145620bc71b89368b5708843778afe87bb39643d640778b06302a03ac07700ea16ac13c4075810601d41ee44e58c2613920f3c4610192079a5b0c16316c1303e2348bee86f70dec1bc42cd88ee0b325d6c49f12d525de580885f16d51a0e4e28512891b203c3414125824a25da063cbad08fe015c063848c9577007455d4b918e9e2b82229c8c508a525f623b85d6852725f414945d58baa2e442e94bcf8d1a0f0a4a4c01900422522586c3d5179e07620bcc1790c2a2c3257bc59515ed2ca6051806d04f12c361ce8b288d8305e457f469f90b2219458a44b7960e268445086c10d3e06440ed4397802e004425c8396846f12dc11b44d58976135232ac45d0fd1194e3298655149e39621cac1d5072a2c3244bc48301560bfc44b46038632180a28bc0ef0a2d303637f89b30ed91cb60c1872c829721743768ac30295302e319863916252b7e02b847f15bd300e1d78962913b2c1c44e8a2916ed2f5e18488e6818b031406d840a962322ec09a8b110a392eee69f894a976711843f44b7797662c1a50dc63d074128662bc8bba938300840118c0286b30d641a247eb91121fac01e8b8093730ebc4dc483d8c722dda321cb071382190a41dc63d0d1a0e823d4ca1b17ae28622e2cb0110ee17120c9cb070f52064c41e883b0fb21642604cd911b4d101e52a834280db01b40418406980f27b42404bc187322f02602caff15ca2d9c0ec41a788ee069a601c47714b930063768746958b07f456244af9a6e2bfc57e8d23095d24ae241892a808f011c5ffc6b711cd2ff652b8a4697f7295c5234bf992322b6a271cacf09c52fde2cb858f148d1a4617f869082f305dc0fc8b32805b060c01687dd159601b40bc4bf38aea212c2c2857903891cb65f98afe8b0f161c57e47258e5a1c9426e4bf58f6628ac4de8a1a82ff2bfc0bf8bf38b2609b25bec17d0d8d17663d885d88f6f0d5c2c98b350f6d1ba63748b7c97e30aa417e847c87bf095412c85f107bd2d2e2cb802c9683165411f48cf82c62d2a061cb05119e023c5a080c297ab0dbc5ea43438af22e1c1a14bef960a02442f7809695372c147458a9a845f3934117865685bb393411782dc97db2bec3ba89ad0ae52ece2c28bb30b312fae1748ba497d309cc13d806d0d091c163828afa95a70ba4577400995a621ec53980089273165c49c4be786de0dd44a444af8402) (q (ReplayFast.packedGroup 6 0x87610e8b7c85bb08b451942d7918a225210fc7fb0ff227b2084c1090e222bec24441099b5e217416b821f1962086c31f80cb02121fc42b1421f9b5e18a40848d3705dd0426084821e85af1dac10d8caf09110b3e3888cb0853f192414f421f855e087c57042bf95c20aba14fcb91055d087e6bf87da8233046469b82ee83bf3614256864a8233002c08c8d7d0c9236bc21c41a5919606920e1c21b0c7d048e23d8917019202ac1618122835f27141f341a58d62143208ccd71160236bc21c810902321dac10d8cb110ee29f20c6cd85095a302208ccd85001612b43254109801635fc32440fb87361a4207ccb0101d721dc53e40b185de35c40058d7d0c9101be0178b5280bf0cfc71b404995fe017c2e5806f00be18f40248afb0b9606841d98565036e12f42aa8aa080df12fc00b80130c7a0694550405f96022bfc30a8a9100be24c4289804915f60afc2e58a8b152a24a41d98a7517ca02c426285c1056a06cc0f4847b01d611ec181806e81d7111422685c90b861bbc1e7816b05ba2c1c167842509c502c654b8a1f0b36278c583406f89aa1582031cafb08f61484025819d033e27fa02fc2211252012457d805f08f60ecc57f8057163203ac06980d10c2a02ac058806f00c503ae0248afb00be0b5c02b8afe80df2bec05088850231017e54a824916021314182404180820762024cb01057e172c5488a95125224c449783b300921f4402f406395fe172c34281d9009e01bc17f806303a901be23b8a5c80c706740be81f480bf018c26286d100bd018e0318be5046a1c74110861508ee228c1248aff15ca1b341cb84ff15b6036c4ad4063842a11dc451824910ee2bfc30a82210d9a0e5c2eb8b2914ba14ec2ca82f90a021aa401e80fb0689017e57f82210d161c7402f8c07160d01260948b01098a0afc2e58a91152a24a41d98355044201bc182824910ee018c57f81a115d6290453c85790b2e11dc387804f06ce171c02486810389018e494806316020afc2e58a91152a0ecc075806f00c62bac31e848e81d71314247863d060a0924084406f9252018c15f8a951602172c54883b300de181c11089290c2a018c54a8b010b96131415f8a8b15222f341d98a630b8618f431c8633060a36bc124887715fe11dc22680fb08ee113469187e7019635c46be8b6b0e9e002c3248ae1065a36145018b0f121e194c57f819f040208843668d371eae12b430a84c506aa07a47648e9f14ea1ba447a851308c238dc378857919362e3471f8caf01f21f241798e89132e0aec14f84950fca3aac330867f120e0d4c07581c505ba00f457a821f03a901be53184c50b8616c431e8b69060a092443b8aff04421b3430a81e908ee2ca408486e90a2615e41ab86a9078e087c16f80c500dd042630a822108ee2ca457f86cd02122bfc110859710321c3a084ca470af2297435482f90a0103ee23b84550bae160c0ef8ab081d73a7c33f89070d9a04a40d786811e3206143d8888704f60e2433582770ce60d441a38f2f05e2284c5f94063952a2c042628aff0c0e08842e582bf15162a4449483b30d1603ac3748477038621dc02f8a770b2e20f42cb81c30d1618541aa81e902521c3c40c804f176a009c1b385c705fe0754024859b0d02019403181c5080a2e0c13c818d021203ea075c4c515fe1a2c30a822103d236bc48a86cd0e662dac6c28a03161e38dc69187e7019635c46be87db15c221bc71f89970016192421c86530cb2131457f868b04421b3469b84ad0c2a08041aa81e902523b2474f8a75116a0e3c5b58d8514062c3c71b8d230fce032c6b88d7d0fb62b844378e3f132e002c32484390ca6196436686151d923a7c0c287b1152e09ec1858843195e0a1c32d821b0ade1efc297829f0fe63aac760890706a60d2c69b8215095a18541008d71086a03ac21d845508b23a243e4831b0b6e19d4249867b065e3c9479e866f09360684274857d16f5126e7ab8b07099a3d3c295849b061a23fc28f8f4b0cfa3c621a5c34b0c590e3e34081c5007e00f401b8c9b1556245c28087c90cb632bc18d82bb053e3a543f98ea71d563b0c48383530ea610d416e8abd01520754583860d05be3c642668f2f097a0e3a3a9c6cd0ea616c41a582568ea7113c23b473388ee0e5c59485d70c3e1edc2cb853b06120bfc17c8a1703b2061434786a88e1f1b3430a85010f3a0be45b3405f8d9a185423b8b290342017c280879d05f23012374ca4b160d1a3e4d3802703a90e3e7ab838e8697085430a8639088209dc1a2834b007a0314280462d889e11da306c1c70d1d181e4978129174d145653a8790857f2a5458084c510c503b607682be851f145414745cb95fa2a5458084c510c5029657d847f01490226009808884d309a42cb8aff03da2d7449c45c795fe09240c28ba28b7f2fbc0ea45ab812217bc2d2448b93c61dea163c2c709162d022d2c2251065150e4f6874a851f150c1474449889a171c22445a18b86172c22340a595f6015c052458d8e1e075a2c4ca510a9514f61d7863d0efd08fe163860d0c7208fa28ec2c10c0d144645d81350a7a147227dc8b109f60472274c58d047d1316388822d15fe129e57d80570ea512661248304887f2c141cc8918885b2c1c561864283171a840c5441584022bfa14fc9d3116620a208dc285082a0a7a020c04100ba046a214cafb0142) (ReplayFast.packedGroup 6 0x240452b87ab13ba190a103c7b10fe2054c1248223075e185423b8b29160e016c4ac877d1b0a1d7469b81c31a7e173c58281951a46240c0cb82e683a71384417419782262bc46c687fe832b0d2c4de861514ae2ff42cd8bdf154e25141b8837306ae18cc576416195f62f6c54f4153960e016c12487b104461fe43f881530fba184c0c18ab7032a2c14376885d0b2620940f68afd02c2240452b89dd073e1d6c44c83a709c9065642e8b07104a208c22c81830b2620940f68afd0e3e02d452b87ab00862f54106410f89c21ef4087807682a71ec43fd87f902a6138453a8943160d054e3d881530ff21fec4f68a4314aa2c1a0a9c153137a2c1a0a9c5190f6236bc3ae81c31a6e34fc2e787f10afa2b8415f813f1c9a38dc4f9873b032a08047978f570ffa3e146c28845049221741038d231206044c6c687ff15e2143458384cd05ce1bb42a0865d02a61f243a688331d920dfc7448e931d5a3b0448383530cd21e7c7a78f3b110e3c620a9c195040e348c3d88d370eba240c3f88d850402070c69f85cf022636343ff8af1160e0b9c422824900b60bb40cb81d3147e054c4ee800110150dfe7648519038634dc69f85cf0fe215f457082bf027e393471b89f30e76143426682011e5e3d5c3fe8f851b0a088c02d845917aa3c644c08e95167214b464d87270c2a172c06682eb00020b8c4ee840702a6290a175c1d5052e05f45f481f485cf133472687b11b5e1d740e18d371a7e173c3f8857d15c238dc4f985190a1a0afc09f873b1e5e3d5c3fe8f85160a3a2c7498f191d922602103c7b1160e24740a989dd0332204c44940a595f6158405281d4832b124457e87b10ff61fe42a18afd0f621fe442e8195160a2c1c0b08901123a295c3d58ac313ba0e7c0cc86071409065e42e8afb08fe081c17381970912072a103c6ed10ba1f940af80c9086d065657e87b10b12217422c8b0702c2240438f891d14ae0bac4ee804303320dfc35e8bd5032a149410387ab10a22ddc3f686b703ee0832103c209040e1fb2352c7170e2a13d2028c05b00661a943a0805110791206460848087ff20a42904393960e295416b86e511422b0c374814d0725010657d859704d20ffc1b281770081218e23f8b8c8ecf0ea410243838ece0e0a347c4bb0d1d1ef657e8a570f560f9c4c589c70f79216656c847d115a28843d4818504d121264aa87528c1738fc305438387061cf2311ca750c4520f63a68afa8e67044c39946bf82262de20afc15f0d7d1d76658875d195d20ee226843708c2157a419c03f127d20be53a8942904f13142e047b190ba2da442e805b0f6120960c1859300ed208e57e87ab07c91ec657d80ab0f621702405cafb08f60aac2b08756879b29d41e6478f80921e3a176c14d05d9182e271860a8dd3268437447ff9b5e1c3a3fbc399116d1fce2b089aa8c5b18b457e47eb904e208c430462d8f5618b205dc0ab0c2a02ea3f2c15f02ba1ba2176c15d05d9149e175852705c91f5643b8ab68d7f05743a2425b83ee2c1c0ae814d0c2a060c05186b7137a1afc20289d714ea0bac35e825b05ca1f5449e42ed85da0b923e8c307090625923e3c0cf00611f0e0d0843c8f7f08844f547bb8bde0e6a3d8cafb045a11ec08b47ad93aa14fc2bc85128e8f1c5c42f86970e8d107e4df841e8f2b01245514041901601023b5cd85095a23c23a9c51911b11d26256888c8e673634387c4ad136117ee6b885fa8e1b150474f8ea6881b02443ca407987aa0e64206406b80f201aa375c1fd009e01c224dce3f09351ba642e8c008da31fdc0eb448f8c7a123a13cc35704f21ee2053c0a707491aa6720852e8d23118431e87e885f7164c02b847f05f51a064d0870c8ce72bf40d085650d5119be30887fe8cb31cec14a851e871b03341c64653845a2bfc38884a6850b0a144c4460b91b214ec14aca4f1ca909e6051860b052a09e231fc7110f8511ce1d881d486d70dc4239836a8c5b2bf453385868c4b02ac3778b630f8d188e2708a3e86330c643c98d370c05156e342855b03b101de03b8afe8c432bec07e87110eee0c0a306c63d17f9181e51586b7074e1bac27245ff945e1df459545fb96f212b44d845d995f632bc3e486168b9f252c3cc821a8b9711dc5a745b796561e6421345a995f60b0c412459b8b2e163c523458b94ce1d2220fcaad0092212220cc6850832107c4a744e5960a2b0c2d44381845213921bfc58b15f90de61bc838109a50de61bc837e8afb11143ed456f8426261c4c181da8823184c11084108ac7180c595421b84361e4c69b89028aab153c5824415884a044c20a8d208a9f228456189f10bfd0a7e323829e857f10ec22286490fb60afa0bcc17915fd014e0e180528a7739c43f245219ce21fca28fce710cb1143673787f289d3243c32944e3921e396a254c86f0ca5126e4378e5a8627369418942ef85de35f2243c2ef1afd002e177800a8197032c6be4445819635fa21dc0cb001510d63dd8622884f1eec31244258f7635ea18cc3190c410f3e18c863e8437086c310406380c62bfa1e3c145084e173a1cdcb0d160900b60168afe872f153c41743258c2a26e211fc3250bf5068e243823e82ab068c0aa438f95be2bea1a8c01f12910d2e2ca883c868729541a14347939e212218dc9c517f50c2e4de89b4825704a4095430389522bea179c9c30bb1))))) (q (q (q (ReplayFast.packedGroup 6 0x241c44387c10cd6124c3cf824d1e9e20a479d852f1e5e14b44dd8cae83a70d0c79d40ef81662c1457e839d15f6120c42986890586015c54f817d033a07d2059c477075e02cc30a83c101d6088403640c5913a12da059cafd07c603145838ac3099a26f478c81091c6e36bc69187e7091232bc10d844504020ebc51b822d078234dc48181130a6e2b842548461007e11dc114834b0c2a217407580e9015e38fc271865901660ccc23b83af04520d2c76486151a462bf47c28f5703d205f40ce83cd07aa1b6453a86b502921fec27040b38dbe0bfc4368ad1049202cc2bc856d16ea144c1b5822b06b22a9c57640c59a6e0f04075885d07c62c1c64d8daf15fa03140ce857b0ff21fec0e98294818b0f8c78c8ec91b5e348c3f38c9b06320f04075857d15c22bf41008d370c0602bc71b82bf095238fc27186590726198c6c28b07099a1f2438883330a323e147ab80ef052a0314360824910d9031669b8477075e08a428c834b1d92185410083c5072a32bc296852f10520c7448388870cd61e7c7a78f3b1e5e164c18381f1076e23f402a80c510550e5602b8aa906ba07c218ece9f07290a5669187e7063215f45708afd0402180c0578e37057e12a471f84e30cb20e4c6c283c10f921c4419983af08ee3b247c28f571d3e2bc414a8eab063a2ce42968caf112e158430c8777107508a622f8633089d03be76487e7063215f457082011a6e180c05782bf095238fc27186590726198c6c283af08ee185474f822917b632bc296852f10520a54755867f120e221c335879f1e9e3cec7978593060e12ec0ab8923103203ba1f1c3c1160e26f452a84c91486231c5d343d58d820f1459943439e5e14b41a18cae878b07f41e243cd8fce15f45708e4d1c6e27cc69b861504023a7c0be822917b632bc48180af15e238fc1c982950cc63aac33f8907110e19ac3cf8f4f1e763cbc2c983070976055c40c851680db028c03686dc878b106427f43c18c2a2bf457d84a700ae0b0c44b822d06862a7c601880b02fa0c243618b0704d21faa1cac67f052a3aaa1c9ce9f0cbe196c75584171d12182a14ac50d052a14821bfccc70f16331219bc9bd07cd0b965828459075e2bf41d88bef081a17bc14b82e482af12ec0ab42e5866e0b92053c0d1014d0a66230829885cb2bf415882e485130b0c4ab8a6482eb11dc2c9830702e907be0f78023150107be0f780a305110bae1ab86eb03b108ae3938477146e08ac0668b2914ba0be417f81d9009e0baa115c4770d1a08a417f822b14b90d6617c89c08687186c18383af10010cce3fe885d0af6170457d822d04d626ac5828afb08f602ac16186150f1e0ebc27b8a80861711dc1f942ed890a1532173ca5f13f508ae05184ab072a08ac36e40b3838a05ac059888109b50b965828afd007e2c7a15cc79d0f9a1062146c59305990a265f581d884f3366c1448d9884db008c010850484b7006400d8504845f08bc3b442118da60c62106cb05044a0d8c1994207960a3a2c20b8a10811b2c144a789a90d0a023421883da83df0e741ea840483a329c4526821083530b8c1a1419782920d620b2c7f102c906563bc857282eb20645e0414d95f611ec0a640b5816a2bea0aec3dd1d25054e69f85ce829b2bec1618756816b0b0c40540af9b0a1cca052c4250f32044a028c14d00a1003e02d800f045a1c4457d82c30ea9003e007885d0629020e58389bd078901460ae8526801f016c12487b104461ff405a800f0bd20f8c0d484b30c7a229a007c00f00a20c2c5834051816a1ec43f882230492016c041806f015e02d4041802f15fa01bc00789a10dda092402d87b10b1e15743fe884510ba0144583854f014a1d341c940a5877e18f457d80a5142a12f41e040af8c2a0ebc23b8b29015d020e05a858f001e1ec43fe82230492217402d8b050c2a0e740a985d5160e18b43e189a90c7a0bd2007c0b50f621ff43f888450ff2088c124885d00b6020c0ba86ed0c2a0ebc2ea85f11436003c4ea84bd160e202c43d88730e9a1abc35889dd1156226431586910e82072c4ce89a308fa212c17286ab14ea14a42d38a1c82eb1ec405a87fd044618541d785d5143605d431e81a100b609245828459089e11bc23c89a90a8e07ba0bac7b1160e020c3fd87f9079a2bf20b0c1d10ba1020e05a87b10fe22114111824910ba016c2c7855d160e0584017806f15862bf4360843d04da0ae40fd861506ce054c1ab8279014601ac31886dd16e6238c041874d075e12f412d84510395058605a858f0f621ff43f882230492016c582861506ce2a9c1ce85d506de0dc41b985df0bca054c2818b1302ee0764051828c82a718dc0ba410f9b1a1c3a05ac7b102a6060c12487fb0ff2016c05a810f160d02d63d887f102a6060c1118249085e1f7402d859303da02d41ab84a082a71ec40a987f90ff627b45218a55160d054e3d887fb0ff22c1c0e987b1160e26f40a987fd075e13343f8875d1a6e070c69f85cf1b5e0afc2be8ae11c6e12a479786151d3e3d5c7c288450446092442e805b1c9a146423b816113e62ca44ac887b10e61f243a6873b040e1bb410688331d920b9c3be8daf0fe236141118d37038634fc2e7805b032a348c481819706fd0b9e74488d91d56198478c86630cd21e7c7a78f3b110e241c760817b09fa1f642bf854b0a690836561885d15fa) (q (ReplayFast.packedGroup 6 0xcbc79e431d910e19aa187c8871e790c067568ec285cb3aac32f42c79d563b0a14ac43b0c9508ae21d86488017002c324421f8c8e1922108cf850ce107be7c2863a83bf3e143004197938e21620c4c593043d030e25a86d08027004c1c6406980d22334061416590f225020abc40d160905564128afe82571a04582411b86f60de2089c4bd072d037606e8434821308940aa40eb919604aa06ec3190849003e0078b06811b21dc38881de801f023437680b3158621744de846109122bec0048711001e03ac5298a4d080e170443682f110e60c3c283899d0fb2199c23e816101b903ae059853d04560234426811309122bec78c8ec90a32042471b8daf195e070c1008d371a7e252c22280eb0fb62b8425481571c9a27cc39d800f1d122364388803f08c23e144de84cd1eae0ebc48680cd02362b0c4de86cb10ba0bf438880090dda1eac26087a7085a142443687f909de1bec43988ed0e8d046e6918903015e2bc41a683011e5d0376408864c801f044c059822b09122bec0468711001200fc2308ac3137a0e8c5ea834f01c60374074800f023615e452b8a53149a101c1a281c510da0bc41e8837702d615d443983d90cce133c4d688e082372bec075871101662b0c4de86cb0442046c175820911be1b320abca750311044e059853d10ba29542aa829502262bea073c639089d02367458b050a7a0e8c0468b97195e070c57d86291b5e08ac1008d371a7e252c15f84450fb62b840cb8e370952125478c851908ba059407380cd17863e143888ec90e4e21742668f570d9221b43fc87fb0492138472689f311b2055c0ce81ee82af08440e18d3f12962c1405789031a46055c206421195e23a4c4c083431e5e13e410841579026055a0cbc53d160a0e8c5cb8afb10ba29540894165960a0e8c22e84770899023629e836b01922bec5e18e8b1b5e26f45308d230fce2dac222885d02ca1f6c57081090456080469b8caf120602bc2748495160a11741d180cd063a03a401f87271eae3b24046853d137a2984172408d9c6e182c163803f160a0e8c22e8a75032e05242278229068a167431c808c858f2bc474982c70c6618e41998579068a1674046c37101190dae58283a308ba2432180c593148e21b4505824916ee0bc41808ba5052e087a1a7c3af146d014e029894a86873c644c08f2f0db6248a020ca7515f60b0c23f805700810cce4de8a40863b0a5c52082e3080d0b1e7c282c70e15065e53a8196858f0e8c1d486db179d02360468b04852b0e8c5cb428b869e27f2144c9bd149a29c45244275924a13ba135c2490fa9093602e8344845f125432e408d811a26a4117422b8a7a2bf44a98a5710b61eac1158ac3148605442448afb16d22774321422b8a7a2bf44a98a5710b62c141d18a4302a22e5c57d8b6913ba06644098892843f1cb401680550d19084623483a917aa1a34016409b813627da0f7cb0508d20d8c2df41df8d5e1dc460641d388b22b4a0c4c1b5174e232c4a141758c72183c16340b381661c440ba87fd10ba1702062c00b03bd02ce06280b315f62b9c31e417582ea031405983f7075e033c06684df0dad05d631e80b2821f0b0c31240c5818a1ff442e810f160a0e6422c87a30b81043e06287fd10ba15ec06287fd10ba2c1c2e08afb083e02ac144847b075e1ff455989bf0f2a207430e822d04d610a413a81d8814b0f3c69f82110c2e029408740c5960e02cc0e9800f0c7a0ebc4de80c514ae062436a8b04818b02cc31e83af043e2bf442e81d315f61c4406280b303de15940d083af08ee0c54397824915ca05d210fc6d51609062658387ab15f61c4442e8ac315aa142422b863f0312267443d887317e1062657d8a8d031107d65838ac30d961adc35d40c5960e2b0c4de8a55018907be0e980eb15f5074e0598221126d05e644f850682eb1b0430a817900da13fc58281d906ae1bb406d838682af0bc4449412385160d5a089c57b043e290a059c11302461c4423b8615016608844368249160e295c4de83370b36175a091cafb05562a7a089c0b310b61fc407586c9094d03be56487d8816703bc27980b3160a0e7430a8afd024600fc2348a37045a033408985a310da0a5c12482e30f9607ba089cf191d9202cc58284171d3e3a2c0778123021238dc6d78d230fce2dac2228afd040234dc1998489195e240c089853715c212a424a865b0cc61c9c58384cd09e63e147ab81571e5e19a43cf8f4f1e76221c4838ec11d56182c07580ae82af11dc183817507521a340ab8a5882472c1c22d8e4d099a3c645b580ef1b5e0ccc0598b05073a105c74586151a461f9c57e8f851eae3a7c0e9857d057e2b8409f84950cb63b2423b87270cc6048c4248eab1d82241c443866b0f3e3d3c79d8f2f060e0edc0e3838482472dac69b8afd0402348c11080af1206048c65741d381de03ac27940ef9b5e348c3f38c9b063203bc075857d15c20afc6c287c9066602cc582839d082e3a2c57e82011f0a3d5c74f8d370c0602bc27484950cb607d40598b05082e3a7c7458daf1a461f9c64d831901de03ac2be8ae1057e2bf41008d370c0602bc27484950cb636143e483331f0a3d5c7648b071e32133422d86631c9a25543a98eab1d82241c44387c10cd6124c3cf824d1e9e074c3d241f59c6e14643058e3f1d563b047648907160e0d4c2668f191d3e) (ReplayFast.packedGroup 6 0x51c104819303e909c6580885d03b609c42d4427382f22bfc02b82c3029a2c1c2508b0502be11fc58086990e2e030409e846302d104f65828b0715861bb442e855f15820eac170812f027a08240c9c3570af20e1a0afc0c1160205e423f814d0e2e077458384a115fe0b0c0938463086e285408683b9077e1a340be82730b761b1a093cb0502be2f2c093417996022c140a68afb0e2e03040bc8bcb024e118c0b44179829a2c040608afb0e2e057c2318168824f2c145838ac3137a0024376885d0abe2b04370812702f213bc3ba81f50d6e064c4ae87d8817b1a5c05e86fc82bf2c1c4de8009160a1bb442e855f15821b8409384dd0eea07d44bd87d8829b2c040af82950e2208b457f805702990a5614a813916fd0a560af8b01052a1c441168aff00ae053214acb051602057c14a800115fe0e3602b847f0556186405a85610eee10dc2af429593ba2d1a0e8cd85095a0a520afc0c11602217457d81d102bd06de6c281b683a31fe42bd41b795fa348c100852c814b36140524169875e2f8a0afcb05160e2b0c57d86e5096a1c4400486ed10ba0e7c0eb8925036e22644d1862b09ca13bc1d3874502be059c0b484f103a22d7a0ddc627099e075a0dbc711160a1bb442e8ac3099e16340dd4179960a2b0c0bc413d960a2c1c2868ac30279030658080b315fd025605580c1012a06da1bfccc7198a1e141bf8a75137a1cfc5ff84a316220c2430e85f28523120c55289071d4e28c43f1837a84f70d5c0bb829104f5020e295808286f72c1c78c84cd06f50cce1998b071e3213341c685148a3f149c58345158a42147c28a415d8d520572041cb071586020a286cb07137a07d211fc30f047d13fe27f89950a1906ee0dd89f48a5721a456a4471920e1114518837b8eb23d2c1bd402b844211642758be703a62bbc5c082f1146a15e42b682f7139a2ea4238849f00560fc21bdc66d06f614aa298c3ff154a14a421e82ba890309dc22c8683090215e40e985168a5f275411083150a261eb415a8a55120a28d45c0426b8306092413584d10f6d145e26982771471026e57f85930442060c309851711460a5c12484d100ee013c04d451795fe164c1108189103209243678b808a2b14547a58517061914ae28b8515061914a620b822e88072bec5808877036a100c359844e8577198c48382ba8a4b2bfc69b85248a4f2cf43368211061a077c26685208a4b08041c5434f9d4e0c044838a3d057728c418e81ef0a420d3a147ca310cda084418681df0a420dec3b088e50eb108fe29081de802708fc1478e4105750036006801286d70f3c1b58afe82a72bfc0e1815286f73d441bd41ef9e9e07ba290cf4f06f5147e791867c89c7390427145179eae2c92108cf57042114567ab862e85cb1cec172450d8a3e0b9224ac49505c9141639d865a8a071cec32e44ff8a3e19721eec3dd0a4113f61ee8e9489f320a474a43c5856a17020fcc1f9078906560ca8afa8313062457f441588c21fa21f1c41507c507360e68afc818722fc06143d987b22c020d6c1ad1601106620c8afa881b1034580441580a6105227ac1ad15f508d6580869b0469136e23f891e814f06cc05381d48977236c46b873c893b2c041ec86a507cd08d658089b310ee1bfc38889e9062a04a435882350e561db20a5cafd160a052c5d7849d0d3a249c25d44cf960a2b0c54144b38966238a24ec7f1160a1bb442f8ac30f5620540a58a570d36254c480878909ea075c38483a7093a227c28388170e461b0a0d2c85f0e22069445f85c4899301244e28aad10f912ee58283a71586249439286f6896f074c0ec44ab85862cb457d44a7887e0e6a250cafd10d22402029c05315fd124e3d98ad9145629d44de877a88df2bfc69b846e80f311dc17f807889073a7c20b8736884f326c57d8caf0f92109a217cd3715fe2bec3e4842e87c717ec10083e288df08042b142079d3e081a1f2cafd0f420f920cdc177033504d66588afb179204d2138c6e70f0a1d02137c26f04e2100222bcd2316a1114e49a8452884b109457d445193922902118ce9f082e08c2219c8c10a2903ce2ef86090ba901b623b861500da225c02b8549086602ec30c820501e6155c2c1896a889f27a4580444d918e2902222c677107d10f620b86048337058c0cd404d8f02013418a43d784320f6c58583d6839b068429f81cc887728ac40d412b960a01240954435803210d2030c21900c21b7221ac0210d8a2d6456d443196021c441ec442f993632bc1cb85b6885b1c4442f8ad488331c4420c44258ee22cda20cc8770f35103640685c082cb29d44db81648137026c0ec41ad90ee06b202ac59300aa0b32203cb01100e21dc18243e39ae2348406e83e287f70a6c10c43f38c2a25f21f1c4ad136108ce2c1823287b3217c41c43d593da290a1e8c30907f61bc21e6c47f169908ae065822a878304cc4b543b787162ce21cbcc9b0bb109e66b8875f084209e42ff4395895a25e21c9c27715dd04d609a828e86673c94199438d899a0c721c2c479151d0b2e23b844c85732bec23d86f483ff07f40fc81ff03f60ae2003c875000d06565138a25032a0b2a1b5c36b06310656379819486f73d5c29542918522048a1bccf4f0a610dae3cc8bba869f077c186434d9d4e1464552405384361e64029430f9e460c3a1a1cd3f0f250cbe197866a8667))) (q (ReplayFast.packedGroup 6 0x15045c580a480530cf419a832b067e00a42a881c8817b05d410a8122812b08841f940839a6e0e5a01ece3715fe2c1c4de8221007a020c05e82c3012a18cc31c81291d12326c1e780411ae2032c0c6822b0ca236142568aff021612a458285411b5e2c1c4de83e71a460c6438389b10c1608bc57e82211d9213343778f2f021e0574302890706a619a4108830d03be14845188f18825318544be81230b2e04a204acaff017a020c04a41298c1a2bf2091c0570586088430a80bb06b21b344be85010b060f04022410f9b5e12b46c28d71193611bc517409582ea11fc02b82c3044218541d780bb056602541148281151e1ee42c1836c821736bc57040bd81062c1401e85411d92326c1e780411ae2032c0c6822b1c6e194474484ad1b0a2c1c2668afb195e1f24029870712f212a428c80b50c1608bc6d780bd1b5e3a2464d83cf008235c4065818d045619442568d8515f61f2465780530e0e25e42548b050a8202d4305822f1d922c1c4de84cd07ce2bf46918427145e0574302890706a6027c3f18b510ced02f67268765154a18144838353013e1f8c33b8b39085e28ba05acd7119362bec3e48caf00a61c1c2568daf136102be7538353014b1f8c04f4083960a00f45838b01014a38dc4de8aff159a020c23f82c304421854366897d086a165c1e88a5c814b20b4407880d17c9020e5828afb00d6393428c8c9b079e01046b880cb031a08ac32884ad1b0a1f2465780530e0e25e4254854104423b247448aff0c2a10d46d789b10c1608bc1ac87650efa2a94302890706a6020c6918427145e2b8c33b87e31a6e090c19940439e32010a041caff160e26f452b84ab17ee25f2035cb07105a203c4068be4807b088457f8b07137a18541d7843500d60b0c48b8985021e02ec4fc85491806012c0c2830900da29d401e8b07160a2ab402489bd14ea2874423871313c21a0a01eca1d145a025431986390c1a09dc57e803d03fa01c4099896b0b0615b42cf406b9d3e3b2464d83cf008235c4065818d045638dc3288e89095a361458389bd099a2bec65787c900a61c1c4bc84a9010634dc2178397171e182c24a85191b5e28bc0ae8ea7058e241c1a9809f00d609fc1f3867508ae2bf204ac095074101b623d83af04420d2c114806c813f0cbc108830d1e3208fa041c615160208847448aff160e26f423b809f1d3e38dc02084ad19360f3c6b880cb031a36146578afb0f92014c3838979085e2e3c3058daf145e057475382c70456194425484951d92241c1a983af08ee08a457f834b0442185458380750cea09fc199867b01063cbc59e837a813f2bf452b84ab035e2fdc2eb4083884210d42c98183060e2ba447e841d0a46066a03ace3716a22ce40d78d2280d7393474f8e37095a36144d883231d3e1f8c13f82790961010e1878f2f06f50106020804301f22bec035822d10c501ae0218b0110ba20e2021c0411602010c1d184590f45010e58389bd00862bf4250891d09822dfc0cc8813112501161ba803d1689010e0528aff1602217458380410b822b443fc87fb0182010c02b8459015618542a480b500f20b8c57940438a322c0442e8b07137a027c7268c9b079e07446d785c10ff21fec0608e370872195c0208ad100d62bfc05282c300863cbc436886300ae08042668f191d92043408287511a6e0dac2be8ae113e602bc052804110c60434580885d008a2c1c4de809f15a211fc57f805705860e8c22c8a570c1a2ef4134836502fa05dc1ab820503ee0b8c0418074815f348c30180af0eca14c474586150a921bb41c68079127e2b12052cdaf19360f3c6578afb0f92014c2be8ae1057e2c0469b8aff014a13a428c885d160e01ac4de84cd1e320104764857b0e5e21b43fc87fb0492027c7268955018238dc3b283ff02160114319863915fe01041d481830c262b2c55b827b03a602f40c4410b9e5e14c474584ff0cc619a4108830d03be14845188907087a13e459c81b70f56295c04188bd0c7d030652a83d4817b02a414b409f94ea17045ab8a3e80d71ff426285c0808b2514020404390c6034c06884db0c6618e423f83a308b20ea430981c7040a060438183810bbe027c085812307e10106580804100861c5c42e883880872c0402080c115fe2c1c07c8afb160a1a6c376862702960e7c0eb81bb000226744d1847f00ae10dc11680d10ac21b0c14b824910e221e40bf8196808302f457f805708fe2c0442e814d0e2e04bc18a824915a22c1409081290dda2c1c020899d1346010c250805704922c0438b80c110ba0024439875108fa05543a2815112860a242cb816116b6171c3d440438c2a15241c685a905fe01ac4958b3b14b9010658384a1160a2b0c58086990e2e1bb4060884f024e04f402181511796250c5218507008215e41788044817b2c0442e814d0e2e04bc18a8b85193636bc7648afb195e1f2457f8d37014a2c0442e8b050e2e1f241248ad10d3238dc0ee8519018221342a08e8919362c1c78c84cd137a2b0c0a381bd0179051e1e781d10872014c2be8ae10952182c11786631a6e2bfc0db86a9154a1814483831d04220c340ef852114623cbc3ee8329038e0914381412f82be05e423f8b01160a053434c871701821bb442e8b071586128457f82c300ae09cc4968bcb070628544f7869508d60bc444f855f025e09c458389bd0dda) (q (ReplayFast.packedGroup 6 0x1046b880cb195e2bec3e480530e9e08ac6d78ae1055e12bc27480291c9a212424a8aff00561cdc48383530a3e1f8c7538aa500871494591402b88ee004c58389bd1d663ad43af8843155626641ab87b714ba050c027830917be2ffa014cc9b079e01046b880cb195e2bec3e480530e9e36bc570822b055e348c25784e915fa3a7c58384331c6e1494305815d092a3a9c180890706a60a3c78c401d80262c140248b07155a0d1c5804013960e004c52b8aff137a007416183e7177a025200ecafb160e004c52b8aff137a2c0442f83370e222ef404a82490629004e57f8afd160e004c22d80bd15fe2c1c009845b14aa26f400e859b154d00760208b07099a00a464d83cf1ae2032c0c6822b095a361469183190e0e25e41968aff15fa2c04009845b027e14647268daf136225542138a2f16460ffc00e8caf15f61f241008d370c8213e40158ec9087a241c38882210bde0a14021820909d60a0c0b182b504a6024c25d82a70ee21dbc11b8b6d0a063a2c1a98445013d010e1ac81d880573b2421e89071d3e105c17280ae803b2bfc0208afd16022c1c009845b1c9a12b464d83cf1ae2032c0c68d851a460c6438389791b5e26c44aa8519084e28bc59183ff15f61c443e48caf00520e8c2f7822104560cb409f8a550402116476489bd1a6e113432084f9087a241c0158453171610ac745852906a6010c0208afd16022c1c0148ec9099a007478c84711e5e0ea404d404387ae024c3808c0708a20bcc1aa88d511a62e0456b874280573b240148aff00822bf45808b070026116c72684ad19360f3c6b880cb031a361469183190e0e25e46d789b112aa14642138a2f16460ffc6578afb0f92080469b864109f210f44838711074617bc110822b065a04fc52a89bd1d3e185420b847705ca3a9c1a987e300d6012455688a1139a00ac00d84eb0506208415a8253015a1034049848d180d00ae0208221005217bc1428aff0f6e010a009cafd00262bfc014802b042a0e8c2f7822108b20aac05d8443014e18e417183928057010401485ef15fa08841428aff00260b0c26d802b0b721342015c3a308b20f3426d83570b862bbc10e8bb6802701040148d711b0a326c69183190e0e12b42138b8f1c6e0f3c065818d12f2004c745860b005614647268765154a10f4115832d095214a4764890706a62bf457f8daf145e2ce42228afb0f9232bc1008417066619ec69b853880d73b2410383328057010457e80291ae2361464d8d2306321c1c2568427171e38dc1e780cb031a25e40098e8b0c162bec3e48caf04560cb42548ec9160e13340158029008235c46c28c9b1a460c6438384ad084e2e3c71b83cf019606344bc80131d16182c57e8daf145e057421e822b065a12a42948ec9120e0d4c6578afb0f922c043888b0716a20e8c22c84cd123205a42e180fb1e3211c4797809b152a020a015cdaf145e0574294843d120e0d4c04f8b510889004e01580130a8201041108afd005238dc2568c9b079e35c4065818d1b0a348c18c870712f2109c5c7849b15f61f24657822b065a12a457f8201160211647648b07099a185424b8daf145e1aa41ee84ff0a3201ac57d871100522bfc0208b070f5a14bc51a890504922a02035ce4d167213f421e890706a6027c3f18d370cf100ae0148e37008212b464d83cf1ae2032c0c68d851a460c643838979084e2e3c24d8b01002601ac72687651b5e28bc1ee851915c613f421e822b065a12a427f8ec9120e0d4c5838aad0a8201040148afd044217bc10a8aff06963c6423b85cb0c2a3b2471b84ad19360f3c6b880cb031a361469183190e0e25e42138b8f093639343b28daf145e0f7428c8ae309fa10f44838afb0f9232bc1008b01160e26f469b86790fc60c3c1bd8f2f04d60b74015405189e201440e5401380822bf40148e37095a326c1e78d71019606346c28d2306321c1c4bc8427171e126c57d87c9195e08ac19684a91d922c1c2668e9f082e029401484171d3e38dc02084ad19360f3c6b880cb031a361469183190e0e25e42138b8f09362bfc57e8b0115f61c443e48caf04560cb425482011d922c1c02485191b5e141469b81b700ea004c1ee84fd090608c475383530fc60ccc1a080831c9902966d78a2f0d520f7427f8483120e0d4c04f87e31d4e2d4427e40838082085401483a3160211645838b0311962324215868b06aa020c240847901cd020e2f78221123608f4353821902d615c2036c32b040900f652a8a46805300f45838b0108b62bfc0148057160a26844de806d08fe0b5c0418aff005200f4583845b0179020e57e83e5031e217c35087df02da07ac0c5850b16da165c5aa4029807a2c045828029160e2bf41f2885f0d4207ac060402995f62c04582803d13422c1c4de802910be1d2c3508bfd0c7e10b4232858903d627b453986b70ee61dd43d0810a80533a2401e8041160e2c0422d85191c9a361457f8b0515f602d41008daf1ae2020c3b58b23154a12b464d83cf0196063465787c900a61c1c4bc884904560cb409f895509fe26f469b8ec914aa348c32086770602241c1a980a5021e2bfc162824900820854764803d160e116c58288a114aa3a244de84cd1d3e11dc1d7867503fe09fc04f812b00922ab404989cd005205a448682dd164d043e2cd809482172efc2c540a594aa26f422684cd05ae) (ReplayFast.packedGroup 6 0x12e002802b1602012c57f8afd0402015c7268c9b079e01046b880cb1a460c643a78daf15c20ebc7448b051a6e180c35f87ff12aa00f43a98e37003a00140158aff15fa0804580804b0fa22c142a08c9b079e01046b880cb1a460c646d7829f027e3a241178d370c061afc3ff8f2f1c9a14647648b07099a1d945528605120e0d4c3348211061a077c2908a311e3100f6009869b160e26f452a844d007a146c4958bdf03d20bfc036404b960e004c58281b50d36010e53a8ad9137a291c51f88cb09c2012c061402b99360f3c0208d710196348c18c874f15fa00747648005160e133474f847b075e36bc14f8ae10a3200ac431841715fe34dc10080430c061afc79787ff09d23c640318e37086639341ac89550a0a198c3348211061a077c2908a31120e120c1ff8b230c2a348c57e8c9b139601d409a81d880c72bf40158005003a2bfc0218f191936348c18c83cf008235c40658daf053e1d3c5708201117234dc30186bf0ffe13a47978639082e218c28c83af1d3e08547648013160e133424d85050cc619a4108830d03be1484518890709060ffc3b286a91c9a0dfc1c5861500c501d602b810d020a13dc02281d880573a7c7448c9b079e01046b880cb1a460c643a7801d000a36bc570829f00ea04fc5828aff00560c9c72680431e5e2bf41008ec9160e133469b86030d7e1ffc4248737120e0d4c3348211061a077c2908a311e3101d664d80411ae2348c18c801d000a36bc583845b1c6e3a2457e8aff040234dc30186bf0ffe010c5828ec91d3e326c1e780411ae2032c69183190e9e2b8414f84a90c16125453a8f2f00262c1c4de84cd00ea3acc75a875f108e0c9447340758e6e241c1a9866904220c340ef852114623c62031c0d100ae11ec658814f0222043402284f70fc2100420281d9052e0d74211841b1771010e1d7847b05f60c1c2c9866f11f9007600e80131602217c4038826803b001400e8043160a11645808041160e26f40098acf0746285457f85ef15fa085431c85c90b86267c02b886308fe2dc40318459160e10cc57782e30ac205f436340638f6e0d9430f85970612020c43081850f6a1b1c102881f00c60fd452a844c80c721f44ef8a4680971ed4245404380262c1c4948aad153a2c0200ec005003a2c143fb89ab08b20e6421f85ef07362bfc0258afd160a11ec10a86390b72170c021804501f6040c09880ff0466018a021c1ad002500765838aad002601241a38b00800b001457d8431002500261e78d710196014c3a78ae11d9200241c58b228013212439b890706a62a9475387e3013d001657e8005003a3cbc23b808f08ee00747978307000a2bec00980430dfe2b6458389bd15fe0cc43db861f1602016c0fb837710ee1c4400482470e0a24ec5f6896f12c21dc435b8b6d0f66288c5388bbf00ea1f643c3869f05f9023e58285ef08b226943db8afe80eb20d410940058086004c57f8afb13662c1c24986ff075e2c0443b871117a2023420c8645151215ac4778777000a2db402287bb1609014674f87e304fe1d7c21086750efa0eda021c3af003a3cbc3088afb00262c1c4de830708ee25d41ab8401015a2c043888aff10ee164c52e88fd06da29d43cd830302ca00142b587710ee61dd454488f711f61adc3d98a4901de288a00ec01315f610c40208d7119362bec3e48caf1a4603741e780cb00a61d3c00e806b01262c041ca80751c9a026c6d784af12aa010c115832d027e146458384cd014a2bf457f835908ee18e410a84590442004c57d88770dfe1c445f68009008217bc57e8ad9160e26f45b8861f06120c1c5fa80510b2e29c45ef8aa700b6076438284f11276023c3b88a29177e283c10c8be1054615bc3ec40a59d163c64764853080a32c1c0098ad917ea2bec43b86ff0e222fb400489bd007a239c51482a909de014204dc01d00d611640b4409395f6004c58088770e22201c18240838f6e2f5c52e4075803a01ac0208c9b15f61f246578d711a46037457e8013079e032c029874f160e08ac2498389095e219c189832d09d201d4041845b1c6e126c6d785250d523a2c58384cd1e323b242984083802613d4580407580262bec58381b5046901ae03a8e4d00d62bf4582851915f615047448c9b0f9232bc0208d711a46037400983cf0196014c3a78b07137a08ac76484af10ce0c4c19684e912aa21242818daf0a4a010c5528605120e0d4c28f87e30cee2ce452a844d05ae113a03acafb00262c1c58281b5046901ae5838013160a1324580401d95f60074014c4310025007664d801d0082105c28c8e9f079e35c40658caf15f61f24029874f04563b246d78ae1055e12bc274806b1d160c9c78c866300ea00742e5822d15f6004c203802880eb39340218849052101ae64d83cf008235c40658caf15f61f24029874f003a36bc57084af04560abc2748b011d92105c28c8e9f00262c1c266841f005239344aa850500860ffc241890706a619a4108830d03be14845188f188087326c6918041195e2bec3e484af00862bf2014cc9b079e01046b880cb195e2bec3e480530e9e00746d78ae11a4612bc11582af09d22bf476484170a323a7c58384cd08b6149471b84e30d520f742828483120e0d4c3348211061a077c2908a311e31007600e8afb0862004a00ecc9b1a462bf4764801d1d122c1428c8e9f079e)))) (q (q (ReplayFast.packedGroup 6 0x2e4a037c77701f901b6582845d0be9008600c801f0042251a003c63d000d014652b805080d72c141b1837c80cf2c142fb825502020f6a032c0db02ad00d623081d5006a035a031c5f10cc9018639087290e090166131805880130024025405f9c6e146408c865680a7187c5da889080a32bf41588579170e071201bc0c9024900be57e8b13129e15b40e44025960a11740ab400f81220adc2fe82548013003c580400795fe2c0400483a3160a001c00284b280132bfc5808007000a10442598b04800f2bfc0028b01160e00240288025005e00dc4df800714ea0b6c0c2810900a612f404c4053800a238a003cb0716020144012802f006e13140038afc805f0014063847f005e238c037885515fa12f425f81b308ea15840ea83bf023e02043428ab4806f009411089370009009600480511602012c583800515f600dc024882d0992088c01788e315fa19cc2d985bd004a2c1c5568009159a26f445781b506720a4c4a680eb0d6d00961ac8435004900de1d78005160201440298afb00be00bc388887700de00dc1108afb00121bfc56c8afd042a00142c78b07088605a423b8391056617c422a894f156a0d9c30f805b0ad60c24382896917ea09d2012c1d909a60184012405f80a22c04002802f11c601bc02f4037809608840288b01000a00bc57e821511c614fc037858f0bde112c079860f05a20bd44a781c9006e2424033825f04ca07ca029cb0100a2014c002802f11c601bc1d7805f95fa0854002853f0442110c0b48391091e18541598455129e072401b84df00ca1b74120823b0399014e0048afb13661c445838ad90d3610945e884190d621ae421d84a311d62db2028cb05000a276a025cb01000a18f40048aff009600144ed404b960a00bc4718afd097a12fc0258afb0e22049c23181688097001453583f9132629ba022cb01001e2bfa021c22f0c0a198c48386691462084429081df061901065918519154900f6744860b007a125415d403d9d12182c3b28e89058e0d32015c903003900a6302870d060100960028afd03420b244858bd88037054c243400995fe001431e8b0113b62c142598f2f01662c1c26688e31e323b2474f8daf19360f3c6b880cb005e348c18c829f02262bec3e48caf095e1d3c57084e91d12006c72689550ea61254331866902d2117c0048afd0a7e01bc23b8519075e0d2c0ff81c9067e017c3b28aa51d4e0c044838a3103de0c5c0ef83791e961d6469b805080370014580863d15fe276c58288e302d2117c017806f0a7e12fc25e858f15fa11dc1d7834b0c2a07fc0f8802506be2482004c005005e19cc57e863d11c614fc0378477160e0ebc20f85cd0b7a20841a581ff0152242c0e4400794ae15a42604005800e001457f802300360884004401394ea23e45244007800e010457d8005160200a457e87110026088427684ea800f001c57f80050046006c1108009858618540558b94800f002457f801315f62c0443b8711160a001c0158477000a08240098b07060e0cc430f805b06ee13c43c1814516d900ae797843100d500260098afb0862146458280071c9a326c57d87c9195e014c1e780411ae2032c5808daf053e195c3a78ae11d3e2bfc00988770e222c1c20f8e891d9200145e28209099a2bf4691831107c6212424a8d370a4a002459184cb154a1dc47538301120e0d4c0158f2f069e3c62015c3af08ee0c1c30883310802016c5904007800a08240098b0708ee0ebc5808aff000e164c18386110806004c57d80050412001c1838aff0b2621dc388801b160e102c20080ad1512229451483c706ee23a42b5836c800f2bec388801302ca106453a8b07137a1cfc37c8a8909de076c47b88fb063e26bc31a8a49144e0aa43ec81cb02ce001a00ec6bf0e1d00160028013003a00ac22c83a307b211fc5ce402b800a11fc1d7822915fe010458389bd003a295c0098b010bf200ac582869b148a1f4442f8ad900ae2ff41ec8431177a24ac5ef822d16b6068c1fe837706ae0a6c5fa82d5023a045c0fb82c100e6088c5b687b90bc213ec10c871880570074002847f075e08a457f8057160e295c00989bd093a2ff41ec8431177a0d645ef822d154e07641b8837308521474125401d803a3b240028041160e133464d83cf1ae2032c57e8d2306321d3c02584590bde0e8c6d7829f15c214644318aff0402018c79780431c9a04fc69b86030d7e1ffc4aa806d0056150464d83cf008235c40658d2306321d3c002801d009636bc57080431c9a2bf457f8201042a2c0445c863908fe018c69b86030d7e1ffc4aa829f027e3cbc02b886301a614641d185ef08b2004c56c8ec9160e133401e8b191c6e3c643b283ff0a06198c3348211061a077c2908a31120e10f427c8ae30c2a01142f7821506ea0d5c5b880a100f211d2022c3650c3e2bbc2c1830905fe0fac1e98bf50fe611d410c851102b60e2c05b814f008a0a843e9406d9d163c642988b23094e015c64d8045020a04d2021c041000a007457e804b15fe018c797820100ae218c28c8c9b079e35c40658d2306321d3c6d78ae1053e2c04009802b15b23b2458389bd099a29d424984330086144469b8e371d16180c2548f190d7e1ffc24d886b0a620614354838b1962053c0468111008a128c03b81f706b612da031c3a308b213543b3404380261a6c58381b50085) (q (ReplayFast.packedGroup 6 0x2c1404885ef074611741ed8025044226f45808afd17fa009c36f80bf07da0162013caff001200c40028b05012217bc1d1845d07b602c41168afd02fa2104074885f04a2023c18a802704922d2a00bc221000a2c1422e8b05073a2bfc2c9822d160a17bc002809100ca005c15a84ed062a09240428613030600b425c868e802f2bfc0048005160a02442f78065160208b401887ef04a2009c002803115fa005c01c824910be0c5201cc18910be20e2013c087004e05bc0b881aa806300c40028b050746019c31c8633004a0bc40588b0714aa26f40348aff009e07f401c80090bde0244127822102d608642cc811b145a01c45a48583041606c40f8406995fe001458283a300120ac4036406780062c12007c469007e2f5402282b103ce019c51a888909a6003c3dc40678ada2c6a018c005008a2c140188163049d00c6582839d008a019c002820d15fe2c142d580170bde02dc158809108d200fc1ed80650dbe03f40188aae80cf02ec0228b0500ce00142d580170dbe143a033c005160a011404882b108d217bc05d806500d2019c05b81d915fe011400285ef12660ac4441803f05d6050405c80bd0aee28d205ec0bd15fe001401f802f038228d205ecaff0b2a04545d840bb873a2c1205bcaff000a06740cf80170762075205ac00508d206a414b40b382c62c1c4de80510a1228b40cd40b1960a02442f783a308ba0192057c37106e61a4c13d409b856207f4584407d85021512035c007019a01f201dc03b000d008e0118aba802f004400b806a8133026c04c403590ee00d2036c06d000d02ae0d28b00809301240034025804a001a001c39d00061b52054c6db000f001c00240a7853e04fa052ca31014319a404c85210137026c186409f9a6e2bfc00480b0809734dc57f80091ae20bba022c0450095026e00181de8093000c024403b800600ea021c003008500f6001803c8133000c108409780060d3a026c0030099024e00189e6811b000c3df408580061c0a041c00315f102060018a7e80f7000c14e40798006125a03ac003088501ce00183c280bb000c2f640598006174a024c63d075e0fdc067807280770ebc31e8461088e033c039403584922b6c57f400381062c0401a8a93101e20343118b01006a201c5498a870ffa2a541118083000a118402c8091160a01d402e800300761f2c1ba82f100920d144ec85790b0a06440df83a703b6266430a83af0efe11dc202890d045216c431c80d9098e127c12e896b15fe160c2eb405d810600d45498b01160e017457e8a57177a001402c807901162a1c3fe8223075e1dfc0d385b109a6076411c84c702b2135c5ee83ac80bb020c0028461006a016403a8b010ffa088c01f8215075e1dfc23b890d0b6218e406c805c80f3020c00284610b8605a203acb01101a203c04189ed12bd0176040807500920d1407080db098e15b45d640598106001458080350ffa024c2308059164e05a202cc035160e020c0028a9300b200ec5c38bbd00ba069c269405d96021ff411180930106001423082550b6205a202cc0350106001458087fd0446024c230804906ea0dbc26982550b6205a2024c16b00922a4c543834506922862024cb07160220344078a93150e020c52a844d0f1900d601a800915fd00d60418005160e00d45568b050746118452d8bab05d201e40498b0109122bec2fa857b009217c4110825505022bfc027803b0fde2f9c1a881e70746169439386eb0ab62ecc0ea86df18160e94042858300b1012642f8afc806b2bfc01a8afd0092020c58389c5154600140d78a57177a2b3c230805d045a1a2c04a405d88ee112201ac05d0106001401f8035044211841d78aff043a1dfc1d682cb0b620b7c06c80810dd601d202ec083000a00d423080e30b4100d602e8afd042a0ebc01a807b01062c1c4e2822101260014230808d00ba2bf410a83af006a01ec0418b07138a0884049800508c2170c2d9853304a209540b58287050222044048384811b02342d88639164e095413b816b11022bba046c083000a118457e8447019e033457f821d082a230c17f405d8106001458389c5075e0124551809300ba05ac593877e80bb020c58389c514ae0c6c5038590806b01ec0418b07138a0884049800508c20bc404683b50b6a0eec128816b057a135c4408afd0af22e1c2d283450dbe00d407e805d00e902360248b07138a2a8c30e807b011a0bc404180050bde16c423084470d921ce439a84d8811b0bc41108083160e2714049800508c2094412a816b057a135c4408afd0af22e1c10a85a501ae145c31c85db017e2eca03dc083160e27141108093000a118458285ef074602441ed8025012e0bdc57e857914aa0232024c083000a01245828091077a11842f783db01262a145488025012e2bf401f80790b561b7c07e807b01ee0ba458384470b92086403382f70fde02e4605857914aa20c204bcb0714ae088417b40938106001404982b115f9024e580809316020ad4262840c8127024c40784c50789024e0418be501062c0415a800509122bec2bd8a930ca617ac57f8249100e2c1c52b8bbd0129023e3f78a7a811b02442f782b10fde16940328097133e00fc0ec86df049a03f2032c06507b5020e003863d09850206110837506de01d203cc3b517dd01de57e885f0b0d01d626982b116c2251a039c63d0762) (ReplayFast.packedGroup 6 0x212021caff000200240028b07137a012c6b88b6b0e9e36bc570821506b211dc1d784cd1e32348c726805f0a3200fc15882011c6e34dc021801f0ebe022c03f804d05e2014c31c8ec9091232bc48186bf0e1e018c23b800508c2393402f8519007e38dc00481fb00b20d1430f81b9060e01b4797805480c70b9c14b82ff05c6187c744829b00b202e409d82d31e5e0784146404d800a0ebc021807f15fe00240458001042a11841588aef131a01340dc8259053618e407a404d800200142308aff00122634577804301161c9c158804d0012085423b829703622dd417f833b04b2223c1b0829b0b5e078457b404d9152056c0ea833b009a03d202cc639042a0ebc3dc804d0101015674480b880a703d4002404d842a18e42d783fa80872bfc0008b07137a01061ac8685001208540028461007e0ac407a80850c7203340208aef119e0a6c0e784c7052e16bc19d404186b21a1423b82f105ce0a5c17f8a5d02c6187c19081c48063021c110800388ee001423083b115fa00fc158835900060d5c52e81d9068a0d2417f857905e20a5c46e400395fa0194366829703c2078c506400180022bf400189d1026e04e42a14001960e000400189d1002e00c433285f105ae23143c88597000a2bfc00482b102b6089412b819d02fa2bfc40c84d305f20ebc23b834b014a279431981ff03e500c600188c50f22165c22d8aff000206745168031002e000c16b88c50f22282423b85e3076628b42cb8aff001200040ad819d044a0014158861502fa1ebc40c819b06961e740ec80d509ee09bc13381f3098e179c0fc4031810e20640cd835903b1000657f80030002001400dc72708e5000e029812103ca04b457f80091ae2012c69b8017000a2c1c78c80b1137a133452a88a1086639346d7800315fa34845fe85891d922ef4539801b1d1200c43a780a715c20134424806309e61c6c02c807102e6061c0208b07002e3cbc5a18055016d010602082490129010618a885702f6266c32780430b5a01044c787630ed501c60298063000a2bfc5838433137a29545de84f30e36126404a406380a6000c57e812d024222fc356404d9b5e35c401c88bf0d5900c63f38153068632c401889a10dc6177435187868037000c57e8053160e10cc060800507462e5c57f8afb0e3602442f78a5508ee03d41a5863300ee2bfc0048221000a05ac11c82a502360c5404c861f0492013c17c8a808007014c5838433137a079457f80050e4e006c2a98ec900c6241c02680031d110136583843300a62bfc0f280050006014c00b8b071b5e028c2198e4d00962bfc0048d71009a1d3c570884900520104096812114aa01c458e82010ed61c6c4de855314e6152c0588d3700f212240024079995e240c691807902e6061c4d08b071142129455f87870bb901e648186ad1a4501c6002848915f5000e30a834b08ee00241108727056216ac001888300f20754319811b1711015e74f8aab0e6d006e051800515fe00241588053002e2c1c4de8121025a006c45f8221165e1c7405e8afb07be0b0c02b807080372c1c2198daf137a39340258aff001206345708955013e0abc09f8b0714aa2ef400282b10402005c4508d711a6e088400d8b230ed6122457d8caf06b21854553871b120600d456e8d23062a1f3c10b40a395fe080402980171b5e048409680091ae234dc0268039003a22fc38e8cb1017d01360908d3716d6054c6588caf0e36028c026401b803613fa060c0530746048445f812d000a1c745cb8afa817f240c69187df098102f645f826704c21c741c740bb87fe13fa02ccd2115fa240c0188cb110be1b8c02c831481471d444d086e30bb902665ef8491148d01666908afd120632bc3a8805880a7014c5218a55160d014e57f800513da014c39383e5160d014e05d883713da028c5c286330c72165c460847703d22bfc00283b103aa0bfc30f811b0c2a088451d8b070f4217e40298b07178e005c2848a2d15fe1b7404388a1042e0fbc1f480ae80a7014c1f24063802e2c1c78c84cd0cc60c7404c852114623cbc5a180630125028e05d86330c7220dc2cb89ed11823b2451d88c7017a028c58384cd1e32005c2a084771b5e012c57f80091ae22dac3a78ae1014e001457e82b10402348c0f48e4d1a6e08841d884f303aa0bfc30f8951023632bc44189031d121afc3ff8849008601043c0876a817b230457e80bb170a20dc2cb89ed03d228ec02940a3802e00147978b430cca17c41d8809280a72c1c23b8aff0012005c0028221076218540ea87e105fe028c5da861f0812014c072819b15ba28b403140bb800a03d2058cb07137a005c51380b081731d945528849008502de0e389130cc902c655c8664814b0ebc03a40878442185421a408581ea2e1451b407195f611fc076828a80db17bc49940698dbe2cc403782ec80cf024423480fc80cb2bf40b18a6c8037088429d83ff1d1209b412d8b808017002469a800b018a006c07c8cb080b326842ee40399b0a1d22018c2cf1205005e00b8b06805b0dd459a402794ea0b6200bcb05002e0c2c0024025937a0f9a00bcb05004a105c74f8e8b1b5e2bfc0048d71009600c46908005019232bc10d829f0e9e2b8469b8903016217bc1d1845d17321df400e84e9064e3b2400b84cd1e5e2bf419b8e4d1092120c48383531e320292012c031000a))) (q (q (ReplayFast.packedGroup 5 0x11847648019002e39341ac80b90efa00744818d211a4600145de8839005a1f3c05981d8800b29540024015932a02e2008c007010900260048afe8017087c0058d70801f2bfc69b8201005500361d1800705322bfc580800d15f6023457f8b0114ea001c04885ef003211740088ba10d621abc0078877004600543888685160e26f401288f3008d00964de8afb0e2200fc0b2887715fe29d40a48a4914ae014452981c902d6065405a88e703ca22ac0614015811a2bf400a8027160d005657d800f15fa2324055400f94ea17bc1d18b07137a003c57e860d00e900460468b01000201140088afd000e2bec0488711042a00fc15885ab0bde0e8c22e800f10ee01a417183e11012103c2098007044201d431c82ac801f023457f8b0100020854003803f0562011404885ef00320e8c22e8221041e139c10c8281004601d430a8add0c7202bc027855b001d00460468337160d003601d8009000e02442f783a308c200640068025160d003657e85ab056200fc10a800d0022033c0d9819f00661954598806715f601943e3805b0c72121407887770e2207643fa856705d2119c056802f0442060c13e400d8012001c04885ef07461184158803f042a00c400a8227019a02240068b3104aa019c0568639090a03c4083862115f6092403785670306139c4b5805b129e16040f6403183aa071c3cb40218bde0f2a002c005007e15e40288b170689006e57f804f137a001423b8bdf06d22ff417f8afd0036056c0ce809a803f005c57089f311b2007c3318052803f08bc4ca82e480332bfc00c8afb000a032415c4019803e00642188afc803f021c57f4019960e001401f82b108c200dc57d801915fe021c0258021086200c200cc005000201141d78461121a033c0268e89045a11dc76480430a3236bc6b8803f056200dc65781c3019638dc08c875f003e006474f866f1e5e133457f8d37010e054c43b874f15c212a41938305100a200c78c8663014228c427089071c9a1f5c02b404395fe001400080450e4e013410082b1007e010c4de8a75147d010e744808710ee11dc1d7800508c200dc657875f1c9a3b24486822d008619bc2c982cd0dfe016c2b5870512d22584398806109b9010e71b81190a32195c6d780451ae2070c0658f2f137a133469b8a6102a6348c3a789031e322b8435f8042809b007c00c85ab0bde1564171809d0099014e04b8039111501361df806b03a9012e00b81b500960014158808b08c200fc43b86ff0c4208b45e886b1117e21dc2364021800a011415885f104420082025c005007e0ac4230803680871ffc05c403195fe010c0008b07137a00c40028223165e) (ReplayFast.packedGroup 4 0x1c2448caf038600246b880cb001636bc009818d15c20cb478c8b0700223a2428c8ec9002e34dc0a9803909d200147268003015200042668f2f1c6e005400f400395fe00141ac80130c2a004400e84410c6618e45c28221160e2c040248019000e020c0408001137a17c405780030c3e006c52b82ff03b22b6c04c86df02b20784343401d800e11840b4400595fe00140248337160d001657e8049160200640038461160e00144de851280272c1c0038b01009211840138011075e004c11080a900e611045838049002e244c5808019000226f457f87b7003a00441d78013044202a40398007045a01245808aff09da0a0c58389bd000218e406780cd0126179c00b891300f6118452b860d1416142442587c505e2037c06c834906e21ee4101807c803b010457e401380123c645838b010092001c2448caf038635c40658afb08c23b2400c8daf1e5e00042668aff1a6e38dc0a981190e9e2b84254801d00922c0457f8b07137a004411680070912118400c80170a82009419b8bd115fa0014009401d9d3e009c72683590efa00f400e89030862348a013caff137a006419b8a7515fa0014523402580922c0423b8007000238dc08c8daf001235c42448caf0386032c69b81530e9e2b842548aff160e26f42668f2f1e3200441168e890a32)) (q (ReplayFast.packedGroup 3 0x246b88007091232bc0e180cb1a6e054c3a78ae113e60ffc7648f2f1e320e8c51b8b07099a017c05d8663014228c4483802909f22ce44de8019012217bc23080230efa08b457f8221001601245808009000e122457d8003074628dc110800d1c9a000471b8daf1ae232bc0e180cb1a6e054c3a78ae113e61464002876507fe3b247978f19160e133400b805f0176198c0508a31120e120c11680910bde118401183c907da1f2c01a808f056a0c52005c3e105c61b7c2d58afd1a42295c4818bbd0ed62a9c276802103b100160038489195e34dc0a980091ae22bec6d78039086234dc0a98afd1a46003a001c0491602) (ReplayFast.packedGroup 1 0x600041d485ef0746001c51b8611075a02a4112805c8003000c00680491602000428c8e371c9a00143b280171b5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880040000000000440020000000000800100880a40004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880040000000000440020000000000800100880a40004a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880040000000000440020000000000800100880a40004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 74, 77, 79, 87, 91, 100, 115, 157, 170, 174, 218, 231, 235, 250] 0x4000880040000000000440020000000000800100880a40004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j2.mp hpred)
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
    exact (j10.mp hpred)
