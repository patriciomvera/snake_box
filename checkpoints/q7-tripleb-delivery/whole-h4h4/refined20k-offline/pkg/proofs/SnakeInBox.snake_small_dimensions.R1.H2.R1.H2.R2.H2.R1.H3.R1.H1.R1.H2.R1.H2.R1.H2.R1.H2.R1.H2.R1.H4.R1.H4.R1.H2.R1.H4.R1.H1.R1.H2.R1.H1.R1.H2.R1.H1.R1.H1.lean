import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x165ec4586)) (leaf 0x1822844f821)) (.fork (leaf 0x19e1bc2f84f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35462855)) (.fork (leaf 0xda1ac3282d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (leaf 0xfa1742a81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021f43d875) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e62dc598a3)) (.fork (leaf 0xee1642b847) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3446784f)) (.fork (leaf 0xea1b432845) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x153876)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xe616c2a853) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x108a0f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0xce19431823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15623445883) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b21e42c857) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac71863)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0xf21a433865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 51 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1706d929e)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0xe214427849) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043c841) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1a433847) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x188f0a2ac)) (leaf 0x1e22c456891)) (.fork (leaf 0x1aa15429815) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61dc39833) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3446684d)) (.fork (leaf 0x1ca1b432863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de39c53867)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61b43584b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10314b) (leaf 0x87)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14e8ec)) (leaf 0x16a2b4528a3)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1942682d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea2f45a835)) (.fork (leaf 0xee15c29817) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x116a2b)) (.fork (leaf 0xea1cc2a835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de37c6784f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12789e))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15587a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xe615c29843) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c428831) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a232462889)) (.fork (leaf 0xd619c31843) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2344580d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xf61742d84b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e43a869) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21a432849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2844f88f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x176ee62a2)) (leaf 0x1d22e454889)) (.fork (leaf 0x2a0340380600a213826010) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x10e1c5)) (.fork (leaf 0x1021842e859) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722dc5a899)) (.fork (leaf 0xb215c2a819) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b7)) (leaf 0x1762d459893)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1a432825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224447889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1742d855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 56 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x168eca592)) (leaf 0x1c62ac51883)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43282d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x2023045f8b1)) (.fork (leaf 0xc217c2d857) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d877) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae1642b817) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1d439855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ca1d432825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2644a893) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x154878)) (leaf 0x17a2b44682d)) (.fork (leaf 0xb615c29843) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021c437831) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1111c7)) (.fork (leaf 0xd619431823) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1101ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822e45a899)) (.fork (leaf 0xf21642a849) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea39462865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 52 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1736df2a0)) (leaf 0x1d22a453889)) (.fork (leaf 0xe214427811) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21dc39837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c66891)) (.fork (leaf 0xde19c31847) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x110197) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18c7112ae)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61ec39863) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca19431845) (leaf 0x12589a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e638c69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e636c69893)) (.fork (leaf 0xf61ac3184b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 55 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14f86e)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xe21442784d) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21bc35867) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043f871) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae15c23817) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d432855) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x185703604)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61d439863) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba344668c5)) (.fork (leaf 0x1c61cc33863) (leaf 0x124818))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x10f18d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c460881)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 60 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x152874)) (leaf 0x1762b45588b)) (.fork (leaf 0xe615c2a853) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19226444809) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21842c857) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c2344668c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17627c4d893) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2bf)) (leaf 0x1e62d459893)) (.fork (leaf 0xbe1642b847) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ca1d434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16224446889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239454869)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba35462895)) (.fork (leaf 0xe21b435865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4c821) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1686c929a)) (leaf 0x1c629c51883)) (.fork (leaf 0x19e1bc2780f) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x118a2f)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021f43d85d) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1ae1642b847) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be33c6388f)) (.fork (leaf 0xda19422825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17def42a6)) (leaf 0x1da2c4568ab)) (.fork (leaf 0xe615429843) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c437869) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe61ac32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x15623c45883) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21642a849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466851)) (.fork (leaf 0xd219c32829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 52 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 58 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1508f0)) (leaf 0x1622a453889)) (.fork (leaf 0xc214427811) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x20220438841) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1a433827) (leaf 0x128820))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1578fe)) (leaf 0x1e22c456831)) (.fork (leaf 0x1aa1742c855) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca1d432863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc69873)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61bc35863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x4f01e)) (.fork (leaf 0x1be27c4781f) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16c6d129c)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xa213c26849) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c631461883)) (.fork (leaf 0xfe17c2d857) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae15c29817) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d432835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x184f022aa)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xe616c29843) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61dc3a873) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b234464889)) (.fork (leaf 0xe619c31843) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023c4748d1)) (.fork (leaf 0x19a2b44680d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de39c71867)) (.fork (leaf 0x1021e42c839) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635469893)) (.fork (leaf 0xf21a432849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc60881)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 60 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1776e72a2)) (leaf 0x1762b4558a3)) (.fork (leaf 0xb615c2a853) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642b849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234467891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2bb)) (leaf 0x1762d459833)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de344678c7)) (.fork (leaf 0xea1a432845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a224447889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1822fc5b89f)) (.fork (leaf 0xba16c2681d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235462895)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f899) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 56 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1696cb594)) (leaf 0x15a2a4528a3)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x19222424809))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43284d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023045e8a1)) (.fork (leaf 0xc217c2d81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1101df)) (.fork (leaf 0xea1cc32835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19e31c4784f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1816fb2a8)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xb615c29813) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19231c62889)) (.fork (leaf 0xe619431823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4778ed)) (.fork (leaf 0x19a2444688b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021e43b859) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a433849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x10f19b) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 59 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x151872)) (leaf 0x1722a452889)) (.fork (leaf 0x1a214427811) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842f859) (leaf 0x121892))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822e45b8b5)) (.fork (leaf 0xb215c2a849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b3)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1b434865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11718f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0xc21742d81d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba35469855)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16f6d729e)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x1a21442784d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0x120810))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043e871) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d42a835) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd219c31827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1568fc)) (leaf 0x1822c456891)) (.fork (leaf 0xba15429845) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da374688cd)) (.fork (leaf 0xea1b432863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x19e2444788b) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf616c2984b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c638a7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43584b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x85)) (.fork (leaf 0x13e25c4781f) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a6ed2a4)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1a615c2a853) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6989b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619c32863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x11e23445883) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642b849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233464851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d88b) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1762dc59893)) (.fork (leaf 0xbe1642b817) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3446784f)) (.fork (leaf 0x1ca1a432845) (leaf 0x12681c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a228448889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfa1742a84d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x10817b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 57 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14d86a)) (leaf 0x1c22844f821)) (.fork (leaf 0x19e17c2780f) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x10d1bf)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021f43d86d) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e62dc59893)) (.fork (leaf 0xb215c23817) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d439865) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de37c678c7)) (.fork (leaf 0x1ca1d436865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16626c49883) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1538f6)) (leaf 0x1622b45588d)) (.fork (leaf 0xb615429813) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021c43786d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1c619c32863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x13623c45883) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642b819) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da39471865)) (.fork (leaf 0xee19c2b837) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e234466891)) (.fork (leaf 0xd219c32849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17627c4d81b) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x150870)) (leaf 0x15229c52889)) (.fork (leaf 0x1a214427849) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc2782f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x19a31461845)) (.fork (leaf 0x1be17c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x20220438861) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1a433827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15787e)) (leaf 0x1622b448831)) (.fork (leaf 0xba1642a845) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da374668c5)) (.fork (leaf 0xea19431825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e27c4780f) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf616c2581b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x4e01c)) (.fork (leaf 0x17e27c4781f) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16bed029c)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a631461883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea2d452835)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1181df)) (.fork (leaf 0xf21d432855) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be33c4784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1558fa)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xe615c29813) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31823) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b61742d84b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e434839) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21a432829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x176ee65ca)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x104151) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x10f1c5)) (.fork (leaf 0x1021842c851) (leaf 0xce595242))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3345686d)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b21642b855) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467891)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722844c889) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2b9)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be344678c7)) (.fork (leaf 0x1ca1b434865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224447889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xba16c2a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 56 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(bitC h 39 0 1 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1696cb29a)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15222414809))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b42682d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023045e8b9)) (.fork (leaf 0xc217c2d84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xbe15c29847) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca19422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1548f8)) (leaf 0x1da2b44682d)) (.fork (leaf 0xe616c2b853) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1151c7)) (.fork (leaf 0xe619431843) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1161ef)) (.fork (leaf 0x15a2444688b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf21642a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43b869) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 52 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x173ee02a0)) (leaf 0x1622a452889)) (.fork (leaf 0x1a21c42884f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23646b899)) (.fork (leaf 0x1de1bc35867) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ca354668c5)) (.fork (leaf 0x10aa13) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e23b4668ad)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce19c31847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722644b889) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18ff1862e)) (leaf 0x16e2d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61ec39853) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca19431825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e636c69853)) (.fork (leaf 0x1d61ec35863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14f8ee)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xa213c26811) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19a324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2022043e879) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1d432835) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15687c)) (leaf 0x1622b454831)) (.fork (leaf 0x109153) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da344668c5)) (.fork (leaf 0xe61ac31843) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2444788b) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e635469893)) (.fork (leaf 0x1d61b435863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(bitC h 40 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1528f4)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xae15429813) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c32863) (leaf 0x122894))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1922a444809) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822e45b839)) (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e2344668c9)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x129822))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e4748d9)) (.fork (leaf 0x1b627c4d893) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x63e)) (leaf 0x1762dc598a3)) (.fork (leaf 0xee17c2c857) (leaf 0x20238440861))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3446788f)) (.fork (leaf 0xd219422825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a224446889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc21742a81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x104a07) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21b43582d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f891) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(finish h)⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x168eca29a)) (leaf 0x1662ac51883)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12222408809))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43284d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045f8bd)) (.fork (leaf 0x10915d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1d638c5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e62ec59893)) (.fork (leaf 0xee1642b817) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d439865) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca1b432845) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e6f52a6)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xe615429813) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c437851) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xd619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10d1ef)) (.fork (leaf 0x15626c45883) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21642a819) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233448851)) (.fork (leaf 0x1d21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 52 6 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 58 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x172ede2a0)) (leaf 0x1722a453889)) (.fork (leaf 0x1a21842884f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac3384f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1bc33863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18bf102ae)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215422815) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xca18c22825) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e638c698b3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b616c2581b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x5602c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 55 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16ced229c)) (leaf 0x16a2b4548a5)) (.fork (leaf 0xc21442784d) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee37c6b857)) (.fork (leaf 0x10a16d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2022043f879) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21d42a835) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1857032aa)) (leaf 0x1822c4568a9)) (.fork (leaf 0xe616c29813) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b617c2d853) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ce38c63867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635469853)) (.fork (leaf 0xf21a432829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f460881)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 60 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1776e75cc)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xae15429843) (leaf 0xda19416825))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b23544c859)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ce324638c3)) (.fork (leaf 0x10218428821) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15226444809) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c48851)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x112a23)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2bd)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xb215c29817) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233c6384f)) (.fork (leaf 0xea1a432825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14224446889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d239464869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f899) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 56 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14e86c)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc217c2b84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea2e45a835)) (.fork (leaf 0xae14c23817) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1121df)) (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de37c6788f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a25449815) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x181efc2a8)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1a616c2b853) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c434831) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac33863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b61742d853) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e43b839) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469893)) (.fork (leaf 0xf21a433829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4d897) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 59 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1518f2)) (leaf 0x1722c454889)) (.fork (leaf 0xc214426849) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc3582f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1021842f851) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc39867) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2b5)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1a432845) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x12223c46889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x10e1bd)) (.fork (leaf 0xba16c2a84d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(start h 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16fed829e)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xc214427849) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3384f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043c871) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1942a835) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1bc34867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1887092ac)) (leaf 0x1822c456831)) (.fork (leaf 0x1aa1742a853) (leaf 0x20230440841))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba3446688d)) (.fork (leaf 0xda19431845) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b616c2984b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0x7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17aeee2a4)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xb615429843) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6985b)) (.fork (leaf 0x10716f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae33c638c3)) (.fork (leaf 0xce19431843) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13623445883) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642b819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c234466891)) (.fork (leaf 0xe21a433865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10ea1b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1ae17c2c857) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3446788f)) (.fork (leaf 0x1ca1a432825) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a22c448889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xba1542681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x10a17b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea35462895)) (.fork (leaf 0xda1ac3284d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x11620c05803)) (.fork (leaf 0x14227c48821) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 57 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22a465188a0881f29f45274405934a269c5fe4401972e2e845fe43f78b2631942ca43ed834218a411843eb8b6e31ac2dc43e993be29d452a43e797d621fc5d3889e87cb279c10143e3881e2fb21e5c87f17e10eee12586d687730d4c18e43b7923e259a1dac3c5077e07ca1d9c58f0b2e03a42e1820487632fa40d0862904e10ebe10b88771022202a1d6c1a10b610eae5c28b6c8753085c408883710150e4e12a831c86e70dcc4874391896212b4102438f96860dde1148be886eb2dfc5988bc886e72324463836686e32664655899c86df2e145c4846a86db2dc45f8436997c6026c194811286cf26a44d1820886cb051c0a4820486c7266c5f6435f888610fc0f9435d811e043a1a7c415083608121a3d06b20f509fe13f8ede867709fc76e433584fe3b6a197c27f1db104be0978df2865704bc6f84323825e37ba190c12f1bd90c3e0978dea84a7094c6f2430584a6378a181c2531bc10bfe1298dde85f7094c6ee425b84b6371a177c25b1b890bae12d8dc285d3096c6e042df84b636fa16cc27b1ac50b3613d8d60858f09ec6af42bd84f6357215bc17f1a8109ce1398d30856b09cc697427584ea348a142c2751a410986689828504c23412155c2851a010aa65ee892e854f2f843d3429997ca02cc14bc52102710a564ef8a7514950a4e3e088da852311340f9428f97da189c146c3a5080d02f605e81f2851704f45f2427f9da6000476a4277915a22bc45888b3041226fc4e18bfc84e308945f4426d97ca04e4018813e84cb2cf45f4805b17d902de3d280b717d5096e6dd82171b79094e6ec8ddb0347068c5f442519b9230e46e5424f9bea37dc0c8c1d717d104be6f3821b1bd1047e6c7811f1b21002e0058da11b1e36440c8800b04ce09ec6d0812f1aa6358c6ba800b1b4635fc6c441919ace30bc6b4412f9b22363c6a48c251a95002e145812f04f635941338d5704ee351c1398d3703220944129825b04ca093c005907920ee331a005c00b19a9093e1278ce284cb09b4676425b84ca33ea129c25b1a1509461288d1a832309c4694412f84f6099c0bf827304ea35e46bd8d671ad2358c6a98d551a92352c6a18d311a4604bc13082531a06341467f8cf3032233c2097cd131a1a343c097827e851735fc6c64285850a33bc1078cf0850b094c679427f8fa62f9213dcd590432356a133c17f04ee35120bfc27b04fe099c13082531a2a345c6878d031a0a33fc679817f19e109fe13a8d2484f709cc699427784ee09d41388d2684ef09cc69a42759a3a000c68f42739a560854696427184a2099c68c425184b60944684425b84ca096c67c426584da0994675426d84da09c483b9075198909c60058cd284db093c670426784a20984683425184b6094467b425b84ca096c674426584ca099c83a90731985099e0058cd084cb093c66f426184a2094c67a425184b60944673425b84b609848399071198109860058cce84b7093c66e425384a23394129825b20de41b465e425b8016332a129c24f19b10946128825320e241bc65f425380163332128ccdb049f2f7c66b400b97b63322004c0091912002a126c009190e002a125c009190a002a122c0091906002a110c00918f6002a003c00918be002a002c005181a001a10dc0051816001a10cc0051812001a001c005180e001a000c001180a000a10bc0011806000a10ac0011802000a107c00117fe000a104cbe117ba2fe2102cbdf17b62fda101cbdd17c22fd20f9cbdb17be2fca0f5cbcd001507a65e3800a83cb2f1400541e39772002a0f0cb4d0015077e54d800a83b72a5400541b792a2001a0dac94d000d06ce48880028363243400541af8f66001a0d6c7ab000d06ae3c2800283531df400341a78eea001a0d2c7450005064e3a0800283231cfc001417f8e7a000a0bdc0070e7600120bcc0070e7200120bbc0070e6a00120bac0070e6600120b9c0030e6200020b8c0030e5a00020b7c0030e5600020b6c0030e5200020b5c0030e4e00020b4c0090e2e002a0b3c70d00110596384800882af1c0400441558daa00220a9c64b00110546297800882670eec002413187720012096c3b7000904ae1da800482530ecc002412787620012091c3af000904761d6800482170eac002410987520012083c377000104161ba800082070dcc000410186de000207fc36d000103f61b3800881f306dc00240f3836a0012075c1b3000903a60d88004819706bc00240c9835a0012063c1ab000903160d480048187069c00240c1834a001205fc17b000102f60bc8000817705d400040b982e60002051c171000102860b78000813f05a4000409781960012042c0c90009020e063800481030314002407f8186001203ec0c1000901ee05f800480f302f4002407781760012039c0b9000901c6042800080df020c000406d80fe0002035c07d000101a603c800080cf01dc000406580e60012031c07100090186037800480a701ac002404f80d20012023c0670009011603280048063018c002402f80c20012016c031000100ae0168000805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x49c09885928373086c2e28197046606240dc40cd84320332333c8a717d519964518bea8cc722945f5466191422faa32fc007121d11ae2358bee8cbb000448c465b932e2fb232cc24d0e0d044e0898be286f300041bc42a7816a0a9a32bc0030f010dc61b88bec8cab267c5f64653933a2fb2328c99917d914e610b817c88d311a45f7446d88da2fba237c46f17dd11ce2398bee8443088429c447188e22fba327c215010d04360868be2822f045c5f1410f821e2f8a088c11117c5045608a8be28067083c019422b84562fa21dec0050779193610d81b88c9709143294227844e2fa203ac00300e9192610b880a857f0afc5f542bb85762faa1b5c00706d50b061608bea881310245f64647849a2f22208c41117d9101e2038bec8c8b2dc45f8464380122f4a320cb6b17e118fe5b98bf08c7b2dbc5f8463b96da2fc209dc13b17c904e609c8be48c671fb45f2462d842a1e1a315c7f117c918963f38be48c471fbc5f246058fd22f922e6c7eb17c91726004871485d717242e68bfa84eb2fac457841681af0bac06b8daf1b62369c6d28d7f17c6053c5f28d8f1b2a360c13a82c79ace1f146b440d7858e363c3028be31afe360c13a8d6701ae35a230fc3d307b207ca30dcbf1174e21fc28e46198d86068412d461797d20654119822e8c2b2f941ad80550271184e21a839108e918362a481f28c170024376871487db019402383ec827f04fc5f245858b0a3442163c2c71b311116222903e8c0f111481e4605858e366a2a6c54d1a7908a61148d4c8bf72fac059835b057117d61508c3b054910767a1841d1e8917ce10a84430449179673e88b51cfd178e73e88bb1cfd176675c82cd1d6d175e7458e8d1cfa39fc7388c5b1cd117467a189ab1e89171e44f8bea8b5b2f8c0878c29021916ae1d285ba8b4f06842dc45a597d60b0415c85b900f207a202ec05d0ec62f922d1c4f30a060f94526422d845a2fa22d0cb7f16f22ff22cfcb8517122fbc1c5858e8b172fc42178bfd16f22dba286c38b0d3e163a206cbe3022e304408943598e9e259a1a8c837107a080a166c35106b22fac47f8be4856f0cb418a427b881a2fb2133c83f1082080a12dc6370a19094e107874884a302fc08381f282ff2fac40f88af1145050e4ea89d1040504be5f2828b1846050a08fc4af09562fea08dcf43085a3d1207aca4f195a292a005c2510b1604bc12982731bae096c16682b7001605fc133827b1b6e36946dc8d671afe046c6b38da51a7203d45f1411b9a82355408f8d691ace369c6d28d491a96046c3e78be4823f358c6a88d611aee362408f8d9c856f0adc6b88d7f1b0d0b366bf82cd1b12367c0058db88b17093c70042519c2a384c2c582511c09162e1398dd3060a0cac177c24f1bfd09ce177858b058e367c13982cd1b15162e6da82c71b32363c6c88db31b4e30cc6d242c784e635fc6c3427584c235b2139c261056e35ca130c2c70b16167c13982750b0a09822cfc54d1a7d162e1148d4e8b0b162c2c28be51a1a1d8c687458b97da2fa4687805f1a191616686805d1a1d156e76280071d8d156677f80051e01155e2ab8be51f6a149c7d945579f6611647da4555a01e2ca48084445888a2fc22a7d05b049a417216cd06300124192166c2b71aee0b6411482671aa50ade166854f0a9a0ada2a7c2291aa1153669c8be3013a34ea2a5cef3074e3bc215cc2b917d5151629d83b28a872fa43148537072214f60cb8233045914de5f48237009a0dda29acbf1083214ce1f28b6a8453352405a8d4a844b024404340c397d2089406182288a63151c1c185988a5f2fc45c1886d16e114b61cf83d306f106d64b4896f0ea606d4104452b916222bc1b3452997d6135c291c0ab040914765f88b6b195e2dc2148c44905210b0e1618bea8a332fc45d28b6a823b127408e84a28a1b0e942d8450780ae101a282c25704b207ca27ec187046607f227cc259010d017602e8be889eb18042a3858e89e314fc2c881e98b86171410241b183be06c40f48bfc89df036406e81f289d317ec3018bfa89c72fb42068411182e11645f244e1937a271c10444db97de24ac52e89d31702280c5f744d785720afc06284cb85960812263c09b021d13065198a37041112e658f8b0a853f0a7c60d82a2896706241fb44a9873a170c24cc5bb187e16d222ec9e90f8e292a085cbe917da1174318844b080e089408580c304090f964f483e4892f279c5264445a07240ec2228b8717dd1256491869f08d506ce4ba81b312d5124e61e822a806b00d45f1440b88162fb2248ce311c8d123673e82cf1cfd122e3cc88a4891332343f8414182822f92217cb99085d121e5f4822f187e0dda241cbe506a6050a240c83508ff204c405447ba0460914812447998aa0c5223bcf8509663e1a232cbe506b6050a05bc14317c902d605a80b717c9118e7b08f7088c33efc1108fc088b7411422d413d97ca0d4c09e445f91522faa22ecbed0c62102a125c24b209d116e125904c88a311445f744599512148c5f64457973e2e545fe4313862e31441894455973e23ec5e9445397d208bc61f837688a311bc632847088972fa43188376888f3fd42e38ff6888b40e4350903a84974124125904a8883279c48d89188873221c442820283c72fac20b889f03c610be5d18bfc8833220c4408202845f08bc5f4441797d6) (ReplayFast.packedGroup 6 0x1ebe02187488f5b2c9c58547ab874616c23d4c91f0cb91e9e31c8be88f4b0f5c1e881f284d709a413581f28f47097412f81f28f43029c066479f865a06f418b47739fce111c3668fed1ff61dca3cdcee1071a3b8a3cac38303e51e4e7d387011f511e46770892d1dc51dc62e087708f1f0cc41928bfa8f1720343244781915a1e023c3cc8b12d91d665f588af0eb1058e01e820482bb369c6d2815d02c608123c2c64904051e0e1d184988b930d5431a85c88f0322cc5fe477f9efa3e3a044c0890c9d1df67c78f9e8ef701643924779925225aa3bbc35116151dd680c863920351dce341855704961a14177845b06551dc62df8bfa8edf22c4104476d86aa2fea3b5ce5b1ce11da64b48ca512d51d9e2df86210b7117ee5f586c3034217ea398c73117d5036e06d80df03e51d8e470873d11b51d6e36286408eb3207c3334757816a02bc3124755966e1d4658c8b128e9b2f8c01e816302211d260fc8c3703fd1d1e5f78389095a11ca3a2c0b5024a18923a1cbeb059206543954741838e07ca24ac49517dd1cfe1a5831e8e7b20e441a82028e771d3c12947398a8214fc0f94737806e131a27cc44d01b613e239ac20906ce24ec32a473391c220ec46d47318f3222c4364c45f1932198a350c6a10c79090e3648640847b08f412183908e5f09a40be467d8f2a19f2396cb830c751cae5f582c1184e0b0a249cbe909260dda394c6a10c7518362a3860c898f2f8c19c84c68e4f2fbc38c870f012a1142286c18d0c220e2c2868c7d0b190dfe1bf83788e4b00dc06f81bf00651c8e1d183788e4306240fe471f88a21c640fe471d91ee2faa38dc38306f11c66119823707211c5e0cd85388e2b18440c6871383ea310c0fb471183fe1c3e119823704091c3604d846a8e1720ec5938b0a8e130d2c19681bd063d13e6058808d09f11c1e5f88b810c751c1601c81d900651c0e3dc862c8e03140c5358bee8dff0f6c1ee81f28dfb2f8c0218a6514ba043c37dc09b17dd0dd62e086ab0b750936531824d11d60dd237ccbe3022e307408846f597c60574379c09502250cbe7e78fab065d1bc67c48f988dd73d9c7bd46e99ece3dda373cf471eb51b9678e8f3285ff3c7479c42b5856a0bfa36ece831d2d1b6e7418e9c8db3155473646d79cae39b236ace571ce50c3e1878e46849f093c71146d39c12388a2ecc24f1c3916167048e1c8ab715642ec8e848ab315542c28e6e8aab15542ad8e588aab0c3c2ac8e48861f0bec1878e3285f7093c17d8e1e849f0b7c1278e0a8a9f0dcc5454087842a0364047826b010d120610b8885090111ee482876c88672f043d442858df610ca130c2611b2a0a142aa8dac85bf098416f854f1b2d111623d84448d0f11ec34346838d061a1a368cff120011b3e7f98ffe8d9b3fc47ff46cb9faa3f9235fcfd51fc51aee7d1833a8d733e047ca46b79f063e4a35acf811f251ace7b08f728d633cfc7a946af9e823d4a354cf411ea91a9e1918f2884ff3a8c13f46a59d4a09fa34bce7b1d1d1a4673c8e8e8d1f39ec748468d9c9e398a005c00b1c7d1a2e0058e3c84c31a2c1308d6e8d1735ac6c242d9a0a60b62195d05105b10c16829905685df414482b40d781ae389a155c0d71c49002e06b800b1c5109ce1558e0c81af1a2c177832b060a035c1398dd48d170aac70846898556383a16cd05505b1092e823824a888b40dc2224687a06a1112303d0330c0d1a16818860688f7403423d4683a01611ea2a6d0090a99155e803854c8a9740142a5433b9f620cea19acfaf066911867d684610aae3ee2230c4611f890c8e777832286433bb419043039dd60c0a17fcee705fd09fe75a827e85d33acc17442bd9d620af215acead0569176673585859caa156e72285599c5e0c3e70d82fb849e381a16fcdab0509093e2aa824f061e0bec6e68da905bd093e1278df88aab364c2a7cd6b1b0108a667f8228868f33f411442d9868e0b642a7906085b30b648344347868e15542a7905e8aab0b64833447b88f640842aa901688f711ec815454d8a9a407c2aa90148a9b11ec814454b8a9640742aa90128a9711ec813433b8676155c7de433b88c23f2219ac3350aae3eea19ac4611f8d0cbe19785571f6d0cbe2308fc286470c8c197854b1df90cbe2ac8f0a86473c3478b432186420c8c2a58efa8647156478443219e1a3c52181c3030642152c77c43218ab23c1a181cf0d1e250bfe17f83030a963bda181c5591e090bfe7868f1084ff09fc17f85d91d850bfe2ad8ed085d30cec17485d91d810ba62ad8ece857b0cd415e85d91d7d0af62ad8ecc856b0cbc15a85d91d790ad62ad8eca85570aac19180d71ba20c0a155c24f1bf90a16142832105fe0ba46e74285849e37ea114c2bd0452153415a828505561612293c04317c5116640a88770c910dce22c852717c9001e00388dd06e5135e26b8bea82fb085c0e8819b02f91a06193818d054519fe0008941123119f610a878b0f0d19ee10a808d010d14b6000852c8cf3085c2a0818302f919de10a80cf015a021a2cfcb830b3d11fe10b847e89f3085427c44b38b8a12ca33ac215011e10ec0434455842e073c0ce817c88830004220400980121152339c329072519c62518c6b094908960728215015e10ec12f82248cdf01dc04284a08cdb129c61184a08cd7293464b8a5486330c5462383188cd3))) (q (ReplayFast.packedGroup 6 0x27744f082028bc739f473f85e3118a2ff22a2c69f07121512175c14b029a0bac1b249af8f8226b2405c5fd1015175e74685d71cce39c24d6c9df14f2292a205cbed04f6319c20549a7873e10dc38d48b993a622e24d2c1f309de00ca4d1c0e5133926861888e92933f0cb40fc46fb97c6297437d499d815e193a4cdc0cf01a207ca4cccb8512bd265e4858fde931f18c4138464791c62cb432344db8136136a4c6c6290b61262e31485b893131f243e38202930b2fbc1c48970930704e4614813a92ef299452e846e92e7128c63384a092e32fbc2398c1d08d925961c4820492bf2fbc27f809b08dd255e5328a4c82172fa40858bed17d20144318840b00ca112a04ec09d17c524f649e8be892ab06742d84953830a0a724a1c9430cb925465f4822b182a08b24a7c3390539042e02d810a929b2c9c58a494b964e259a4a4c053005e08aa4a3ca6514ba11aa4a2c2cd0ccd24f6026893586b609c23e5c7c10f962f8a220c935088109b63e483e4823b24c4136811d040924e65f685d11e9524de5d3864092632f940a380a9027d24be087807d022124b621a80e10a26213a494c38b06dd249e0fb80c903f124965f285cd1922188a065c29d01960a82491c14b029a2fea490c43707460dfa48ec1330409017e058867480bb017c02e8bec91273f9c366868304963fb47fd85570d0a116c449491b8b860e1c2c64919810601f414d41c9839207da48bcbf1174e2daa281c4f30a06295216fc26105be214c6c749158f7a20e43cdc7610e7511a65f7879b08d1244e5f7809b119e1a7c3cdcc7308d51e4e53e87c1149513365328373099a29523bacbe9032e08cc115477384360822139c79b1c322fa470287e304e6388471a46bb8eea1dca344c7930d750cbe7e68793065d152e3ba854a88c31e4c230455b8f361a2215ac79105690c0e3c8830284531e6c114855b1d390c863c883208d4f1e4435342ab8f360aaa488c79b04e5093e114879b049d035e3cd80d68db31e6c11486d88ab31e6c11485588bb308a43cd85d8921f08a43cd855b1d2d0c3e3cd8229061d0bee3cd822905f50b7e3cd822905bd09863cd822904c115563cd82290aaa39ca346c00b0d191a0e3ba8682888b1dd422246878eea1a1a2a6c7750a99155e3ba85568d973f3436546bf9f9a1afa19ac79306690cee3c98fa5067524367e68fd092173f347e9438d925a0e345f7490997c6052401e8116833f067c29c49078f7627a45254905839e074c0f9490383420b0218dc31b18620c72480c48d1d1523fe58b8b1d17f923be19681cb03ed045608a8c0f022523b64ec89db040523ae5f280d5027d23a609482048e2b010419c871491cb2fbc21a839108a112fe73e82e71cfd12de25b84bf17f50f1e1e383cd03e5233e5f7809b0d3e11a2466cbf110fe2ea432048c98eb61b0c43f8bea918f0ca418c48c397de13cc228452b97de3d9423b852a91832fac36181a1057522f6114879b1c320c3a45dca7514ad22e652e8a4c916f2f8c0888c1b022922ce04982cb054922a60c688a891632f8c02084ff098d22ae5f4834b034208b23e6c69f0f9922a60208611040109be436887317d609bc1a5831c914f092c342845b112522963308c9d0b8d228e1338b088eef2c9c3bb48a19162227e3cc8664913b144c21a849c912b0dcc53e84068d172c7c589400b8f361a2c0058e170fc5002e155800a8f3737240c78dca8eeb1dd45f4422984522f8a3c8c7910f362fba3c9c79317c5224e82c82d89123034c1a9879e80e701dc0398112911b074c19688490f3d22260e586270bed22165f180dd065a00dc087487d874a21ee31385b090f300dc3008875831a07da025c1c9106500d60258035006518e631c86291619219627d850117f5075e0ea81d716151c86119872089d71424275486194ca13cc335485f97c61cdc3d1485d8fce1d1c102485b974e2dd242cc37314f2129a42bc6390c522c4a42ac39d095a19b2429cda7029e3692428c05500b22f9453e8bec909f13cc27540e381c60384526484d8f761efc1014849906600dc1088748908b080c41083a89087015c419c037006520c65f88ba90c7920be5d486c5094d20b601a8049006520ae31485f69053088c10f85b88faf2c7c3eb482783aa0d4c1894825965225a2411cbed17d20684329865500ba18e41384819870620620dbc969036e259a40fcbe900b22fa431b81a103a609c240cc3a106f100ee01d8032902f07a41f54089814a02223bcc3670ef20822409c5b10b720e740798204901b0d9c104892912dd1e1e3c3896e8847108c102480b8bf22fea404c4471ff51f3604d87cc900f3fa47fc42499c5609247164805832e17141f545bd8ee21aac2de47fb8ee20eee34983ba8fef1a6432c452b9ed23de47c5448b97d60d9c295848a84c335fc13047f58afe16e23f9c0950e1d1fc6021810e868f0f341e387a284530d1c02182288fdf3c8479b47ed9c56216c71647eb837a1f7a027c113021e19bc02782048fd3044c027810e8fcf2fbc04a84b108a11f8e715823b1c59130e7c284c31f0d1f7e102870f007a1d223eec5b518d216e23ecc1f30202163a3ebcb290f611f5604982dd0be91f4e362863c8f9f394c72d47cd831a0a723e5c14917c91ede1a983168f170d443c547b598d616da3d9ce7d118639fa260cf8509823e1a3d8c18d0b29) (q (ReplayFast.packedGroup 6 0x390a480cbeb1cd239d448045938b2e30ec2c94af580c208123a0c9971fd900fe27f803e839b07343a046dd8dba0ad2043c0b10876021a01fc03f07dd2bce374832e95e3129461384a694670e2c2c648c5831a0ce4459480389fe28ca32ecda71b4a200c4008bfc85f703bc5f28d9110a60bea16fc203118a19720bec18502f90b0e26582c2858f0b7c077cd671ad20b1c0778be4954f39747388aa6953f02cc54f4aef91523cea3d8c6010f611cfe0ea873e95db20fc3244a3397de0e2c48941c9806e07223b9c4bd14661dca4b6c043008225b21d9c20507120eca574cbe302922b0a4b2c96507222ba41024aeb896202a43384ae983d20ef2328c3730ca12b9e15e8e871d352b9621b81f295bf03ac10240bb81760ae256ec84d13e52b6624e8c73093d0e4e19383928a4f149c4b64acf959e190256bc39110aa128c56ac0a904092b4e12a831a94f7060c2c7408188d6020423942bd94f60af215aca7b05690ba653d82e88d4b29ec352427f94f609fa568c69f031a163463e858e959f327c31f4acd83e6060c56647738ee60812566c73903d20fda1bcc39506f12b2e59e8b12958b18342ff85f6913703845f148999132226c31947f388e611bc1c287f295872f8c01e86f893af10f44eb8bee80df0dcc42c8abf139901ae035806f09392b0602e8270957f129c03d849c957b1b143224abb864e1cfa55cc3e5042e20621d5cbf113a60eaa55bc18d064e1e8c048829c956b2fc44ef86409567062c2e285948f9f3a2c2eb85e50f9d2ac65f2805b025d2abe18b847912892ab634f829c95571a8c5c1829c955338ac4318e2c954f123474348e794ba295208dcf431e8a046c21148df91be239c5fe4aa5800a082215fcbeb069a0afc06282b8954721ec31380c7818e16ea550c0e90b2d27de04989f6953f0d3415c44d7814e135a54ec1a1131928160538a04953729743354a9983461e1254bcf4309c23d1254acbed0c6e016c2034a9197c60ca45f1814714052a2e5458648951f20843244a8d96522c2a42dc86d10b52a2e0d1882117d218dc2d84a8997e228a43204a858d461912541c0b30a2e1272540cbf1048d29ee754833f1d4d035e06b8e191c4129de7ac8f57087a275c5f74a738d462e042374a6d8ff21ffc1044a6b8d461912534c09b06720a74533cc4f053525be021833903fd1bf64b586fd12dd255e27989568e3b0b3418f831304aa1c72530c133025611c21aecbe303e6036c1ae4397872e0de23c6c1cd0f19297e5f184ff008216b23dec7b90f7a080a528c239046a2fea523cb1319362c2251dc6f703aa0c7a51cc25b0c6e0e9463e85b2946b00c4030822694630384196847988f20c5a321cbaf0c8528be19387a30629050e48f81430cb928b63e283e514951cfe12a873e9457026c14e4a29887a274c5f74a078652038418a49c78546307c152424793a61a5a11fc23f048e0e424d3c6a30f21266673e82e31cfd257e5f78471183e11ca34ec69d0cb124861b98a79072219c234bcb810f211a3e34b868f1cfa39fc73a8e6918b6399a486c43d086a292a485ca5d13a6295a3c8cbf10c76328c31f46cb830a115235fc1a9034e188a344c6890d950cee19d86ca86070cec35f42bd857a0c0a155c2ab1c71035e06b8e3a8d97242c365446192163f82191c4611f123e72190c3210f220c8c795490386423c9a454c3211e491186230890c866b3e8419a47c581de1f145f2433f867e2f8a3e1c0ef0f862f9239ac73517d922862b68571138d1e8601087a090e32fc413189369033187c0f9860d134d10fe37b832901c2075439f43d187a210fc40c470d97de1a7c386486b8d46257a421c6a313311b1e5d48beb0d8e240a414c8a117d51ed619c88a88f1b03444214223843e088c3da8828892b247c24a470390e21e34381470597e22e045b643cf879e1c1238dc53f07461c6a422cbe309e60da23cbc17310891e2602a8a0687930f242a889208a5b151c21b83830a59012e06e804a8c5b21ac3c487970c59289e31783550c1521be4378811106a1922154c38d05511b4e2ad86d28de71bcc5f14a2597ca029c09f48a5914a2faa511cba50c7d04ee5f28141185a04ea510cb850c79287e5d4863c943b15442a981f2943721cc31d4a1986f207ca50bcb8117e128567cf83349427074c508c0590065283e0708118941b2f8c070811290d32114101448397ca015424140f181e2193a422c17102da21a44224a0b97ca04fc60a814094131a2435f4a0781a206fc419405d80ba2fa2502cbe5027e305c05b4a0397c6024c20649ff9f1627f64868f9b08c127ee5f2805b02790a860408097054127e603e80830541135e010801917d60d3426b49f78042007c00c84cb0f4127d6010801f02ba2f8a4f9ca7d14951df67be877d066927c62e88bec8de33d0c6388f44885726ac2158bec865f1bc419749ef97ca148402d814093d7016c5f4498f97d207544c749e197ca29f431249dd907e2c224eacb29162527460ff8c1303f9045608a8be2939f1dc40ad816103d127360968204938f07a44e2c29d00fe0a8a4e1cbeb1cce17947388e86937f18a42db8c6b131526f607886fe85bf2f8c6bf82de8a7b14f45f449b7810a19c24daca7d17c926ce01e823704011e861b287a089970b2426541238b62048c2dc40df97c613cc5f180df0e6d26c607088c6918b) (ReplayFast.packedGroup 6 0x300679d8bff9e9e2d125edcbdb1ed12ade78c8ab6978b02bc0a046d59ca6396c36a8bc497f301340f44a198f1228625fbc3a709312ade17f8baf168e174479786e4856b394c2ac86dd16660ad23f9cba916e91b2e5f784ff0fe51ace00a800d156d050e0b981428d4b150412e86ca86431a94190427f84fe0c82353c6a50d4d0c1613f86a68497092c18242ef84960bba078c0f10d652fd60788f6e968b03c47b642ab85562d1206bc0d716890ba675082e8927738dc49d406f94f201ba073c0e717c92f8659e87b8848f091c5f847a1803e1e822a2c021003a1512596c53b03821804415443f84aa10fa1e8c53f07a11ea64ec87a88e3710dc38d476580ba2f843b242bd857a2cb2099c097026522ee52e88ba86932f94491834917f523ae5f2892311d519de0468676979f369c6d28bcf02b90a2e1b2828a957706f455d490f837e06ec0f942b5921e0ad25e8c86711b50b0615c807905812a9e74386da857b2f44553422984520af2569c32715a52fce53c8b5c97cf124436a4bdf94ba29525eecae9072107ee0fe8c0f03f509ce139893a968f3d345a346bb932e1aea5edcf21178d2f465e88e8697732ee42534bd9865a06f41e3c4a90fbd00ee1e3803a97af025c24f4a6f8b2e30dc2c84a5994b229bc52a4bd586a60c7a38bc1bb0e2d1c0e3ce870297a718ec5c28bf082ff32440bf4b9d973a2f925e8c5e51cd12676047899c979f00145364bcd93062f925afcb5f17c9260e059835b13052d8e11a8b62979711847f64b93874e2b6249cce0517d238643f18b928de32d1c37889389793038415b459b806e2f8a1c9c3930b362fac5f4863717da2f2c6278b6517ca02cc5e44bcb87262fa42cd863717da17ec5b28be497930d6c4604bc79e6e2eba1c9c3930f4e2c221c9c59b17d62be41938bf10726095418d834b17d12c765788abf16390e4e54d8b9b17ca0d341c94bc5965a12347434bc394a21d225a7cb4f17c92f063d3868a9713297452647738a2e2e222cdc7a70b3606343b94bbf94fa213448541f7808207da2cdc59b0f4e1a2a2cdc18d0b35269e0af89ce8ee7269c3b9459b8f4e0a242cd4bbd9d3e0ba25ddc25d0f460a4439144b7896e127a5dccabf176f01944e64bb59c6a24ea5d9c7a30301166e2cd87910d46163234bcbf10d2d2ec605582c4975f3d2c5a34bad8082267a5d5c09305352e761ad829897371f1445c4b9797ca1f7c1b283ce972716142484b9180f2025c4b94b8d94ba19aa5c5c0430082259a20ac41507792e26057849c970f313c15d4a37892239723b9c68b16262ca42c746d789221b5a303c43509470e4425144c39f0a3e1c261877288b7181c22d4773946e1dca5bdcf4b168e3da25bbc45716e92dce18d82630a392dc604284a4965b397473389c31ce22cb2291cf7913fd128e25384a30732148a5b7ce9b05792db62538abf12392dae05982be96d30ee45f24615816618525b3c0a509490a265948b1281cf039c0578138850f0a1c144858e96cb1f0453e8b5c96c70cdc0fc43cf8152282a068c05501a20f3a5b0c0a7028e11923dcc83b129919f63dc867c86930d24145485b970a216a5afc0b313052d7652e8a5696b7107478c4b5789ee1962373c6e50dcd250e48f894293e7038406987c513e62f925aac98317c9286e5f88b8514352d4e053820490e309544388bea953f2a7c5f54b5186962faa5a7c923025d2d36131887f064e0c525a4c2671691229e2a688a69697130c10284bd9f0a12f47c34b49963e2c5229cce7d05ce39fa0c0c1810a712bde0cc864c94ef063444946338c660822477c18311dd22f60c781fc862f0d0c18b46858d0a116a449c6a31702163a2ebc5d7112503be57b80ef11791aee2eb86ba8dcf29dc373422981de2bdc11446b394ee1aca231ca7708c5093e077824e8db303bc57b86d88ab303bc57b85588bb303bc2ec490f81de2bdc487430f81de2bdc187426181de0982248caf70921155657b80ef0aa91a3657b868c80172bdc0058e4f1cc9092e2eb824a88b7175c22d4b4794ee3d725a2caf71c9924ee57b8e4a81e329dc7af408b814a022c07848af8d4618ea199c333046a07f2319cbed12761cd4646836289131224319476f915e1dba5a1c1830a71229e2eb8687114d2cce2468e6696631a8c5888468965b3a2472986d695572c445554b2b964220ec5854b2587222fba58ec4b504092c465c0809b17dd2c3e5f889d30e0d2a763618a9c861b1e9c3148b0885e7034c5f280e10f862c445328b1d16221f0c18682f30612038406980d901ba03ec5874b1d97da2c5e53e8a4e961f29945f28b0f0cd6293c5f7850109f62fc424b8be5161e2fbc4eb8bf1074a2c5c40c8be9033a19e258bcb1713d21dda58bc74917d21c6442c86ab0d7a2942588cbf1162203843e188b912252c4607087c317e22c4418480dd01b21ce43658be8962313bc1c188b917dd1b6e36d82bc961f22e45f84b0796522c2a582cbf11706286a0fbc61103ed2c0e0c28aac88e3275c4e9847096032c7c5854a2187461282099c13301f208122c3c8f710ce1cca030c03100c2121a2c1c5830b0e11aa14ec29d17e2274c5104afd831a2ab214ecbf113a618f4351818d05392bee79686f11e5d175e82086c5208508fe73b85d6847b08f411f811e85cf0b9c171820495f3070c5f4471783061c5a57bce4104c6)))) (q (q (ReplayFast.packedGroup 6 0x1fa41c84c3d93a62fbc1c487b898772f944cd81f300aa04ba61cc4ad0732216261acbe9038218a442a8537186128ae19c8a2a98632fa43878205032e2542616c70f04592f463e487c70cfd2eee3c9883f10820f9233fc20307ca19fa5b8cbe304661c3c1b28b65812a0452365c7190d9525f60e0897c94f7180453d414197ca051c0a04b33811e045257bca6f0c02163c074839095eb023c0f9499d93361e244ce81f293730f9452547a18f420b4c16b8bfa91df2fa40e086310da913d60c684f4892331b420442778a0212420adc60111dd052e0a589b904ed04365f1809509f6056c0864ac597c613fc4974a11920a284254eca4f17c602544bb490197d206f456247cf9cb6240473b87ce82772f940548b71027501fe04b807f08d928ee101884d0e751e3e5f1878f0df126ee21b83a30cd9033625880a9028e03324ccc601031a1c3c0e081fa92fb180439044cb83d208142658af6926f2ca459381fc901f05b440749278a260e9455f46958d2a30b215ec2c70ab638845da8e5d0aaa0af411448a18746154454e488997e2274c31d46e796422c2a1e7cbe5028e0f3a327c08d129d192e1c4870e8623183418842b19e321b9a156c4290c9509265f883e50c750246048864e848338ac7168be90492090209cc2b1055a04e243ccbf110fe24da405c87f0c811fde3a4892715e914665f889df0a311ee651484ad12e11e1e1c889708ddf097c46346e384c6231a36dc33910f11b5611b80510925156639c84988923183c3fb43618dc61bbc5fd43499652180456542d997c6026c19c8a5e84530b1c2ad8e21176a161424886d51ca615641148b330db50746300888882fb26645e7414b8f0226ec13b40cf8f822f42056c2d907aa02b445c8bf0815b14ec16c83d50f822f8c5f889d303a20dcc06780ad17d6186a067c2d907aa2fc44e981d106e61f045f2805b17c61f0c1e18a5d02fa18c40568beb10fe0e9419f837506922f8c3e08be50f86033c05787cb028e052c0a6813903d20d8440543498c3e085c0c2819d131221f448f86c50d7a1e1c31e88930bfa25f41a484088dbf051c1b284230736102216cc2d90c0916460f4839b0b7510860c585c50b210cfe5f88b810c750b6619f8be505b2016c5f889d30a420a3c47389910f71104e21c8242867f0b645f889d30f822e2216ccbe3067e2f941a9851b183a0b6406a893117d62ac430d814900b618c429d83a503d220141ba85bb08260d9435e842112450cfe5f1833f0c3610fc5f5433f8a76186419f42d98bfa1b7c19e82d8867f14ec61a8bf102fa18c45f588f710fe30c441d88db17c60cfc07089d316ca014402c8bbb1142088c51d4b658a262d941474c358a7630d24a7c18d129d30d63e187c117ca016c5ce8beb0c361f045f187c317d62f9428d8bf110fe147436287dd09520d944fd4423885a108a615ca5d0cd52a86550858e9017202c2c94c2983160b8c14d4427859a109a5e8c8f717a1161e3e08586984302bc15c47578eae19d2285c50b0821307e23186b495ab06541024ac594a208b24f7c1c10e1e08c23b6c3430ed9074652e8a5482fb18c41c68bf103a20f541e189d314ba22e43358a550f0e2f8c3e18be506e625f402d8c1f183a2fac43f8917074a14ec402840906ca10b456a89ee815b2f9402d835b02fa2d54056861e83a314ec0e8460597e221cc1d541d183a2181460e8be28c472fc44398b850c7518165f8860513a62a6a302c1d1087e2f8a0bec25702f910ae3118c950c090c460f9850502f907465f58c350c3618c45f2852100b630841c683a517c620146158365019e074421580d118522b14054831113dd30de0ce8290986b2fac30d8c35153630d41d28bf10c6230c42b785bb119130d64e98bf098670d6c5f54a1f97e221fc50f498b8342262a618c1d50dee17da120c241040930be074829a985b0b8414d4c2b871a03fc1c0842a985308141a78051082510ae52e842a900f29e43e08a4a83b33f9c223880683a307640e8442b880e104c4d58786884f068c13842e185ca0b84102434997ca016c2158427069130765f2805b06b630722a7c197131511ee23d854e8cc319843328ca117d5309e0498116984b0424093827a98472ef4600416182c201d2145cbe501860a2a610c109024e104a502cbe5028e281260fc109024e10223eec1970b8a1f7260ecbe50a422d7a0e8c1d103e5306e09584ca982f1f0458b4a2597ca051c5124c1597ca03545f2835b0166145c08e4c139d0e0ba2600c8a91801203e40e880f0f0930461338b088d931b245f54c0d97e221fc5d3864485f72f8c6bf82fa9817006c00c801d0fbd30167a780f0856b0ad436c8c0487270e4c4e98bf0981315845e24c058bca1b721c9cc050725301e070879e980b18a45f44bc5864e2f125eac9d317e124ae49589668327064c4b346e797da3cb42e886e6978b06340fe44ed89da1dc220ecbed1e5e10745e34875867221d25abc32d039621e4517432b81a60caa2ccc601031a1a7c2cc4ad3815e19c216cc69b16ad092e12582d8828302a40a044eb89da13aa549c037133d1cd65f683670e6a1d7c1b843359f160cd2529c0d317a928c61a58ad2936b072c51841c792063cea0c0c1c7030111ee23d8a9286571f144da8a52819f2f940678bc485df0bbc19549c393862dba5eac32d037a2f52601c2610b09) (q (ReplayFast.packedGroup 6 0x2f8c4d18103157a06345554103842e2f8c5f2862910aa0fb410b81030346116464343ed933a15441d189bb018e2f72081cbe50c52040c0f98c3b00aa051c4f741238a4a182a03ac25500be06841a5862903961f045f28be300ea19e4265805f07da0bd45f186050396048a265cbef102e2284043814718750fb63e1870917c501d611b804d029200f41f68074824714ec3008629118a06344d981230e1e132a2eac61d0c5e2fea2cbc9a906e1151e622846e871f07cc3068b4280bf017c5f888d70f86234c3e087c917ca2f8c1968a530b2e180446b87c90f822f9402f8be314a61f0c46988d90c0a0e3c5f88b8318a209545f5438f90e22f8c1968be517de2ba41a98bf10396275c1f28217071e2e9c12a8bea871f19145428c3d05a220845f5808705aa0e0c2a3838e8b2f2aec4388beb13a60f945d3882117de3154333818d15d2026c14d8c3d05cd0ebe119818904010e3e57b897085ab2f9461d81f30c2e0d92168cbef0c920ebc0c7888b0e4207243f5866704d603341c1807e80bf180437b88d70f921f0418583010dda1b8417a87c311b2072c16882d50c0a2fbc5f187c117ca1f0c64c812f028e05341c7870f14a21c6402f843d0d26261202fcbef0c76245c58286a317d6067402f8389130a175421b859703e617a43c4438f97e218145f78c9903462f8c3e088bd04da262448b8beb183a2d7c5f68373071e2f444a0895914a90b5616a8c8717c50b565f7861b17d606845f442d197c62f9437686e1153e2f545f78ae9190e2fbc5f883e50396326c5f28233117a20845f5872b12a202cc16882d50c3a327a64dc39117e20f9410b8be517de10f44d18bf1193630f44b8836519390cfe5f889d3067d327e09f8bfa953f245c54f8640993b0e0c61d4c9b8d462a146288a9f8d8a2a7a4acc9590ca932660d18bf117c61f045f287c300aa083445e826d1312245c0008beb033a017c0f948bd8c920ebc45e489b97da14841d28a94908b2be43d386d48c2f2fa40df835b00aa185a40bc53b102d1d7644d88448e971d2c3ae8252992f2cf45844b8797de10d404c42b9970e0ae2451c16f02d62cf44514c9584c619025d2cba51446327c3204c9386521e8c18e465b8f4e196a647c1a3131d322e1318873190d1cee41c873a9913292c52a87c514ca2a1a63ac20503d231d2626c1a30342171a5a0c0f701f611aa004cb410011303e53e890a96cb18042594a8797c60d945b2820482470684361812280132a1c0044adf848626661f28bf090eb2fbc43a8263190e21cc5f8487597de266421e86410d8a10ec21b883b17d22be443a8c0f006e18340f9819d1686313443a8be917de266421a843d17e2190421d8437006e07cc0ce860d15f22d0c3628bbb17da2b7c51c4c4d97ca313456f84a8989b2fbc21e8601087610dc0f9818303f618345a18b25189a0c245b84c8786721f3243ac83b15f2180443a499990762fa457c8601164a2fbc4cc839115fe210441f8bf310ba25c4532838d171621d2626c86112ae13343e18b9697e71a8c124499990762fa400c801d13312c960c4823303f5284641681f2923b2fc44768a1a851f247414748b384aa0ca44594973803e006451489d3164a25ca3d9c48d0f662faa155c2ab1c56035c4888e05189a38b236fc6df17d9025e04b8be88f1705c43c547b980222842187c9d30f710af618782bc939727245f947f393be1fca04cc09917dd1b5636a8be89177272445d432b81c20caa4a1c9cb128532165f88645196618ea066c095019909de1a08276885710ac5f2477b87ae1dea33bc2590ced1e361ec878c828705bc0a14a2394462fc2641c01d00320902640c023003e09024b0c9611e3131fe5f481bd115528ce5f78385095a257a2cfc6a3170a167c5f78c7d1465139e27284e715762fa23a8ca7f167600222d8cb350ea1040e08181070b61185630a8be48d773f5c35d43ad8f4e2cf436183ac98f7010c0874c798e1e07ea63bc6c30951104e1f2841298b31b043568a5096ef0e4457844118b422dda05ec5a10c7900b6083802d0179101e2088047080d02fe5f88ba70a6902ee05f80ba9017202c5f84adf8a0a31621a7c34f07c526d6116804515bd0f8e5f683e31832104227ac69f070613d2453d02d114d1a7637b89b48c07180c34e4c75871229ba639c2c90371299e0c6869f14ce2bf22ccc53b040a07a41c4859898e321cc5c18644939f2fbc1c5870c923b0f545f6457780a20dda29bcbe906a614da040c57b031215dc4b880811239269e4e789a702b207a2636c53b0ee20fda635c1470de5074629d86f707aa074256acbef09e6023c235478b903a1e2a162c6450a5e1a8c1d94097892608b40288ad480f7025c03d82c4808b08b4022827098871f0407aca7d01e907d619c818d10ea310c0fa4c699886089a04cc09918cf12c423749a3811e268a631cbed0c6e016c2488a9498c30dcc2898a4a976f02045db847285870b0c5f54c5f97e2277c4664c5d9702222262dca2913a6257a62cc87917d50a3e5f68513051d1b265f5878110ce1b223d6c83b0f59315e59e8a4698ab1a8c32244e397da0dcc2718c1907c5314e1b98517149d031e06385b098a32fc44368ba706d904fe5f2814d0a2204fa2c8c59104092a8e1d28aa2857b0af45b7454f840a07a42a7444188821dba624c3730a05311e1b28c3a988b) (ReplayFast.packedGroup 6 0x68449a835b00b631a266bc7c1181d235e46b8a4c904f034c4134b3397c6036c59948db90ce237446d46f18fc62fa220ec41d0de22eba418c26304aa20c45f54aad81362ab266acbe914a207044a84b4794522fc2372cbaf168e2bec37249cf97de13fc4e7493597d2016c31b893499a718dc1464cd1811e230a264c0a50941131626484c514a1333e02d844a999b0704011801f003618a461845b587b61c6a0ccc1990b8a16d2503c6f7140d332e50e887c99931bdc49644e389c62fb2663cb3516322c5245fc391040a0e7425342cf917e0b3c5f5498f97d2016c4c74cc598d209c25adcf2f17da1aa43588b5b1151330e12f825d198313bc3dcc1f30c3e00dc3dc428d97da144c1464cbf8f4619ea4a5c9cf12260e344a54c218d8a2ea46104cb5837a0ee254acbed0a362a524ebc9d713a632d45784cbd93ae274c25284b117dd171e252866d016a1b142e34cbb8f9e2ef233fcbe9037a19fa303c6c50c8105ae0b7816b0c0d2fe65f285c30b8a0d9428b812f12622fe265cca7d120d14ce5d3886d0f2e14ca65bc37314fa2d5265ac4ad17dd32ce33f8be889ef13dc56c4cb184ce2c22357c4cd02291aa635486af15f63cea13cc3390a7200f413c437b97de0dec3884585858e1612657c56f0af607ea175c36505d60e7424c4145828e02a40a2493597d2068449a4711804600743c38bee84f339f425f82790e212dae7108bb490272dac5f542df8f8e1f2416f44f78d8a2a2226dc045102608b220ac023003a105204ec09d09b513b627b84ec82bf047c1c8833702be2b0a3fbc111125e1fda656ce751d1532ae2038b6c978f2fb479685d1178d14de29b8c3096632e045984ca98a1e12ac57848db91e2236a24bca65092e1fe25bbc43516ed2d7e70c8be91c0a2d7a653c87f0c89329659e8b12882b0e441c284149943147c5fd4c9f963e2c520cfc8dd033d0dfe1cf837e8cff065411988c488bb117433f475f8a1208822cbc75f0b2d323e5d28bf089af135c5f54a9597da0e8454a4b07960e2fa24f5c9eb191d32765f4805b19372fa40ce8b078c6e09c22edc5db160d13f65948b2109f9326635189c49197232c584460784ce181a633c1a3118931265f68f2f02361ac2622cbf1110e14625d6c05d0f4e09c2168c2d117e12d7e3f1822895ef0bcc5f14607967a2c221e0c5130c0d0d3e5f683c1069d29ae3628a6a953f2eec64b488b964e222a53bc5a11909287e3518c8493df3f5c4cb457797d208dc2bb49a997de10d43a3499d84661d222bac7230aea1e0a1bcc37d06f1173e391856f0f05172e35187d289c70e7c271419f91e60a4a0c2c185033d0bae17585cb0b9e248a4c4c2e113120b8416d85d49313175416e820492b32af456b494197de025463346cb840a1c3c01e899e82c70ce427e8163133d07e636581f8927f068c4df47ff97de1a8c1c5846889ab1354532866a8e0b274c38247f9909a293a301c5010c051de63fc87ff0ef12496259810300422a1a480c0d50f86292a401c80317dd0eb65f483a30759239e27987f08eb306741f547318f46281a319c6a30d3e2fbc4e9863a8217042c5f6448b97da1cc43ac848b0c65234e06e80390f7123165f4822d183208ba445c83b16150aee03b808305751f364f389e906a22c2a32cc3310cb10b7e101893f05bd1cae0de8bac8e43065c10242a7924a0a9a30bcbef09e623922a1c05f17d110f601b86f885a32e0c64241ad97c60cb4279803d06b906ae2798a86820712cc63a40758d46287a02fcbe300be14ec31488050c2e235c3e1807502061f045f283530a4e1d6a081cbef004200643e187c117ca0f3c2668a8680eb0cb402f853b0c52201430b8bef02062cb430081cb087a150c02f81030c2e2fbc21e8bf1065a14ec31488050c02072c03a8beb11ae1f0c46988d903562fc4136805f0a761b1425481030c2e2fc4659832d0c02072c168821717de1f045f2835314a6097c0d642d18a9e06344d941ab8f8228f41368be506a6294c57481ab17ba2a144b88c3d07660e341b282190df22ac4322896d17da1c8416845438f9a1a940c6825f0d3e026c17c89b305361664041807f0f82150a390c81d06cd149e29d8629100a149c5f246178c2e274c5f8461780be040c59686010a7618a446b88050f822f8c5f2835314a62fc43ad8889095229dc352825f06ca150e0808c3a8a4f12a42a7836509970134097410382062f5437b8be30f822f94180805f0a7618a43e188050996040c02f853b11ae12a4362851c89970d94097804d040a24c41b988e68207040c5f187c117ca2fc418583010a7618045f784b30a4e09b451482171346132c2e183890b25149e02f853b0206180425982f50f861f045f28ae9060201d45f588d717c62f9440587290d8a31d4254893118922a1a265cbef17ca0d9427a8c3a87db1a841ce882e82072f8c18582f511ae0cfc5f787cd02062c120d5c43d0c521f0c0e5835303561f045f1832d15d22fc44ef826d10aa085c1128c31035b051c25889bb187506ae5f886ab0d7a1b141a9843d035601d45f5862911ae234c46c81cb067e279c51e826d17c6203c55e8a6b065a2c4452f854314e61404588832d06a629cc4b884fb071a294448083770346313402d818d0cce11fc0d68bed03fe0d9c293410380be235c3e188d905ea0c041858bf10f82277c1368a2917ca))) (q (ReplayFast.packedGroup 6 0x34445f58c5f17ca2f8c02e8b050a5e2d1c36282f90612215424388f1025d34465f18a5317c9343e5f88ba70c8d343679082d91e311ffe5f888730ffd2a96552824095e72fbc7b2847715e5180e531860296e30be41848b71090d23c6119836489232fb41b98491112923761e481f28cbf237447888ad0cbd342e41f8a8a9a13399c0d0835b1a0f01743d38cc499a7334c5f64d0587ca2932681cbe506a62bdc097498393062f9267fccff11462472680c2d306d5047e02e81a3045503f607e811e8dcb1b947b44cfd9c4233da61fcc3f0bca304a61fca37187d2f9e2238fd7132a3cb435884630d6a28242eb8997142a3e3c7be8be71e3218441c58ad092072ebc4814cd1963e2c2a042c08508a11f763ee859097cf25fc4ca8cfc8fe72e0c3f94b379e420a6258dca3717cd243e3618ce28d7f0f543d644dd97ca145c07386bf09ba243a586c1c30382325a42dc9d310b50a665b78298960f33440f94765966e2c6c5864057810e015a23dc47b0ec91afe5f686bf160d33fe59e89dc99fb3d147968c0092f725ec5274b6396c60d0408f4c6397da0e942908c6299f32fa40de8719090d02de57b8e92814f2f940538147016d27de53284f314a901ee03d89f688cb007400d8be506ca03542324c6f97d200f400e801b00321f7c38981c103862ca458545ef95f217bc58441cd83e6073436d41e783d2079a5bac9d316e912362468ae6989f394c67e43ef87160fba617cbe3028e309a559cab30765306e3008b24980b18a440b4b818f262f925a9c7c109e6299458b4b45907e2c2a57dc37309b2292a572c339031a180454ac1c1136527c65f28353156127be5c18bf091df33e45f7482b83aa20aa17fcf2305fd095e27f8256919f10ec572489387aa293a3dbc0f9185d1ec631b80c28c872cec321472d81a61eda340c72d17e118ce3608122872f07cc1af839685872fac5a982c28bf72f8c06f8a948237046c4f8427b980a09ec078431197d221fc13187c10bf62f9214ccbff168a09ee57d8f36812327bc2eb405384f631bc204402f80a600bc113405791a607ca009c8ef0f62004c5f78bd50c462fc46278a5d11ae18cc5f1830b0c9e18ec1808af70122183452687c100ad02460c686010d02224a009c2990f620c2c57b80910532004c296831117d102460488818853314b45f1800f001a2bdc5f487b880af2f9402b82988f632bdc5f183290e7e2fa2058c389119d0246058843b01211a063518b810d02306c3d84c4f97c610fc5f441dd83ba00d254ac4f903e523261b9851314a923063d38be906b606840268cc4884f198c21386608b272f8c27984c689bb2fb400b80150f4a2a52265cbe50292132a0f3c53b0b2504c638781e7071204c42c642b997d602cc2fd8c4f118103b6224844d05722414076835306261374352829119fd0ae621a8bef089e34041a98bf1119228e430d8beb01660ae2680c44d033a1e940ce829100b61c945f14cff80b62f8c392493b832208aa163c2c7127638642c241618e1e05841024cc5998a2fa2473c09b11cd33f65f38ae7166633ee2468cba81872fa402d8353018533e6279870c99ef2ed43f14cf58a2600741cc8b7699e729c452d8a5699e3168422b864499db1b5c3f14ccf837a28c2664c69f14d10f0611b8233078132f65f7843510b921ee2a883a110f512ee5f6861f113512d638784b5097629424c7cbe906a6263a283cbed0c3e141c0f9429780b60a5a116cbe9045a0ddc0cb804d072132ee73386d691cb0dcc28b8a4a80fb2fbc21a88e50e8e01f41024c3f97d639a42468e7118252fd64e98bde84c3098449d8e1918051bc651b86f08d1b1a3465d4ba58da622f43478a8f19d90b5616a8be882bf057c5f1424f99ce093a5a2cf511689240e7a88bf481e33d4407846a992061aa25b7c9031e7922a645486a885d33a241744b339d122dba155c2ab1cbd002e155800a81af035c72f48bd81ae3982369c0d7001503be0778e5c858f0b1c369455b858e156a130c2610da521de43b88bc8b8f2bc42e3449789e6125a365c1bd0d951afe61f8bed051a06743d242a7802a2cca0d4cba517e1069e0d3817503520a9c35f480f9102203a546c601151931c64ef8cbc98d70f546644c5d93a6216a5c7cccf17d1275e4ef89d68fff31745f8464798e22fc212bcb850ffd061612b818486af31ac5f1412386ae048a301cb8f0c8d0cf619e860291a70f1446947058e0a2fc23c5c1730f15268e21d89a292e7277c4b94679837619e2244c48917c92b3e5678bf0999b33345f4441587321052677cbe51b22214c2aa4ce594b6293a49cc2731c320aac67282c712712f4e4768bd29307145c4c14cbb8d1e32ea676cbbd04fd32ee65d827e99d72c9c5854ce9966e2c52673c2610ab533967308e5d047d338e0d08a38951f2fac73385e5195920d6433883510222a3a670c39f11290ebe30883ae96732f946c88853049d0dfe21b837e8efb0f4406d448b94a207ea0bfc17f09151aee59e868a8cf3067433c46b79fae1adc504877d0d7519565f18701022510165f6840517fa2ce432a4cdf8c0207342fb4cdb99b62fba66ecb2506c9336e256898499b313d436d81f2928f25ac4b4838d128d0e3e0e6838e88cb01342324b9d97ca016c5ce481397d62f94059834d10260472502cbe501a60d345024c6994c6293a49acbe90c6e) (q (ReplayFast.packedGroup 6 0x2fbc02081f8875b1c9c3a4419f833e20ec5938b0a833f02040cf83ed17c602040cf8bef09e610d402e8873107e070c420829907590fb60de8be3065a2fbc2798435181609ec34f885c875b06945f94299865a2f8a0d2cc0b0fce336c42e870f031206943ba41f7873a170c2d941a5926e215a0cfc9d314350206040888a816314fc1d6408180fa02c40bd808110e61d443e08b0b0b622c8c0bc8cf082f721cc0cf417994e23392058c83f10820f940d2808110e6181c03e8bbb17da070c5f180b1107e21041f2887881632fac0bc8bef10c20cb4605834b0cfe0c2c1c880b10a5105e63e088b8810305ec4f389e904ce07dc5f1887300fa05ec4f389e904ce0cb43e081bd1816111c06788e305e6236c2f289d317de11dc7b28a290ab61b4c70282c7117a1a3c3f18f9700ba400c7ba8a8d164a020478c8b0111962c2c1868fd703c2386449c85850d4e28dc81681b117da3cbc4878e671ce2304c5ad8aef08c61ad450485d7132e28547c78f7d17fe3d0c7a2817902ea25744e0876f149e10bc3ed842683ef2fac1a581a11a0e2c220d8c9d317de28a460b8b5314b621742178a8481032fbc5f18c0b164a0e4402084ff03ee210c3fb885d01022af41ce8563093105ee03e87c110e61e4c5f6817b17d623dc0d888730eb601f43e088f70f262fb4420883f19c628e452581a30fb6117c447824883630a4c46d88e3149629fc538858b16322c2a0bdc6c319c501f65f2807d02f6279c4f48267192e2fb42908be300ba30741a98b5501522fac5d38873150a2c2461e87a70e1e06f41bb407d97ca06c4439817b13ce27a45f1805d06a6035409789d317de0cb457484f314522fbc28b8cb11a0e065c03e86a312b106c60bd89e713d21ddc0bd8be513ce27a413382990bca06c214ccbeb06b606846838b0883b736446738261117a0bec51b823f0da61a3c1908e71088e2f945f188531afe400c36c8aa70d52118c35a8a090bae265c50a8f8f1efa2cdc16c8f1883633e5c0bd89d317ca279c4f48267205a2c046c88ce71c0a098445e87e305f628dc11f8be310a635fc7b28bef19622c2c70c8cef187e34246c88ce71c0a098445e87e3146e08fc369868f064238642238fd708ee2f948018f750db22a9c35484630d6a28242eb8997142a3e3c7be8b371e3225846318f4517cd05ee0bd8be500ba06c428b8be3179a2fac43c41b182f606c464b8bed17c630745f5887883632f8c420883f02f601740d8817b10f106c65f58c1d179a2fb41b98ca508ba258c52a417b8f5a06f44398be517c6286c5f7817b086a076c28b8aeb036109ee5928b290bb618e4402417b837a05ea0edcbef071221542e5871082f72f947cb8a1b17de11dc7b28d9119ce381413088bd17c6214c6bf80ef047e0bec369868f0fc6400c7ba817b0a422fb470c8555187e0c840ed837311b2292a0edcb0912fe3d148168b0517cd05ee5f28f9714362fbc23b8f65088e36446738e0504c222f45f188531afe03bc11f81db0da61a3c02e90031eea2f345f58e670bca39c4609832102f626844e18d0d0d522dbc13d82990d6a3df47c78a150d120fb20bdc05d143636446738e0504c222f45f28be310a635fc077823f0da61a3c5e68e671ce22fac2f28c1306423e5c5f784771eca111c3f190031eea386436c8aa70d52118c35a847b02f6170c8168b051fae28242eb8997142a3e3c7be8bff166e071c78c84151e5911ee5f28be302821c3c1a9848687db40b45828090859f39fc1678e7c82f7008c010811a82eb05d40bb8a9682f305e40bd8a968513006400d811a83b706f45f1805d034a260c5f58be501aa145c0a0887314362fbc21a84f303b606c20f5c7a70511076e25683ed135106c63878be500ba0d4c24341a5837a21cc0d287c103621ccc3f08a4a836306c40d287510f82292c2d8866b14e21f843ed8a630d922bdc55d41b1834a2f8c1968c0b03621e4c5f6890f17d617946bf855b1c0a0b1c45e8a8f1cce0e9431b86d30d1e1f8c3e08f971eea400c02e8e190eea16145a58a371ce2304c1908b5b18563d942318a4b0fca1f442488d8f1b4e3c6436c8aa7166e1adc81641a580ba2f940d88be303b62fbc1a9848704660bcc2658d03028e08141c481a5151a2b420edc873170a22220d2cbe317ca20fc0d2805d06a623646818a53090e292c4728d05029e08ec0ed8bcd14c62fac32f8c95085e07ac3aa847a836306c40ea8bf1160a279c4f48267160111663f38816861317445ff41df94ca11420d8c1b100ba06840ef834b0761077e5f88b0513ce27a4608834b175906c618481b117d62fc44398b0f00ba2f8c1968bef03be18a43ba843509e6191c3628d0f0b0e0f1a0efcbf1160a279c4f4826719a106c618481b103be2fac5f88d0f18be0e9431b887317c61f041968b8300ba2c142c38a81168e2af45f7877508b2205429d8d0a88b311641b9889518722afc2f086ca88b3125c1e3c53b0fce0f1a0efcbf1160a279c4f48267160106c65f5830917da1d8464681b106122fb45f58c5f0c8e1b1402e87ff17de2f8c5828b53168e21545b88a5283632fc4439864717462e643e088f7160a2eec58b83e50526236c22c889903be06c447f8ce88f1b317c5f88d0f074a14845c18873160a2a044f389e917de2af41338ad9160202bc3c684bb033a332a168cbf110e60b42184c7ff17de) (ReplayFast.packedGroup 6 0x67c36181a103ee0c320cfc1bd033309ec3ef41378e721eaa08ec1f71859029e09b8ad681231c2c5f18be501a602444f389e904ce01cc36180ed17ca28a442a8be306b601f4053853f0a8219dc16a40a78d862f9442a8be303421d9c05381e317ca0d6c5f184cb0166081408e8199019a0b4c16b81258a4a2192048cbe301da01cc3618091086a31cc60a4091833e2fb40ed8b011fae03b423b8f75024a3d947968d9119ce1b4c7028261117a1a3c3f182fb146e08fc78c86a70ba21ac423186b51afe2f8c7cb8a091b22339c13088bd146e08fc7968091142a38647c78cef1efa30fc60041e384f6087440241db97c601cc5f280b306b603b436181c303b610d428b846501aa2a0c60a8a250ce214f422d84af0c6a18842d484b30c1e23aa0edcbed033e174478c812501da3cb423b8f751eca364467386d31c0a098445e868f0fc60bec51b823f0d4e1ac423186b517c635fc70c8cef187e2bbc5ff8f7d1f1e3e5c50a833b0121067e07682d917c906665f18be509962a1a092c9d3143503b65f789d317de286a053cbe506b6132c63b80b30d862fb40538cb7040a066440283a70cb501ce039888a81cf15043ac407397d601cc42d8bef17c6039c2798873174e2a2454287e719b61c9c0de832d0fd6062449b8b0b168a21041f28beb10f1039e0cf8af710e601cc5f58ba710b62a245f18a8519b616c407387510f8205e443c8c0d13d2279c2d0826702f5039e0de8be513e2016c290835319ba07ac1454073833e03b4289807d01ce2f8c09281db17de10d4279832d037a302c5f588f710e601cc5f784350a260e9431b805b06a614a2039c0730fce2fbc13d885d14d622fa0edcbe317d621cc3bd8b8508560ebc19681bd1816144c1d2863716ea2af44178927147207a40d1819709321fac31d812d13b21024133820d0bb61d2443b804317a61ef4129412597ca016c1a984dc81db067c5f180ed17ca1f0419681bd181604945f7817917d601f4439807304f6033c0bd8b0b0722238c58c842f150a04443228a890b4229fc54e4111950a0cb43f58a8919b501ce5f18bef065a06f46058be50f822fac47b8af7074a21cc41f884107ca2fcc3ad8c6112ae28e456c81a3032e067405a807304ea1fac42e862b000a233c5368037022104963e088b881db039c07687c102f22fac47b819f0c6e2f8c02d8af70a420d4c0a2832d037a0fb45f7889b10e6076c2908be3065a2bdc1d2883f108214a464d83e5119e1d6c0138ad9024a1be20edc27b019e05ec58587eb11c62c642178a89150a336a076cbe317d6067c073878d1fae40b41f68bef08ee3d942f28e671c0a24446bf82c7117a2a3c4298f970fc63dd46c880ef1ce2304c70c81da81cf10745f181e309e610d4073819f17d601f443980ed01ce335c5f240ed8fce0cb40de8c0b086a2f9447b83a514fa1f0431280b50f3a2274076826713ce1d6a0f1cbe3083a039c5f781e28857113c14887d3033a28e20f1cbeb17ca0ebc5c2819f0a2623dc19683a500fa21cc22e8abd0eaa286c51c849d124e27640d18197016a099c22f87eb16162c244568005164626440f1876f0ffa10aa20ecbeb01ce2f9447b8be3065a06f40cf8af700fa2eec60b8793188629f43e08a6514522fbc4f085cd0e9a02d437a80ed874a09ec1c8896507f219c2073c19f074a18dc5f5887300b614841a9841d01da039c47b852917c6067c20e8bef0921039e5f1819f15ee016c2908353028a107407680e70ef60cb431b8bf90e720fac402819d0fd61e941bc81f2883b0d4c0cf852100b60e9431b8beb10e611ec5f7841d11ee1e4c5148528883b38144888d7f058e22f45478beb0bca399c5f188531b2203bc7388c1308f63d945f78f970fc6386481684771eea076c20e8fd68a53331467c81a30b8d11ee23d819e892f2d1c31d449181da1dec5c283a50c6e21cc55e8a390ee6249c0cb819d0f4a156439c8591143215ec1968c6e88f7274c5c48bdf0f8e261c4c887a91961067e5f5819f17da21e40f2cc9702d620fc1f241b197ca0134030812e8123111c801902d160a02420cfcbeb033e161c23d8bef17da2fac0cf8be3065a06f417988f700fa302c0d884350f8229f447786a501be1d741c1874503e61e8c2f941b18eaa21cc5dd8793182e05ec585827b03ca06c223dc19f19ae2fb222ec44f0f210ebe4ed8702833f1c2c1d7819f17ca2f8c5f7843511de1a9411280df0f29116e4398b8317822af429e88be833f0ebc5f784771eea3cb45f585e51cce35fc2ad86d30d222f8c59c8d9119ee22f4547819f1e321a9c5f685d10d623d9423186b517ca214c70280ef1ce2304c5778bff1efa3e3c7cb8a1506761f8c7f39003088e1b3420e8fd7132e3fb47fd8557088a092c22d854b03b23f6c4fe852b175e3cdc7908aa71c321b6220ec87317062c0441f884104910fb64e98a1a875f274c50d419f97c6200c0cf42999e463cdc20e419f93a6286a040c32d00820eba03ec88b037a020403e8bed17c60fb402e819f032b0cb45f7843509e61f9c60581a5032a08cc59281eb0455069667a8204833f0fb40cf8beb174e2f8c040887305322fbc21a84f3150a01740d2407d97c602041f68bef09e610d40cf807d0ec22cf44ea89dd0fce109e5868b2510e62fcc66d86ca87db01741f68081033e334c42d84e717d50fb60cf8cfe83f3))))) (q (q (q (ReplayFast.packedGroup 6 0x29442ea81228223267c01b81f3072a1b0c250410b82162f8c023800517ca0d2c57b84cb016604fc37686e1019a004c5f08bec82172f8c023800517ca0d2c57b80b3027e1bb43708bf110e6181418582f5010e075460d86010e2e04743f58389019e28a4187869314a2267c01b81f30be20de2067c38917ca1ca44728cdb0c2a04c2066cc770d8606842a78767012a12c43d04005808e001431481110c0a2fbc5f58bf110e62bdc0ea810b0f822f945f183530996033c08587c117c62f945f888730222011c57b8605000a0d4c265814f145209b406681a310dd03363148bef07d630142b7856d00fe03320a7caf717de17f4314880517ca0d4c26583910e521d6c091852705d60f3c04a80a9090613342288469119e15bc07340cf819e28a41368a43147a085c408814f0f162bb40d1898f08b209c460284ff00ba08641b38b27036a194a067caf70c5220145f18be506a6132c5f78391019e1ca43ad82ed064a0cc41d9812305d626ec4d1827a829f2f945f682b90975033e5f18be50e520ecc1e784cd06ad027e5f28353099618a42968521052e051404f80af019d042e0888beb0b0e2fc44398005008e18a4402860515ee07545f2835303622f8c0a78be517de0a9c514810b14ca314c1e78ad7076629aa153cbe511ca0f3c1d986a30c75053e0238600821728a45f7839101361142067c5f90bfa2f9431488170a4e06743558923187500160888bf117d620d443980cf02222fac2c38111000a2f845f640b99542217204fc6bd0c1500165f2835302222fc4126810b008e027c5f58be3106a2e9c3028bef15ee0754318852d1562030c290829713d6263c5c7814f06ca02d4057800507320f9c33088d111f2052c3b788630ea6195c05c874b132626e205cc5070172294a085c60517de011c5f18c6b17da04445f0409f82222fc45f5883510e6033c04f8bed17c20442067c26d122d027e0238bf10222033c5f28beb06160c0417a8be3106a2e9c3028bef10e62bdc0ea86311562027c061829713d60d9405a800507120f9c330876f11a21d2c2d183e50e52026c234409f8c6207545f28ab1023a268c061852100b6263c1b2810b0732177430f8409013e19a2067cbeb106a238443980cf10720f9448b4111808e2f8c30281d502222fbc1968c0b18362fc402f8873054e0aec5f588f717de2bdc2968cc305890aee5f681c714fa24341e3885d0d8a2a12153c04703aa2f8c1968c0b1836017c3028bef15ee04742cc41458a42016c0a2411197e22fac153804717c6017c302811101760aea088cbf117d62e9c02381d517c60cb460d805f0c0a2fbc4398af7023a0442162c6790c5214b43dc843b0cea022405a8591102e1b1462642bb90e621d4606875102f6331c5bf8cf0823b2f941e7811d06ad0ae60578296854f011c300860517de075437b843517c6306c279832d0fce302c30b808f0b6a2cb41ee8acc84f70f3c61d85110ee2039a13ac43509ce213a11fc2bb0de5087659e8875193d07b6420883f049107ae439826702f2331c67841e5918a140427d8a50838f2994279840e8357095c3c841a59e322fb479685d11801067e0578ad883333c845e341959afe0ad20b5cc330571058636282c4826328a446787290a9229ea08eca6518a5011e0238bf081db1fb45548aa4817729c452d8a4e816310940b040978ace157c63c40918042007c00c8be301aa06aa03ec9d5164901ce2c38be480c3013424340499e5a2fb40e38308808f01f40488be3008e0124039809709e610d460e832d0696018444587e7037a302c65981a4812f011c0398be3183a01f43a8804902f61f044398b0b02f22c8c58c8cf080fb011c487807280932f8c0248841107e20ec0e1809109e610d4023807310e60f9456f83c10c0a18ec35189a9032a1f9c60c834b012d01260e18841107620fc023807317c63074048804900fa21cc3e083e5117231840bc8a4b0cd6218453f8a63121e16c456f841111e60d2c1968af70cfe302c2518b050c7621e421b86a3016202ec21b867f004e233c135819b05821f7c1c48912817700dc467826b03361c5c05d82c1118a123c0f6813107c502c65f18c1d0df224bc40087df07322b6405a80b30c5502465f7860480c32c2459a8873170a2dd44e987c102f62d745858a711646115a024c70b0092325c0398be3012201240588a9f09e6018421a804703860cb41a487e7164a302c0d240b1808e01cc57b8b9c81232fbc030ccff0093011c4878072808f2fb40238c5717da011c439807d00e62cf45f1860500922fbc21a88a313ba13cc3f38349084d01265f78bed167a325c0b581e5194a20fc5dd8adf17ca02cc024895b12ba2f44526404986e20d8c1b98b92808f1c2c5f6809101da2f8c0cf843509e6011c66b87e6808f2fb45f18047065a01cc0248199037603b40cf8b09016217ea024c6c3034207dc3d38b08808f2f8c076819f107e210402384f3086a1f9c48e404780e6068436181c301da067c03e8047069601ca023c11d0f4e27540d086c3023a188431a87a717c62fb45928047003a0e740f58964808f2f8c59284f30e1e08143ef848703f600f4030804906820cdc5b18183054e011c0f181f283d72ddc4d5865083c71ce43c1404783d2269c3b880470ebd076e2b587f4833f2f8c5f6809101da01cc6218bbb0f262d4c1968a290fce) (q (ReplayFast.packedGroup 6 0x2fb43c98a7917de140c439811115ee06f40098103017a287a081cbef012a01d4442835e817b02f4081407580ea2fba081c1a118ea07a40dc853d055e16e205ec7a7020502465f588cc810b0cb40de8c0a80eb0254042811480e300145f28bf113be23345f58935000a01d45f889df119a2fac0d08be5023a01d45f6800514ea2fc44ef88cd17d606845f2835b10e600bc5f7809100e21e9c31a830d10ae17bc41f8b29164a08140ac8bef07122fc44ef872903620154392822f09ca137c13b80bc82b30a541f4896305bd01c65f78be500ea2fc400289df17da29d428188cd17d606841ad8acf0d8a31f42d98cc500aa1ce40478c2100e21214228411d86b608dc02688c10bde08ba05ec4c5130901d657b807517ca02f42908be5029227ea05ecaf700ea2f9402d8bf110e600144ef8ab5119a1b145f58b61023901d65f8802f02222fbc5f680750c022d940ac8019003a1b2a03ac00517de2fc45f280bd17e22f94002811117de21cc5f68a7513be140c48080750f4e1a7c0888bef000a277c53a89010a0624944ea415997ca00144ef8a75022224045f7850310e6180449286a30c7502f65f6814913be29d4480832d158501d64ef8a75012201d44ef81c30e522a34492407583d201d405e4091803e00840488c88817b31d40118c3080eb01d43508beb0d8a169a017cbf1000a00bc4398518805f00bc29d883b19d500be0cc8bf1000a277c4038bf110e606642c38beb0f821ccc16680bd103e2fbc1e8826b0c6e068457b802f0d861692017c02f008a28d40ac40bd97da0dfc0d08bf10696066400289df17de02f40ea8629008a07ac3c940bd97da2fc4439800503321f0441d873302f61d9447d89df049a33cc20080bc86ff06642c38bea866f0c0c7b486cd1ef20bb419a833683332fc40cc800510e614620cccbe503322bdc1a9814517ca0d4c57b84cb111600140cc8be500b60d4c29d837f023906a6402885c833300145f889df03522fc40028bed14ea2f944ef890117de140c0cc8019003e0084543419997ca2fc40028bed1116277c53a8901072a0d2c5f78629034206640d08629102d0e565f8800510e62fac5d48ab486c70d8c125437f97ca148424d8b5486f32ef40d241759ef205d45bd40cd8fc603321abc77f06ad0d8e2228447061d0d767968bed0ba21ac21abc6cd142a0bb419bc74104963fec19b43418d9a1d041768ffb05de0cde2ab82d686473e2c191433188c23fba187c9970d9d0c2e4cb8fee86133df435c43019efa3e4217dc6d30d21002e005869085eb1b4c34742f180161a3a176d02d0d050b66816868685af40b4342416982d21fea169c54717dd0b460078bb2808f124c023403b801a00ea162c53317e102060de8080857f165c5f642bb90da1fca153c7b117d10a5e5c1859e84f705cc40741318dc204c20eec3d903b906162a0818484eb0efc1bf424f801a234a10ec7c90e7503be16380ee83d713cc21a845883bf1dec01e86d509e606ec196835c836b0cb43f541b197de1ce450f844315a906660178149127a056617886f882a340b480186b7034a0e2c3088ad0829f0564680413f811207ca08ec6370fb9025e1c480968207040c4ea4111800a0b42066c24f176902ce30883ee80e73c640cc404784560ddc0d182cd1149004e13485410e2d00263aa8a76800b011c29d800500122fbc3ff400997c6001402381d500e60d2c04380090d8602cc02380730c0a00140098bed043a2f8a059c8a1131618a42b9857f0bee1cbc0f9802b07610026002804700e62f8c0438af705ea0c2c37686e10d8600240238073000a2c1436186e10dda0c2c17a8be30222011c37b8bf1160a27a44f3873d0136206c0098bed0c062bdc514830b0c8e2e7c5ca88730c0a343c36182f500be1d8c0598a7d11e602ec48a80cd080902ce5f2881301660afc5ee81df18a504460098bed17e228a40438af703aa306c605860100be1c5c1c88111040a0e2461e85790b121a4c0e481fd03e629441ca8b1d02a20ef2004c8a1131618a44d380090df207cc2cd40cd95c61e12039c0cd17e2011c3148805000a27bc5f5886717c62bdc0ea860100be0cb455e8497095201cc196805f0c0218a44028bf103aa31ac1d288b9093215e42bf857d021501ce5f681110d9614dc0394111819e0472085c9b30f0d03360028bf117062fac628400981ce15fc22a4005808e017c5f88047000a004c5f680cd17c6033c00480470c5200140d086c30696075426d40cf94fa242c5f781c7121a1f9a004c047000a004c5f68be117c62fc4023800500262fb40668a7d12162fbc0e3890d0fce042c004887315ee075460d86010d961d1c349872913d2279c06787090c0204c40ea827509ce1454284837914a22a4c13540cf98d2033a085c10b008e18a400281a10d861bdc5f1801317da033453e8bf1069607544858a4b081e28a453287e709b5042e5f18005008e2fc4066801317da002437b8a7d149631a465c89e7019f181443a817b03d503360668bef0c090336023800517ca053c1a580b315ee2f8c09f84cb021603345f1810b000a2fc408880ce819b04c4066414f8c5e18ca098c5fd0d32140432c4111808e00140098bed17c1033e02388730c0a2f940ea8087069602cc57b813f0996306c3008709065a09dc1c88269023a1fac0678c3d14521a4c0888c59046a) (ReplayFast.packedGroup 6 0x15845928cbc820f2fb42e88f2d1e322fac2f28e671c0a244417d83050d62118c35a8f971c3209cc45e8a8f177a06943bf8a1506761b34176824b05ae155c7fd8bcb13fe3de47b480731386161451b40ef8a5e2c7c42b86c504d620145ec40079eea11dc003406997e22fac43680050fc63a4c4488d8f19ce01a47cb81b1075603bc08385ed1c322dac45e8ba5151e2ef413b816d17e22fac4368b83092e001419681bd02b215942b48037168228ba077cbeb000a22440348bed03623dd45f7847710063d947498d8f19ce042c7028261117a2a3c5de81a50efe179473382fb1e320c1479685d10d62118c35a8f97142a0cec6bf8fe7037a111c36680ef1fce2fac002889100d22fc45f681b11eea2fbc23b88031eca3a4c6c78ce70216381413088bd151e2ef40d2877f0bca399c17d8f19060a3cb42e886b108c61ad47cb8a150676111c3668d7f10da1f8c5c18b1f157a215c254880502ba386415e82b500e60ac47b486e90dd60c8c1978bcb1fba08ea077cfd702a21d042f08c1b1ff60b6412582d70a9a07647ed89ff1ef23da403989c301de15140ae410b9fce111c5f5800511222f940348bf117da32e40d88f7517de11dc7b285e51cce363c67382fb1d26200c78c83051e5a174435884630d6a3e5c4368317164e2fbc19681bd17e2206c5c1868102da125c55e885713ce17844028351004a1e140d183eb03b615f42bc810a862f3f5c50486cd1afe1f8c70c8b6b117a2a3c5de81a504ee1dfc2f08a150e823fec16c824b05ae15340ec8fdb13fe3de47b48073138628dc2ec869f15ca27d455942779eca0d742318bef08ee3dd40a8406997d601a45f8886d075501a60028e931122363c67383171c0a09845d288bd151e2ef41ae81bd17922fac19687e317de3d9423181b11eea11dc35a8277034a1dfc034800501c206f41ee83db145d01a680183471c32300c51b89c300e63da47bc8335067601a41a04347a0062fac0028c0703623dd45f784771d2622446c78ce7062e381413088bd151e2ef47b28277034a1dfc5d2835d08c61ad426c84df09e62fc4436832d037a302c13581e904460d5c7eb830306820cd47bc8f6900e60d1c4e1435797062c7c55e88570eea22fa13bc00504ed0c5e5f88beb10da0c5c1d5433196160cc431d4317800a06f45e480e117de13cc18b810710bd0c5e5f58bed000a0d5c0de8bc917de13cc07083170002217a1abc00504ed0d1e4488d8f1c0a09843f1834680d313cc60581590ad215842b28037164a09440348612868f28dc70c8c0286833f9c7eb844706810cde5c2886d174e2dd213ac3891225093e5f784f3117a2dac6418c810d3e32f20b6c6e7107a2fc45c186e7106e09220b0c09b0fd102e61a8894c80e3279c4f48ab9103205b40cd807080af2f9406182fc807f2fc44f489e706a228a45f7824f04ea13fc1c581610c620f0c2ff803f01722fac1a58c1d010e015c0cd8ab90e9e2b043df825282c32fc44f489e706a233aa01fc41b007d02e65f8886d174e14bc54280b882072b3c56d8a46813f0d445f8861917d621b431b83a506ea1ddc4a6852d0262265404f8a3b042e20441d484ef1516068c35e83eb102e269c2df89490f1e143c25584fb0205027e5f8861917d621b431b880517ca0bf4069801d0952027c0b042fd97ca034c1b289f080eb034c17e84ef00ea2f92198c83d106e23b2192c637100a0e942898bef09e609ac2038cd303d2081430b805901ce0e240478396862f2fbc21a84f3164e0384194869f0136239c4a58947147e2904169821b100a0d9c31c862d06a10c36361877113150b7e37b8a46857f0b1459e883d162906c65f88ba903610abe1ce896485333da47bc89ff1fb60cc4404855705ae0d8a145c7a709b509de0708347118d09ae5f784350fcd06c60d88bf084773fec0ec88a6845f0a64039422181c22f941a9805b0a360a2a0f5c353193907863bf8073066d077e4f289e30eed06d619283168363277c56741ab97e2021c04781ab17d506665f889df191d05fe1d085b6800f1ad4003417b85ae092a0acc56b0ac21c4a0a1c21910521c3c633411d857e1cd40bf8bea817b1e5c434884d0179045647e8a7f0c8504460a187768207109411040db81a60ee205ec76104a502c64d38bf68123400c2ab408591ea23f45fe4075842e0674038cbad147500963df879a800f28241ab4005800a001c4e48622800f001c0028024805f081402880b0804b2fc44398518801318dc3ba4007805e2fbc00280710f82021429d8c7d0a8214fc5f889df10e618ec567809116fe1b140d080070c6e16cc4d78cf3073621843bd807503be081438781b10312157c0fd81c30bde05ec05e8b0a800f001403887c1010a2fc429d88730a7e15040178bef17da2d4c14a80db037a040c00387a713aa2c943658389013622140d8400797de01c4042853b17da2d4c29f854117e21f04002829501b621cc004810313be02441a588f3065a06f40d08acf0d8a31f453c85b318fe09c41d3823b0e1e208c0038389100206c401286f8817b0784200400997e2277c5678ba119e60022042c0850c3202f203acbef0efa0d7c03a40bd800a2fc44ef8090810b00bc0428005017a18a40388bf113be2fbc5f68793022206840f5411197e200144ef8090817b00bc05e8019003600740da40bd800a01c45f889df0122))) (q (ReplayFast.packedGroup 6 0x2fbc5f58bf10362000c38d8047006a28a44f38077004212c43f382fd14ca29f43fc8217016601642018b6703e502ce5f8806917de01cc01a8a2900ee1f9c001871b008e008417e81c70f8a279c53e8a650ff2085c02581f30f46022204fc76d089501de5f8803513ce27a4023806917de2fac436832d037a01dc60587770a76027a03bca29074a0e444b2820507f230f44178a84806b011c5f780030e362fac0d8807300d20e945f8886d037a27cc394875b14720674059832d037a007401e8051006a0bf44d288cf00ed02ce1c880b30042025417e866b10c202044bb40b3874a2fbc4b2820507f6336c41988ce81032214467407790c2023c027404797d601a45f7863717e221b419681bd0036007c04082330312065c2e28805001224dc51c8c0501ce0164589875b14d61ce4467898113d2279c04787770f5e251a001cbeb036201a41d28bef0c6e2fc4436832d037a0ff41ff83f50012011c03483ff07fa2fac0d883a517de06f45f88003145227a44f383510eee17b41ec809f18e204ec05280251571000e0348bef17e206f45f581b107fe00241fa83fd00e60e9431b886d065a27cc3ad8ad9147202d40d183a900ee2594001801d0aee015c1668add0882105a023cc0b0722259401082fd019e1f140598a2918e220bc25387e7016a1aac35e850109f6294402340b38eb62b6403bc14100ee2184379407397de01a4039892d09e609ac21a83d10ef618dc19681bd01662fac03481d117e22fbc1e8877b09e621b4675883d106e2fcc1f28607147206740cb81ad197902ce60581e901ce07cc047861711862c9429e84af095618241a1836080e72fbc279826b00d20ffc1fa81d107a21dec1d28637065a06f40048965181608dc675893b033a06b2034cbf117d601cc62e8bed17d601a403980b317e22e9c436832d037a1f8c5f7864515121a8c1a481991eea11dc0838c0b164a21741c884f312e23e5c1c180ef02a1041e59382be81672fc462e804117e22e9c4368bef09fe191454486a310d624a42338349010202cc5db872b164e0afa039cbf117d621b403983aa80eb399c5f58d8f0329018611b806080e73d945f78beb0bca399c03a8e0512220bec7f380691e5a2fb40028e93088e174438d81591e320c14358846300e63e5c08580731eca2fbc0348beb00ea001474981590e3611dc0de832d1816111c5f88fe710da1f8c5c182bb163e2af424b8f7510ae041c8018c1b078e0e44532811d17de2e2c1c6869f12e104760ad84ef03b1042e7eb810b17d606c2085c2c7117a2a3c5de81a5000e400c077c6a509de06f41968c0b18361b6c2cc81cd0f46233c052867a80e705645f780690e36111c03a8fe717d602f480180ef1fae06c47ba8bef08ee3d945f685d11e5a2fac2f28e671c0a244417d80051d263c6418286b108c61ad407087e31c3209cc1278a8f177a06943bf83030d9a0bb412582d70aae3fec3a083351ef23da403989c3146e300c08e8d8e81df2fbc27981bd065a302c08580ee82b31c5403acbf117d621b403a83aa823b06f41a98789192501d63f1855b00ea38645b540759fce111c0ac8f6517da2fbc03485d11e5a2fac2f28e67023a156c17d80051d26200c78c83050d62118c7cb81db17de01a438d8bf1164e2fac43681bd17061a040b68abd092e215c4f489e7165a177c29d84a9100a0d4464f8075035629940ec803d17160e441c6869f12e1076e7eb871b164e0cb445e8a8f177a06940039003165a177c29d81310dda0634352809b15a20fdc277838d134e045c32a8b8a83b32fbc0348bf117d621b45c18497165a177c29d8abd095220140d584fb0dda04c419681bd031a2b941008391046a29443b882e1077506ae5f7871b065a06f43f38205007a20b44d9810f03062bd20accbeb036104760348bf117d621b408e8b85017a2c9c1988bf0823b05647ba8f6517da2fbc03485d11e5a2fac2f28e6717e2001405e8e1900163a4c08e8f19060a1ac423184770d6a13cc1359003164e111c7f3886d037a1f8c42b8a470eaa2c2c59f883d106e06ac0348beb17e202f4436816c83573f5c126824917e62de44d4853717ca363c32e8ce71afe2dac12785d9151e28dc5de89c3034a07820acc06917d62fc405e8ba902b101861a9806082b32fc40ef8ace823b01a405e8bef00d21c6c21a8bf10c22020459384f301c22fac43681bd161620f441b87cd04922fcc0d5829710ba060c50840bd8dee2cb2034cbed17e22fac4368005065a06f43f18069174e2cf419b8645159e2a245f786a3069202f45f68bf100d22fac5d3834910da1914351833717de2a2419681bd09e604740348bed17d62c9c15f411d98162c9442e40bd9f2e066461e8f7508ee04745f88ba7159e279c4f48b3d000a291c15f83510be2212c44880bd17c904760fc8b250d9608640a885f111222f9453e811c82a32fac5f88ba70a5e3f5c19b8f6517da17447968f19000a3a4c2f28e671c0a244417d83050d62118c35a8a09200609cc45e8a8f177a06943bf8a1502a209cc70c8e050b0a28da0a8c9c300e60a62034cbeb00d22fc443683aa80d33d945f780690be2400c7f38f2d17da2fc45f5886d0bca399c3f180051d26111c4018f190ba20544272806882a33e5c2ad81b105f63dd418284771c32041c3588b6b02da118c45e8fd7151e0de4003410b8aca) (q (ReplayFast.packedGroup 6 0x302c59287df07220e2462d4013800a000c1a581bd0ce500265f6832d037a2fc400489d313e609bc1d5400997da00245f784b1000a0cb4001834b005e02ac04386c30026068401a81bd17e2011c01f832d00060d2c01a81a117de1b0c02384b1005e02ac0108087002606f45f88b2710ae22ac13881ef00ae004401582d51972001c0868a2913ce19c43bb853b19be059c098830c807f018c06e803708f21d2411c806917ca051c2414009800a000c361801303420d2c19681bd00122c9c42b804503ee00fa004cc0b180a002429f84ef0ce501a65f784b1065a001c497810d0df228a428080830ce205a40b3886480c707cc4678a2080af04dc0f9404797e20fa44ef81b114ca27cc11f403f8a7a081201ac003000a06f4518402f846a053a004c28b00fa2f62001cbeb17e2000c5d3886d065a0cdc3228acf15122fbc35189e7007e00d404a84b10fce25dc4b8838d0706011c00480fb09de085c0c180bf0e262ca40c98a8c80132fac001806917e20cdc5f78009007e00d404a886d174e2a2432286a3096225dc4b8838d008e0e0c3f3850109f6001466d801f05fa2b3c4f3819916fe06f431b83a5005e14ec02b82350472018c3cf86ed14a21aac5c8816880af015c5f5402f80d20e942238637007e3c640028e9317d61794733800317e20cdc5f78009006a02544368ba71512191435184b112ee25c41c680471c0a244417d830507062dfc66d801f05fa1f9c28084fb13ea06647ba8acf13ce3e5c23b852f1fae3d940de87e3200600bc70c8273117a2a3c5de88a908c61ad45048057046a08e403181451b1e300c51b89c31e422cdc3bf8a15061e0bb412582d70aae3fec1858fdb13fe3de47b48075156d018e1aa876d041616f202bc3a5022a12c400f8019065a1d2401b896d1716052c49b818303e6029404484c9124216bc3fc88c510420bdc5574047964e0d64162403597e2000c5f5833710da2e9c54486450d46336c19681bd0e1e00d40348bf100062fac19b8009174e2b3c4f389e910da2a2432286a319b62dfc5bc81bd0f2e2c9c3bb83510c62331c58a8057167621340bc8a3b0f02021408f8666806b1fac0c4897d126e2c4c3d38034807f01a45f8800317d60cdc5f78ba7159e279c4f4886d151219143518cdb065a06f402084ff04ae0eb4047803f0eee183410782c480132fc45f5886d00062e9c54483370c8a1a8c66d806917de2b3c297832d037a13cc63587e70e4e00244f489e7147e29145248777075a1fac02080430436062459289370c12183c4128b13171606dc3d3838d0552030c1108473126612bc25584330eda069c0a18208806b06e429e8ae1116a2512004c19900072fac0018bf110da0eaa001c06917de000c00f802105fa2fc4004852d006a01a41d28637001214ec1ba8bef026218040018019003e025430b802105fa12c45f88beb10da0cb40de86c50d7a1d6c55e8a6b1512279c12b897112ee1f9c1c684fb14a2011c1c6853b0c020cb40de8bf1164e0d645c583e504020ea42bd893e808f32bc3a481fb01ce26fc01b8b8b031e20640d18aff0c92029449087f8806b28e40ce8007198202944b9400997d6000c00f81b100d2008417e83a517e221b40178beb0006007c5f781b100d2008417e84b1074a18dc1968bf106ea002403483a50c6e0dd45f58bef0006006404a84b117e221b419681bd0d8a1af43ad8a6b151227a44f381a912e225dc3bb850109f60e345288caf0e921f5c5c54009947212640ce85bf000e28a43f384a70cde2e4428084fb0a3e29440048770805f2fbc258832d037a2fc429f854109de001c51489e913ce1f9c3bb850109f600bc35586bd14d629444b8855f0ace07ea017c66f09921be4005c0370e7100263b6836a800f2fbc04a886101021f9a001c0690012011c7cb8035000600bc3628a39032e046c5f78447074a3cbc7b28bf117d617947338005037a1f8c749801d0b860e24254841512ca14ec78c841f2006001c29d84ad074a28a44f489e7187a20bc3bb86930d3215742b1851f0915001e70c800b060a3124231800717de218448940079fce2fc45f5886d17ca364442a8ce714522dac34088bd1fae2a3c003402f80d200243628a39032e06745f78bf1065a06f410282fd0fbe00f4593802f0a7e14ec27787cd10c2131a017c069074a002436284990b7e18dc1ba8a39032e081401e802f037a0cb42bb876d0c1e06344d940079846001a004c069001201645f7863700a207a407388cf17e22fac43681bd0c8a2b3c54289e913ce30f41028197100a28e460287390d561af43bb808f012e2c9429e836f0c120d0c432400980d22fbc1d2863717e22fac436832d037a2b3c54289e913ce30f438780090fbe08143bb803d0c0204c429d802f06ea15dc31b835506861db43b882ac808f01a45f7800317e22fac436832d037a0384279877b03a210d402384350a260f443bd84f3074a18dc362882f147212b40ce819703e60814047803d00a2018c08c40478a5e011c39c8645159e0854047836f13ce1ddc04b406380c6014a023c637100a0e945f78325008e0fcc0288964808f2fbc1e8877b09e618dc19681bd17e2014c0238237007a10942148063141e023c0f9819d030616dc11889b30b82183c3b6404797de07a41028c750b6e04b4350819d14522c1a01ac1b117d5000e0398069074a) (ReplayFast.packedGroup 6 0x2fa44c681a302c229f4483835108fe0094516407d81ce2fa200cc01901ce2fa200ccba717c6000c37b801917de2fd41b9810d17ca03d45ea85eb0bce17c437086ed03962ea465186c500fa2f945f183a30b76170c2df80a90a6d01f603e825f011a253c457407d83e61e245f44031807a00dc1c8810a80331bdc0dd8ba9174e1b145f48123021a328c5d48ba717c6000c19481bb0dee026c0e181c517d2039c362812301022d6451489e71eca35fc53e89071e32156c72980d705ea1f8c70c8b6b0f9e1a9c23b8f970bd6177c2f385f11eea3f9c00c85f10e350066018801913ea12fc258807d1cce1dac60988a9183e04fc442804b0f1201645328d8f034a06dc2ec80e51d2604ec50a833b1eca3c640538d8f0bb233b436e813702b22f2c08380c305620e9420180be80632fa45f1809b03960ca40d681c70f7e166400e8237152a2b0c365818f00620d4454c822a827f1e8c09f41ad8fd206b410240818d3e135404082d282471b840918be4838b2f8c0018307190d070e5f181cf17de0f240e184ef01ce2fa20e1cba717c6073c5f786c50376179c2f58041038a070c1948ac4839f1b145d381bb0bce17ac37b8be3038a070c07a8a5d17aa1bdc3358a9117c907162ef8be30652063454a8be8838708141ce81e90b7506ee5d380ef17d106e61d187a281d703ac14d414d829a13ec08c41b78f82103a0d8c04f035b0e7453085ba8357274c52e832a834f1b8419e412397c6034c1a984cb0c52048c0738225072226ec0f98c3b0f1217a40d341a997de1e4c3e08a29038e0b4a0d3c2eb17c5066e314855312a906663148be301b203742778a1d12a905f65f182f317ca2f8c3e0817d038e0da20becbe5122a1f0453e8b2f17c6026c1948793038e0f940678481103a1de444c412b9b1e2f94729814115ce1764167817c823f097458140739ca6304c039801281e3300c08f40578fde240c0788a0900ae04aa0cacb1f0e0e27b4495416197de160c0c6871e828f15bc489407197de058403841138126051c089409797ca024c04b81470d5d064e5f18b0b10ae070c40287de8313038407a418595f2302c5f440e394ca21840718b6883072bec3e286ae80af2854072805683030b5c12540578fde3dd402b400380062fa2054cbe5126202a41a284b682eb307c5ff817482f72ca459381c882f30b5c223809082ef307c59b817594121dfc0bc405782ea05dc02b4179942a04ae7f384470255015e7ba8f6317de1dfc1808057098505d67b18b370fde3d8c5f7877f060205d42604171926e25bc3b4416d8f8a26b45f2416994fa0f945168793056d059e05484f715d5056e31385aa82b33dd423b852282a32f9406989f081eb034c3e280f517c9053e02d8408829712c4264410d93a62e32085c9bb03e5041e08386d1021a042c12541458da2041c08682ef02170b5c08584471ff1050e15582f082832c6c09dc48d19762cca09bc2ff0dc904ae3a0830f0255002679680088257040c048817a823f2c6c009408b889a097c045411d97d2073c0f54017802e0714168411597d2339c67e410d9ffa0b62085cffd0a9902467fd8090820f3f747f44103a0060bb2078c0f10611033e63d8be2819b0334067403b801e00ea029c05317d903ee0b8827a819b033437840f78d1a0d72030c06117d100d600c8034819b03345f440ef803e006c0cb8c0481db02140f940e78aa6067412e8180813f2fa425584af047a027a072cf7508ee1dfa067cc4f0fc5030e7ba8af2817f2fc41b68497105d02f621d8ad2816b0e9431b85b280c306f40304073897e01ca059c82d0f4502ae5f5834b04aa1d0a04ac6f7012902963258ad0812b06f435280bd07b6025204bcbe5015226dc505409587ba26f4517408f8c12163c2ca812b0ba60812044c1bb0309021e19381bd03fd02165f6863700b20f5c146407d8d8609541a581a105962ec203bc5ff03cd01d602c87a280e71ecc076407197de10d434f809913520812034cb270f99015e7bc828916f5011e1938cb4808b2f941a980e5057100fe4fc8204806b2fac1a68255003e008426b8c41058500be34f850c8027304c67d82e8801308bc7b44007855e0812001c03517e2000c19681bd07562e6c1374005873e13ba001c009000600140098a0517de0d2c19681bd17e2021c055803f063a03740038a2912e600bc3f386c10d5a13ec28080fb1785001e01f80030012004c502890f06962fc40038acf03361b145d382c0807f000c0098bef00122814055834b037a2fc41348007145225cc3f386c10d5a0acc0f24013806a00245f7800306960cb40de8bf10026034c06e80d90f8a2f944d6803f005e19fc6058a290f8a1f7c1c88399071230f44eb8ca90d261a641b9851f149e2944532874901ee11c201fc003001200d400987c517de2fc40698be5135a036406e832d037a2b3c4308c610d8a00fc4878acf0d8a0d2c0de8cb3008a005c0cd8269071e040a022c8cf1032128c523884519d500fe605803f033609a45a18097122500fe1a588cf0cfe128a017c9e713d22c9c3bb835100e22c52009c005000606f41a5867280130cb40de8bf117da00244e98013075500260048bed17e200bc06987c5019e2f92017c003000a0d2c0de8672802727cc137400980122fbc5f88bed06922cf419681bd0026034c3e289f317ca071c4f489e70172)))) (q (q (ReplayFast.packedGroup 6 0x50c1558be51b1e04543e786a7004a29f45f181ab17ea002c60784d309ca13643dd88b70b9202c4088402597de3d9423b809b19921a7c733876b0076139426c85c9004900ee7cb8d7f0bb201cc454817702563a4c05b81a880572e9c5f4800700322ea401d86c500d22f8c0018c8704be1a7c04d818d0d4a06f419489f300ae07a404880370056029c53e8be506a6121c0f880a480772fbc4e98bef17c606240c6800717d206f400c8ca3164e297401d8007164e2e9c5f1818d17d2006465186c509a6018c00584a9040a201442b403b8cd629545f28373079e33ac45788571626211c61889790ed2184448d402f915e18445f18003037a1ed40c4818d0652246c38789191405002e2728a5d164e2f8c0c481bd065214fc675870b0e6220dc423872d005600ec1db8bbf17c9001e5f487e3037a00645d38be300060ca47298ba91eea2e8c65186c51c0a244406b82f5008e0954733804b174e2f8c3628ba917d200640238007005e2d644f9825d04be002a025cbef1ec62a044e98fd718161c540c68f190096274c0c48329003e008403184cd172e043466b84d509a6133c44681b9157d012e0f48091006e07243a48b290c1e08cc3878b4b073a1e443aa88571c3209cc5be81f70b0a1f3c3b5820d00261b5c353804b1152039c26c84e509be172404b40e79f2e29640bb85e3154d024612f81e30f45018e001809303120ca403189d3021a2834457891880c7044c5f2400b8d46002c0de8be306520634563805703261c3c604400b837a2f8c194818d00ae1c3c073800b0e91015e001809b06520a6c258891900f2018c01b848310c20462017cca3092e2e9c5f180030122063404d83290d3e0a6c0178f19008e2fa40de800704f209547338ba9003238143f18e530d8a033c79680fd1222035c65682f50d4e17445f184f31f2e0b1c3b58c131152015c55386d71c32161207ec79113a61c9c48987e7126e2f142af819281cf2f8c34f81bd06521c3c3f58749084200dc01840cf97c60ca451c8b91032e1faa048cba717c6000c7298e051222035c02382551cce2fa40de800704f232b45d4847719463dd400c82f50fc63f9c5408e1904e63d943b58c1306422c7c58581ed1d262b9c3548c1f019e13cc27f8f971e32111c2c28b370dae039436e8a15026e0cec0ac86cd1796040c0488180819f2f8c0de849701360ca40b0400799460364256839d17c6026c3518b59019e2f8c023801917522fa45ac89f3095a0e740108023003a026c12e81bd06521b1421a8437119e00dc053837314fa214424f8be5027a012c090814d090e08e40038be316b227cc00c832919462a04041868b163e25e456486fc800f00bc00383f501ce0f7c14283e081cf2fb44d58430819f20bc26680ce81b32f8c34f8c3d0c75033e1c48474808f2e9c6518ba917d21b1402340a996b229cc266882e81072fbc27f838514662cc424b4047837a2f8c0018329190e2fbc0c489d3008e2f8c0018c8717de06340de8329115e193c040803703921d245948a8d10ae07dc105820d063a0c7c02588d909ca2e22023c0470006321c5f78189037a0ca401b87490e1e024c2fa8083022d011e054810d17ea22e45f28373008e2e5c46c8b251519030e4938721016902fe01e8237010d02a60de8be300060ca43528c0b031a0a44045873903e61e0c1d185c503d22db44e287d50a12145434d877081172f8c0018c8717de06f4194808b0c9e1c3c3f581630aba16041c98804812f12d441740818e7212a202bcfd715de3dd402b407d97c62b44018c003006101060018bef11de00c664383830f450096070800306522fbc04d84f3086a1a7c14d811901fa230a00cc041004a01f427a8bef021a2e9c012807d09ea2fbc4e98ba9003202043628be917c606341948b2d0062041404b407d80822e9c5f1818d0a76020403e801903760ca43628be9095200c40548be514a60d4c1b2825f187502a6001818d065204345f78c870d3e1e8c48c843c80832e9c040807d0d8a01045f1818d06520f741ed8291027e00c45f4404180322cb45f440318c0214ec5f18a950952153a012c031004a10d45f184f3013606ec65180a90086010401e819507221a7c23740a98102164c012403195022fba012ca8117de2f8c5d48019010201f40dd83290d8a00941128031015228a442a83650df102a604d81cb0652029c1b98909185e043c37c820512ae0e742a18ad902420c4a012ca8117de2f8c00c808103962f94012817302de00044f3816910c2217a012ca8117de2e9c5f1800301022f944588f191afe2ea400c8a7d120e363c2ad8e5301ae0bd423b8f651f2e01f40dd81cb06523dd47f38ca30d8a2fa470c87e30e7e045473387cf0ed61a9c054817d06a23a4c18a8025177a04ac10188a9166e1e2c23f8c1f01ca2f3c0d18897142a176473f833b0dae1b7409b81591796051406182b110f6330a054cbe317ca29f44838b1f17d22fbc458832903961c7404d80a917de2f8c5f2832917d218a40d3809b03960e8c2a884370f0606c453284fb036e0c4c0da83550ee102a60548be514ca06dc5ab40a98fd2033c442885f072228bc46781f312be017c5a4838d0eae25fc4b540a793ee043a040c07d03962e9c5f1832919461b1407080d901a603742778be5143a00041d189f30f8a29f407a8a29149e2fbc532809b09ea) (q (ReplayFast.packedGroup 6 0x2fb4005804517d1002e5f28ba717c6000c0038bed17d204744878e6700150096335810d0e02244a011c9d3190e2fba00cc019000e2fb45d48ba717c6328c362832904be095412e861f1cce2fa40058a2916b2274c0348bef01361a7c06c818d019e0a6a00cc00317c5002e7298ba719460054005800717da187c1da8e1902860aac3628ba917d228e40cb86371e322f8c1948fd71f2e0e947978f750c7622bc00c8b2903ae06343f18023023600945f1866b15361c0448981470abe16ea012cbe51b22054429080d30a6e0d4c02d81150dbe12f401281f108a500963e7876b0dfa38143538c031892004c57781751ec628047b240199946002c4578ba7002a001c5f6861f0d8a2ea45f48a39032e2f8c194801919d606445f68637074a06344d98023040a07a42c68389024e00945f74023812600bc48c818280332f8c0fa818d004e1ce43ec400b97d22e9c362800717da002c01180290032001c5f6800b0d8a2e9c1d285ed131900a61e983a50332066c30f8be30be21bba011c5ed02b500660d186c51752001c5f68ba7074a091c5f7800b0336187c0118be50f8200a41ec88cf0296167402380150d8a2ea40038bed174e0e941238bef0016066c30f802317ca1f0405d88f717c6026c01483d307b21e8c016819903aa00643c889e7119e052c10a862717462e64651873d08fe06b451d82930a02299402e88df112609141b9803b10b1011e5f18bef034e026c1e983d90f4600b41d281990336233c31381ad14ca224c1b98c3910b2289c365815302bd00ee513809e805b2f8c0018197016a03a407c82a480530ca45f140238a42067a00cc24717de2e9c5f1800301362ea40038bed00160f6436283a50336233c30f86a316b202a4256801907a60f6457d847d0f8a32fa00cc32901362b6403580af00da2f940658861009d002e5d4824717de2e9c5f18ca3001600641948b1f1602001c5f68be90c6e125c21b83a50d8a064401180290a42059c02d82a70812108c56486fc8053328c0058a290d8a2e9c0038bed048e2fbc21b849717d22f8c194802316222f94430810f004e1a94467402397c6037427787a3033a2aac050825a80332fa4651800b048e2fbc24b843b000e2fb45d38be30d8a0f141da819d04b6094405083291555002e0038be30016091c5f78ba71752001c5f683a517c61b145f48e19000618dc729803b1b22363c290866d00b62b642048135163e00645dc81d70459002e005804716b5002e5d4824717de11dc7ba8f65183e091c5f78ba71752001c5f68be30d8a2fa451c819700922e9c5f18be9048e2ea44018b1f17de1a7c66d86c5000e2fb451c81970c6e0e940058d8f0a422b5c336805b15b2102409a806503ae08b2005cba717c605740038f2f1e322bbc58f80151602091c5f78be90006026c5f686371eca3e5c5d483a51fce1b140118e1917d23d945f78f9707e23d0c6bf8bff0bb2039450a833b001605645bd87ef019a2d7c3d68e9280472b644178abf117e090408d802d00a203942048a15085a0cec005802902b2008c5ed404997ca148456b814902a1011e70c80031ca60aac0a1827f06423a4c3e78b2b04e500ee15581150f9e2ef47498b2b1c0a1f8c078402d97c6000c31b83a51e320ca45778bff1e860a2408d83f3018e065c05a813301d203cc4e3822b00da00b2014ce05108e1a7c4a340239c3235fc1144015800e2fb45d48513174e0e945f186c50052011c417849d157e000c011803b001a005410a825f00ce2fa431b8a390092012c0458bd90c9e06f4096855d00a608345e2404b869e0ca40708bed164e1afc3bb81d70632324c268821f0fe21254204842312d500ee5d38047000e2ea4362803b17d1008e5d386c51752001c5f680470036008c2e280c317d101261f18407139900ee5f68a39033a065c31b8513074a00ec3d28caa808f001c5d386c517d22fb40428c37147100a637b8ba90d8a001c5f68513174e189c29d8aa307aa0e942dd8cab086a2fbc22e8b850d460a3c43e8029080e16445f185f70ae20ca4017c02f175500ee5f683a5010a1562017c07917ad00ae027810f004e233a014c0a300520a42012cbed021a29745f288c9029d00660cb863700b602d40798226801301240728a150012056419d800b97961b4408181790495001e5f1802517de026c003800b16420064585884700561e44564880312ce1c045988885006100ae003801900162c843e640259502002e005800717d200645f183291946009406e80370f122f9453e802b013601a4053402b97de274c0178be300162fa4012878917ca00640038b27181e1eec0888ceb148e1ddc42381b2804b1b145d38ba900322fa4003800b004a2f8c001818d0d4a0ca40158015074614fc38d878301022fbc2e281e9012600ec07082910aea2afc14d851505ba13b4027403b97c603d40868bf506e60f3a015cbe300061e8c5f486a503e6193c3518c8717de085400c80070f2227643bb402597c6000c0c686a5037a0ca44d9806117ca009400186a5037a321c38d84ef016500965f78189021a20b4148802504be1e8c04887390ade1c8a012c02503e60854327855d0ada12641d387a90eed009629f85ce80172e9c5f18003031a3f5c0038be90fc606f400c83291ca62ea47ba86c50056006c00e803d046e26cc0ae87b50c1e182478c8e1900c2) (ReplayFast.packedGroup 6 0xd9457b804f0caa08146298aea818f011c0b58b80816f02dc5f180e911762fba05bc057016e2f8c07080c7065229d452b8a65117601c2063c057031604445f582c90226031c31e411381f22f8c1948a7500ae295c35186fb0535044602b88cc818f2fac164805717d220c41a580c6821f27440b88be2807300e4235408181e603e404040f181e206a45f8407180e22f8a086c41317e1042e41d8184814f029c5f1401981f20062083c3290fd5041639b8be280db03840368bf082070ca45f1407380e62f8a00acbe3002a2fc2080c0f9023d03f607c86b28007000c5f140fb9c32009472982aa81f3000c5f140f597e2221c33e4027804e2fc2079c9d317e101260248bf0800b00145f8402d805a2fc2003c00717e1020e0418bf081e304345f8406980d22fc2075c31117e103a66458bf0813b02745f840e799ae2fc2072cc3d17e1036e07d8bf081b32e6c5f840d7977e2fc2067c8b917e103364858bf0819309b45f840c78d8e2fc2062c7a917e1030e2408bf08183105c5f840bb88322fc205cc9e717e102de14a8bf0816b27a45f840b391022fc2058c88317e102be4e98bf081572f8c001825f0c9d02a61be84f0813f2fac5f28799013e198a053c919184d021e3878086814b00f40fa40a3965e1d4c4b34039819600e2050c00317c5027e0d78488812f007c00d838100ed024e21c8bf0812302445f18bf101262d1c4e981cb140e097412f86ff0dee03845f7884f0a2a13cc275809b0e1a31945f4846f036a037c2578a1d09d220aa049c09117c6072c5f8869d17d6001c37b80e1169a1902048cbe900b32fc402c8beb087e2f8a03acbeb004a0ce404d8a6680b32f8c048807500b20102048c9d3008d01d65f18075000e21fc28e80df17dd01d621f8bea80b32f8c5a38047087e2faa027cbe501a6132a013c02713d2279c01289d317de026c194804914522ab44e7811f04aa097c5f5800700b20ca40128bef0136047c0274059804a2ab41318b1f0c8a2b2437e89810d1602e429681cc804f274c5f7809b065201240128a29023e013c4e98a29065200945f7809b0d3e0a6c556825f187a047c013804913a628a44e78bef004a0ca4556825f0136047c4f489e7071a0e0c3d1890500b233645938351129a260437e40598652011437e89811625009e03f8027017e01640ee806880b32064034404f81a61f142778be50706071c38640278652009404d811f0d3e0814048802700160162024c9df17da013c12e800504be01244e98bef17c60ca404d8027004a01d4351800b00b101d602780490156001c131864480b318c40ea881900b208aa027c9d317de00945f183291559012601289d317de2f8c04d83290126013c01289d317de2f8c0028329155a274c5f780bf0722069c5f6863103aa026c514825d04be09f4661861f08de0e7c1bd807509f60b8416e8079009231c2049c69f0535012628f8a51009101d65f7809b17da0e44102846d06f601d4612404f804a2fb45f1832913a62fbc04d80050c62279c514852d155a273c34f811f187a13bc131825504be1e8c5f5861f041e077402c8a13008a001c29a82050816010c3c5821909c2251a002cbe30652274c5f78a29000a1a7c0de8045126e00c438c8970800b27a44f3802513a62fbc5f18bed14522c2c1a88267012622cc5f58007190e2fbc25881d717c6026c194802504c6097462a8941053611b4532850109f60b74172807917220e345c5808704722944027876d02ca12940028312812727a44f38be306a202fc4e98bef17da024c131825517d6001c00a8c55187a0812049c9d317de00946438be281232f8c00a80aa81171f8c5f440858006019431f86a3129d02060328c990c7d018e0318bf080d701ac5f840738136000c19384f50d3e047c35981cc80db034c0b6406b84c60954031864080cf082c10985b680cb2fc413182550a3a018e0038bea80c3081c108831a80b720ec0c8805080af277c5f8405384ea2fba028c32901b5013e2878ca08097147430d86e2809313a40fd403988de1fa415088e8806703841e6803903a600ca023cbf1000e202a022c32902f500be0178bf080772fc44f488870c8100be0038ca6805b274c54d402b97e221fc00389d30c81005600183290136005434f80ca802b001c131802d00062fa400a81d300b200ac194809b001600a411587a70d1500b6351836c802b000c3d1825f17d20ca404d869f0f6e00a4016800306521a7c04d818b05360b8c014800b00562fa40de88c509fa0052016c6370e7205fa015c0030652026c00f801b03161a7c556800b005200ac5f4805903a618dc115402b8f460e0c278401584aa098c00382cd002a199a011c02317d100a606280c10535009e0608025018a1a7c14d402580062f8a011cbe30006026c194869f0016032c0c381bd0536031417c88c4802b2b84589400b819203aa003cbe3002a002c0038bed01ba00dc5098be8802b2f8c0058ca3004a22bc5f1800b004a2f8c001801504be193a00ac023002a2f8c00183290016009c00a8be301362a6c5f7402780321c6c54d8bee804b000c4e98bef0e361e8c64340238016001c5f2889b17d100663d1895303e5002e5f180190006008c5f180030652006400a8ba9000e2fb41d28ca30d8a22bc005866b14ca04340128bef02020e2404d8b03019613bc015400b800e))) (q (ReplayFast.packedGroup 6 0x325200ec01d17d60f2c00380350a39007600e801317c9007600e83cb02d500765f1802f003a000c3e187c117ca034401c802104b2141450e803b17c600bc00187c117ca034401c80210792141201dcbef067e025c2ff838106ca00ec143840c80770a04141858e80732f8c3e08be5005e2d1c05780c90cee2fbc10b88dc80432f8c36181a100061f045f2835b00f600bc00e853b02d61f045f287c3005e245c2a787cb009a04ba00ec02f003a2f8c3828082803b008400e838700ed00de01b8be2806b200c5f1402f800a000c05787c1008e2f940b58be88033001450b802e80271f0400140118026006452e801501e6235c0388be5008e22bc05580350032004c0c680f317c6297400a88d70076017c46c8b0b115e01140084019802a00940098be3067206340798059000603ac46c8b0b00ca22bc02280ab138a004639c8010802b2f8c0de801517ca01440098064802b004c0168025002606340798be3017e06f4352833901c202546678beb000e00545f686370ef600e400c8871007a18fc042808116e61a8c04681e9059a0d0c1518011011e29bc0f987a5162603fc0548ae1020e1c3c17082e70182086c08783610f321384285403d800e012a00ccbe3199e2fac0038013031a0ce40408013199e2fac0038be3002a2fb43bd8039031a02fc0de833903d200644d8831b09ca2fb431b8223051900e60798be30e7202340424019800e004c0798c94802b333c5f5800717c6004c0c6833901022f8c00a81bd06720c6c4d88ccf17d6001c04a801301e60064351863e80332f8c07081bd067202ac00c873909ca212200cc18d17c602fc0f48013002229bc565838d003229745c54019837a2f8c19c818d010e1d240848066802b0194009cbef00e60012008cbe316521f5c05281e8801f2b945f1400d97ca0d4c027400986520402002c00d17c60054020818d17de1a7c0088b0100de3a4c07d8e1917d23e5c5f7803908ee3dd45f1800f007a03e4729808b001a00547b28a2b14d21e8c0358e6706f601a400280270a72381413986bb0b0a32b43b580f71fce004c0a086d7183e1b74004401197c6003c01e80f9001a0ce45f7809b002a063434f803101fa006400884f080732f8c007803d01f2003419c8bef0136005401c818d0d3e00c407e8019002213c201cc07d0d4601fc5f1806d01f20ce45f7809b002a2c0402b8be900d6010c01c407d80fe2f8c0368339190a098c03e831d00ae2fa43c88b5080ff06f45f4407d91aa12e2037c8d900dd010e07188d912ad004603f829a801f03e40068be306722fbc04d8015031a1a7c018829b0e1a25c40aa84fb0a02003c5f48be3067203e434f809b031a0a6c16d81bd0111003e5f78be301f2063434f800d002a026c19c803114ce2fac003800f0e1a0a6c03f801117c6010c5f1886100d1010e5f280d317c608140a48ac28023021c5f4400f990e039464a400d97c62fbc06e807d17de037c5f48be301360ce407c8a6717d6001c64382630d3e00345f180dd01f21a7c0c68037067219ac05c80b501ca1ddc0538086801b2f941a98be517c600dc008800f001a190403480e50086311a044c0f90d3e06345f183390136002c100860917d21db45fd86350a7901f6532810480e31f0401d4063990e026c19c826314ce018c3204043837e267200acbe317de03e4643825517d6001c1318a8880070054021800317da243c5f4406f8006010c00a8bed121e2fa200acbeb000e0f2c28e8beb00de000c5f68bef002a00ec5f184f306520384038406f80760242021c03b01222f8c01d800317da222c5f4810301322f8c5f4888b0006040c5f6803b0ef601f430d80cd17d613e460e80430216022457c8841107e139c057818d17da144c0008449073e138c133810d15e203d455f806f025a1c3c10d84e1021d010e4458be900062f8c30d8beb015e2fb460e803b09f2139c066877b16122a343d381f5014a010c044800108920e7c2718ce100ba027c1298092813f2fa4121834b0cfe01ba04ccbef0d3e13cc5c389a9004606f43ef4089811207ca03ecc45007602445f480a117c614641318057008e2fac51186a301d206345f7829f128603344e58cb106e62f943d380d504ca0d6c09c8cc480eb2fbc04d833d02ae1404237403b80762fa4001818d009100ee067803b004a2fbc5f1809b0672299a01dcbeb008d000e001803b02d62fa201dcbe900762f8c1e5800701362fbc28e403b97c60ce41e58007007602bc14e8c9480770f2c003803b107e21044cc8640807702dc01d8be317de2a340fa803700f900ee0018be3163e0ce404e80990122033c5f78075000e0f2c0238a890d3e00ec05c8b49199a0bcc52f82d317ba29944b88a4f071a25e437e40758006026404880cf17de01d45f1409997d22c7c088816a80072f8c5f2800301ce2fbc19c809b0226031c5f48be514fa039c5f7890d17c6071c001809b016e0ce400383cb11ee1c3434f81bd013211bc094871914ce027c5f7809b0672063440187df12de086c078411394ce2faa088c0071616011c01d80b904cd03c61b38946818f2f9453e80e717de24345f181c7067206340298be90e4e06f449b40b797d22f8c3858091019e2fbc34f809b17c203bc19480b715ee03c205bc0b717c22f8c385832901de02440678bef0136031c5a3869f01ca2f941a98be317ca) (q (ReplayFast.packedGroup 5 0x2c5f5800704c61902000cbeb000e002c320809117d6001400880010166003c00680d717c900465f18beb002e02440078be90d4a07cc10780bb0796098c4d8800500161a5c00882df120a0ca448f80c512ea005401980610f6900565f18be901222fac002800b0d2e004459380e106521bf2007c015002e003a00acbe900022fac1e58091000a002c34b80b10eee005200bcbe317d6023404880050016001c042400f97d21a94076400d97d2003c00b800b17d61a5c0068be3002e006402d8064801b003400a4019801e2c9c585400f97d22f8c00180d303aa0d4c007401797c6005c00280190006098c625805117d100660058beb000e190200bcbe3000a000c4138be880272f8c5f7800b01f2018a007cbe300160ca4035831c80172fa45f180f9015e2fbc04d800506522fac003869f001e086c0778c290316032c013804904c6004c02e800b041e0154428899917ca0dc4410889f06cd002e5f180f9168e02bc007818b17de1a7c194809b019600a43db8cdb00361a54005864d000a007c09881d50f460e0c29889130bf213ec4c4876d1369004e5f1832901f202bc5f7809b001e062c34f8b4719b6006c34a802900161edc32680cb000a04c40ea801317c602bc5f780f90d3e0ca404d800f0196098c0c58b4719b6006c34a8029001630a400280ef026207540018beb000e083c06e899910422abc33286670dda0bdc64882310c3a2d3a009c7a3070614c448985f909f626243b68230801f06340578b4717c603e45f7869f0652336c0028601152a0e441028971123200c406e80370df1003600c80108007000c5f44009819600fa001c003002605ac5f24003805e000c009801d001e00345f18bed015a2fbc011809b17ca14841c880bd001212ea007c00317c2003a006c00d17c5003e00b8047015e2d1c017801d00262f940778be30a7600945f7869f01360ce40c6800f0c020a6c1c88c7510ba01d416e8aeb09f61494636401d800e0f2c55a4017802e004c5f24017805e00ac5f78c5f002e2f8c01781c1067218a400183cb000e190405a80b90e7a317c0158bef168e0074597809d00422f8c00e802f0382024419c8b2f013a1f2410e874f06a601741bb81ef0b5a299401a40219332315406180db034625440f787190b5a01d44b8897709f60e34051880d04320d4c61a86bd0d56335200bc021033a154c00b402197c62fb444d83d31336008201ac97b12d100865f1833917da12ec0118bdd0a4202f2001cbe3004a0ce400187c117ca1f0c0158bef15d2026c01781c1000e25f4300818d0d3e321c199829b03fa008417082390fbe0d945438079024a282a010cbe301ca) (ReplayFast.packedGroup 2 0x2fa45f1800100060d2c0028673037900160028bef01b200040018be9199d00165f1800101f20ca404d825515f9000600280010016004c52e8a4c800b00040068be5005a2f8c5f480030f8a0ca40028319001a2f9400580f917de026c34f84d506d21fa40298008800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000804080024000000400010000000000400a0008000000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000804080024000000400010000000000400a0008000000820200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000804080024000000400010000000000400a0008000000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 87, 101, 103, 114, 156, 174, 202, 205, 219, 226, 235, 250] 0x4000804080024000000400010000000000400a0008000000820200000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j8.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j14.mp hpred)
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
