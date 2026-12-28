import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2bb)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c718a7)) (.fork (leaf 0x13224444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b435865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d232463889)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422644b889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b634c6585b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0d416825)) (.fork (leaf 0x1822c457891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19631461883)) (.fork (leaf 0x1b616c2984b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11318f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be35c63857)) (.fork (leaf 0x10c16f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x79072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16629c51883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e434859) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2023e440879)) (.fork (leaf 0x17a2d44a835) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21642b819) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19a2344580d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba35462895)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023f470881)) (.fork (leaf 0x1da2f4568ab) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b633c658c3)) (.fork (leaf 0xea19431845) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4d897) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1151dd)) (.fork (leaf 0xfa1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xda19426845)) (.fork (leaf 0x1762d459833) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x10e1c5)) (.fork (leaf 0xba1542681d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1aa25449815) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23646a899)) (.fork (leaf 0xf61dc39853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021f43d83d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf21642b855) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13623c45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b635c69853)) (.fork (leaf 0xda1ac2682d) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1762bc5588b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b633c668cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b627c4d893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1d439835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b448831) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0xba16c2a84d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16625449883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c434831) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12620c09803)) (.fork (leaf 0x1de2c45782f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21e434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b61742d853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac658ab)) (.fork (leaf 0x13e23c4580f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7)) (.fork (leaf 0x17a2b45282d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1b432825) (leaf 0x124818))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e638c698b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xc217c2781f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1161ed)) (.fork (leaf 0x16e27c4b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61ec39833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc568a9) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0xf61ac3182b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043c841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19226444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3284d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ea1b)) (.fork (leaf 0x1762b45582b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d234464889)) (.fork (leaf 0x1021842f851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22644a889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d439855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c457831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b616c2581b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437831) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c45788f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0xe21a432829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2e45b897) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xf21642a819) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c64869)) (.fork (leaf 0x15e27c4888f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c470881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d633c6588b)) (.fork (leaf 0xea1a432845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ea1d432835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da394668ad)) (.fork (leaf 0x117195) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1181d9)) (.fork (leaf 0xf61cc31833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde13c1780f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc3582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1722dc54839) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xc21642b819) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1962ac45883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d6334658c3)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x105603262))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1722d41c835)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1742d81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc578a7) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718a3)) (.fork (leaf 0x102a03) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023045f8bd)) (.fork (leaf 0x1b617c2d853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10416f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a23346284d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce33c63847)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3a472865)) (.fork (leaf 0x18622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1a233c668cb)) (.fork (leaf 0x1762cc5589b) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bf)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19224444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b635469853)) (.fork (leaf 0xe21b43582d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b232462889)) (.fork (leaf 0x1be17c2781f) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22644b889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c457891) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x19631c61883)) (.fork (leaf 0x1b616c2981b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14224447889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021c437869) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc558a7) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021e42c839) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2944a835) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b21642b819) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e2444788b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21bc3582f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023e470881)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ca19431845) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xea1942a835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61dc39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61bc35863) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d639c71863)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b21642b855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19623c45883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43282d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213425845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762bc5582b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19e3346588b)) (.fork (leaf 0xd619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x114a27)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xea1cc32835) (leaf 0x131832))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xba16c2a81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a625c49883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0x12689c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4f01e)) (.fork (leaf 0x1da2f45688d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca1d432845) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1da3a4728a5)) (.fork (leaf 0x12622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1de39c678c7)) (.fork (leaf 0x17e2ec5989b) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642b855) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1762bc558a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842e851) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b22844c889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822c456891) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a228448889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c436851) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2c45782f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21a432849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0x108159) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3b47586b)) (.fork (leaf 0x15e27c4788b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5)) (.fork (leaf 0x1da2c45688d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d636c6588b)) (.fork (leaf 0xd219422825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc217c2b84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x10e1ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61cc29833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba1540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3783f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc4c839) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21642b849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2444688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda1942682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b63346588b)) (.fork (leaf 0xe61ac31843) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21d432835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x20230440841)) (.fork (leaf 0x1762d459893) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xc21742a81d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61d439853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x15e29c4782f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e6394718a3)) (.fork (leaf 0x104a07) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023045e8a1)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d638c5586b)) (.fork (leaf 0x10d18f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c4b857)) (.fork (leaf 0x10716f) (leaf 0x12c828))) (.fork (.fork (leaf 0xde14427847) (leaf 0x6704e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629451883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1141df)) (.fork (leaf 0x1021e43b869) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2d452895) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a232463889)) (.fork (leaf 0x1be17c2b84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x111197) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x15e2b45588b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da39452865)) (.fork (leaf 0x18624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bd)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15224444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43584d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a232462889)) (.fork (leaf 0xfe17c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644b889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda19416825)) (.fork (leaf 0x1822c457831) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c631461883)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021c43786d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c658c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c62cc51883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e434839) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2d452895) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b21e42c857) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2b44888d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023e478881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d633c658c3)) (.fork (leaf 0xca18c22825) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1d42a835) (leaf 0x107607262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1942a845)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1151c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61b43582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d639c718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1722dc5a899) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xb215c2a819) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15623c45883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43284d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d633c668cb)) (.fork (leaf 0xe61ac32863) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de39c5786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1cc32855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615429813) (leaf 0x720dc1a833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19a31461845)) (.fork (leaf 0xfa1742d855) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16625c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x14620c11803)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1b61742d84b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x87)) (.fork (leaf 0x1da2b45282d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19a32c4684d)) (.fork (leaf 0xea19422825) (leaf 0x124898))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e638c69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62ec59893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e31c61847)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61cc31853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c4578ad) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da3a4728c5)) (.fork (leaf 0x20220438841) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2ec5989b) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1922a444809) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d236464889)) (.fork (leaf 0x1021842e859) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1722844c889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d439835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xae15429813) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b454831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16228448889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c436869) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2fc588af) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de37c678c7)) (.fork (leaf 0x1d21c434865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2cc53837) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c54869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023c460881)) (.fork (leaf 0x17a2c45682d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0xea1a432825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21dc39857) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba15429845) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc59833) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc217c2d857) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16e2644b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61ec39863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f22e45b899) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x10e1bd)) (.fork (leaf 0x1b21842c857) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1b43282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d636c668cb)) (.fork (leaf 0xe619431823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d4598a3) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x107147) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e6394718c3)) (.fork (leaf 0x10317b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023045e8b1)) (.fork (leaf 0x1b617c2d84b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d638c6586b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be3646b857)) (.fork (leaf 0x10616f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x106a0b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2e45a835) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19231c62889)) (.fork (leaf 0xbe15c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc738af)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ec3582b) (leaf 0x128820))) (.fork (.fork (leaf 0xb613425843) (leaf 0x112a23)) (.fork (leaf 0x1762bc568ab) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14624c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x63e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15226444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d232462889)) (.fork (leaf 0x1021842f859) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422644a889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21d439865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc48831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c632c61883)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c437851) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2c4578a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be344678c7)) (.fork (leaf 0xe21a432849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(finish h)⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21642a849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a473869)) (.fork (leaf 0x19e2444788b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1a432825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb215429845) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc59893) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61dc39853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722dc5a839) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc21642b849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19626c45883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xba13425845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10813f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d459893) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ca31461845)) (.fork (leaf 0xba16c2681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16626c49883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b899)) (.fork (leaf 0xf61d439853) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12222408809)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1111a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d6394718c3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x110619430))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x118a2f)) (.fork (leaf 0x1b61742d81b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15e27c4780f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10116f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5602c)) (.fork (leaf 0x1da2f45682d) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a23346288d)) (.fork (leaf 0x1ca19422825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4c821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x20238440861)) (.fork (leaf 0x17a2e45a895) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xbe16c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6989b)) (.fork (leaf 0x1e61cc29833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3a472865)) (.fork (leaf 0x14622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2ec5589b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xb215c2a849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43582d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19e334658c3)) (.fork (leaf 0x1021842c851) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x17627c4d893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c456891) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a22c448889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c434851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc4782f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca29451825) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x134838))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b617c2e85b) (leaf 0x11b806))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e27c4788b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x85)) (.fork (leaf 0x1da2f4568a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc59893) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1121ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e61ec39853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c234467851)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da39471865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21642b849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1da1b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7e881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d63346588b)) (.fork (leaf 0xe61ac31823) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf21d42a835) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xba15426845)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xc21742681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a25449815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235464859)) (.fork (leaf 0x1e61d439833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61b43582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x10817b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18e31461883)) (.fork (leaf 0x1b617c2d81b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d632c5586b)) (.fork (leaf 0x11218f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x108a0f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3746684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15629c51883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x116a2b)) (.fork (leaf 0x1021e43a869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b232463889)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b634c6589b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x130830))) (.fork (.fork (leaf 0xe214426811) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc54831) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18628c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be36c678cb)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e8c260436f968207ec1b7437196761c1c401436f8b2a16021b6c90d135226421aec7210e52099a1aac8290ffd0d4e57787d086a3245c0e6434f86ba2cf21a6c20f0b8d0d2e2be8b4085f30be417981ca863f0c0c18f434995a62aea1a3c6e30ec50d16209840f03a10d0e0048a8b15d62c721a0c8d917ea237219fcabf16810cf64f389e903990cee47488e303a50c964a5894f03a50bae17482eb063f0bf40e5431b8dc627a436243198eda2f643b343178242048c0e8431595c62b4c2c043078b6a15e2178c57905df0e7c1ce81ca85db236c59e41a7967e24b40d3893085d70ba423081cb05760cba174c461010e03c2173c3930722072a138c8f504e10b961b1836903a10b8e7fb9006847308e471842e1847238ba16fc2391c590b7611c8e2a8217042c6a442db8216351a16cc10b1a890b5e0858d42859f042c6a04217842e34ea165c2171a710b0610b8d36856f085c69a42b5842e34ca10cc2191a390ac610c8d1a855f086468c42ad8432345a155c2191a290aa61258cba854b092c65c42a3849632da150c24b19690a7e0b78c98848b0914644429d848a321a123c24718f509761238c78844331ac12e822118b90a6e12e8c5885332cbc42f4297965e1b5214acb330c750a464c48bff13190a2643b8a0885072cd4054847b022509ce48682719352261a133c76d179a1daa12fc6dd0ed509360f2865d12061962124c1171669090e7228e47048321e416b8b3c847338940008e26805b2cd4089802d0231087e043807e843727ac4f681cc80a30cbc0288336843334440f98d12842f34bc3748d3082e3347c5c28d20821734f40fe8d3e81ff339407f8ce68017002c67b8ce519ce05c4005823b049633dc0858cab197633340058cf919aa337a0b8ccbf16fa3302085cce719ca32845ba8ca28017097c085824b197a08ec6578249193e091464781710432086c10f8239042e002c8029003183d002e0058c2c842f085c61d42398482311210fc23918a5086e10f8c6284330864639417184863202085c24b047605bc122824719a2334c65f8cc1197632ac6568ca11946326c6448c7b0216088410d8c5b18ba315c62581711891042e6358c6518ce042c126425f99aa338a12ec25d188e0754624425d8436312a126c6a31669092e65881f5196508ee0b78249193905be125824d0476088410d8c6d18de319c62d8c5d18ae312c0b78c48849b091c63e424b848a322a124c249048e090c63f4249848a3232123cc75000631da122cc8303ca3212121c219047631c210cc21f0432318210fc239043e314211cc2410472310a120c2410486400c8008c1c8487002c6154241842e30e211dc2190442317a10cc21f0432313a10fc239043e310211cc239047640047ff8c1a8477002c6144239842e30da110c2190436313210cc21f043230fa10fc21f04423ffc7fe8c188443002c613421f842e30d210dc219187a086c10f8ffb1ff2305210fc00b1845086e10b8c308433086410d8ffd1ff6305a10dc00b184908666198217966230ba005cb2d184100260048bc5001508560048bc30015083e0048bc10015082e0048bbf001508260048bb70015001e0048b9d001500160028b5d000d07f60028b5b000d07d60028b59000d000e0028b57000d00060008b55000507ce0008b53000507960008b51000507560008b4f0005074e5998b2f169107465988b2d168d07365978b331689072e5968b311685072658a800a838f2c3c00541c59616002a0decb03001506e654d800a83532a6400541a7910a001a0d2c881000d068e43e8006834320ec005419f8dea001a0cec6f3000d066e378800683231bbc003418b8dda001a0c4c6eb000d061e35d8002830b1a2400341838d06001a0c0c681000d05fe32a800282fb193c003417b8c92001a0bcc647000d05de322800682eb185c00141738c22000a0b8c60f000505be306800282db001c305800482d3001c304800482a7001c30380048297001c30280048293001c3018004828f001c3008004828b000c2ff80008287000c2fe80008283000c2fd80008267000c2fc80008263000c2fb8000825f000c2fa8000825b00242f9800a8257171400441118b860022087c5c1001104362a880088213153c0044107891e0022082c48b0011040e244800881db0bbc00240eb85da0012074c2eb0009038e174800481bf0b9c00240dd85ca001206cc2e30009034e170800481a30b7c00240c185ba001205fc2af000102f6154800081770a9400440b98542002205bc29d001102d614d80088167061c00240b1830a0012057c183000902b60c08004814305fc002409b82fa001204cc17b000902560bc8004811305dc0024081828e000203ec145000101e60a1800080ef0504000407581820012039c0bf000901c605e800480df02ec002406d81720012035c0b7000901a605a800480cf02cc0024065815e0012031c07d0001018603c800480bf01dc002405780ea0012028c0730009012e0388004806301b4002402f80d60012016c069000900ae0338004805300bc000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xebe1d78b4087e307cc1f8446d83ca11b22dec20912b6272a2ddc1e5010e0e2c03f430585fe0bdc182827316790e865a083a1060d0c6e0f9831a849b1a6c12641b188122dcc20141af966e06bc5c081b0822f045c08d40c383ea030a2c0c581168115e62bc8b408b07160c5a043c5878a2cfa2dcc001109116de46a8b3c842b08542f145af90022cea2d3c7fd1675167e4978b3e868726bc1a1459d80020aca2cdc931167d0d061a08b3c8b2f237c59e458d91ae2cf22bfc8d9167915f60f9814c87870f0c59f43c7878e2cfa1e4c3c9167d0f361e68b3e8af7079403f457783aa00ca0dac1b5166d15ce0d78b3680f7000c03d41ab83562cda2b3c1b1166d06ce0d98b36854f07cc3624007800e0a9a1abc3571679159610a8b1286bf0d7c59e400980122c722b0cab9168115764018b3a8ab72af45a0455595762d0208ac1151669044e0898b348aa715ec5a045518d622cd22a7c1e50cb115363568b348a971abc59a45378ffe2cea157c7fb16750a8e00485ee848f0abc1518d051a0e33f467d8cd502522cd46728ceb19b2091c65f869919810a8e1518ce50a6e335466c8247197e032c660454996761ff45f18800835b06b459b430986120c3c0e5448b96822bbc2454547930e2fec4c645459afe1de46c04543892e072a08cc119166915060ea88950c66186a29fc77104bd14f6541853b94922ff452044dd89ba31a2151c2a319dd0e9e1d38fca8a730e9c7e44537854633c2262c4c5192912b62568ca48a6b010403083308a6708a45c3822c8a633e945428fa68a5f057c059822a86d73a641b58e9a8a4f373c3f38dd08a433bac4a88eec8a371aac08a4519865e037419845139c160d6c704450d9bba373c6e88b9a8a073a644758e9a89fb25745a644f581e22de407744f390521fea278c6970ff513be19b8b61066513b616485a5097513a64a689491699139e33284e581f22d8407a44e38592164c25d43b18a5a063c27f435b905a2cea152c3b1168107c659b850503e206ba14fc6e70ec5092e0b1829884772cdc0b18279035908661ad8b3c842f1c6c38e81cc82e3124c28484ba82df075430d411d8e2e1c3c0e6410b920623fc0e640ff966a09245b9811c81fb10442068b4a81ab262c6018986801705c4271810b042e09146968219054a0a7c005816f0476092c6868cfb1a1e32fc66a80fd197e33ec06a8c9081fb326465680ff198232fc67e8cfb1942328c07e86a1166903fe65d8ca91972333c66f80ff19e50a7e14f8cc919aa3372152ccd5054a337c67a800b1a1d138e25c8d5682e335ac6b484e31ab205c46ad44e3848a34a416582db056312e46aa42458562138c1518cf5048a0a9467044e39a160a8c6778ce519ce342467e8b7f19f50a8e1228cd519b9091e1108cc4848b088414f8cca84430a8c27184e5048a091c26e822089cb131464b44e3895a329a26ec4dd166a319c31b8c6489bb319402e8c6689b7385c0038e1889b3394c0028e5489af39844578e6289a3134459a8f2709023c92268cf25076e3c9a265cf9b0a3e3e721d3c3a71f8e165c7e243a7874e2d02263cfe7042a3fa2154cfef00123fc2152c29f199e0aa4256823b19550a7e15284c7098a0a7a263c4ad195113166488093192512e66a58b3b0e3e353225ac351039a22844c344af8dce208c3ec44ad994202ac65143538dce208c1a944ab83a612a60fa81d0894f0b5418482b2894b0d1c0e6417d8ece06240be81d289472cfc2518c051265128e4958b3e894307c45a541898ec606243b3449187060de40e8448f90621b843b1448d9dd63bb41f68963167d122e5a08ab9180a2afa244c07500de089a243c57f168112161ff80d3080911fe4eb89d9039907e60fb81f9039511e619b8051098612ec075847888fb00fc0794479815a074213ec81504fa2cda068c0d103a111de281850d169511c659b818f166e056c0eb81b288df0c5c0e8803f01f511b60fc807e88d3142c24a84ba88cf127c24e81ca88bb14142878b4a88b72cfc42d899912022b3c222444b966a1abc0c086ac88930b941984445925a2cfa221c5930926161221fc25303a110e640a8461086f02440784433951e1d8a218c95f12ca074a216c9e5148110ae4af895d12ca074c3c08b4c8533089c5b5822a834f2cfc0d3892d059a0a621d7c389075d10a64d289af1699017602e863916790e962da83a48847246434d898686a324641a8441d96761c043fe441b912e07321d3cfc51f8e0e9c56a8b3e882f2cec4128800882b278c4f081cc86b30d6459e43fd9b0a366a12bcdcf04ae37421fdcbcb0d65046e08d8b3487ef2cec37d880487eb24d459f436f89260dba1f9ca0d17ea28421f8c6cb0d89082e7d7820b1f610fbe249858287db3bac20a8eec87cf3de47bd8a291456074a1f2c11d1669045e59a8b71022d02ae055867916690f7e75e8ed287bb3ccc1048f3487b72a2452643bb9fa20eea1ebc5950af90f5643581d287972cf42968358841f083c7ed43bb841e3f621d5c3ab167d0ede4dc847d16790ece5758ae516990ec62c18b950af10ebe2c9857c875b16640fd857e87372bdc1cd43ab87922e8c1e543a9951229121d3cfc50b4e3f1a1d2c1fb0b09083e7ea820f1fad0e8e577839b8dce1f420c3c1870fb50e4637f8a4c871f1d8c5ee8764870323944738b4c86fb21c45044373897e)) (q (ReplayFast.packedGroup 6 0x2c40e846ed8a022d2a375cf871eca3db236ec84d0b710b8e04886ba84433354110425d85c6011412e46d79d461b5673b8e8c8da335fc3c58d8087572cfc04684130755077e6bf81df1b011b3e77584251dd919fe33f8b3c833b1b74508819d0ed51b167ac8f6c8d87022c13285328d8302ac3e8468b853e1b9c34546bf9b4a36b20cdc6db0ed6066c3ed46bd8db61f640cd876a8d77058411246b58b2a1612359c11b090a0c5a358c12316691abe6e787ed1ba110c677584311dd91ab609d81d08d570584260418587ea061422246a9909e16e2352c09d01851a8e6bf877f1b011a8671982cd1c691a363738a83053e1a2e0bc876a8d1318d459a466d8fc219b2343ccfd19f604fe09c813f03a11a1615381cc8d073b8c77c405980b218fa340ca83053d19fe43b8a810b2d19f654380088cf71f8c0e946798df21bf40e646778db61f843ec419f833e062c3ec410d821a2d2a1fbc80d07ed033606680cf039519ce2888043065d19b636f87d88cd3203437d88068ccf2cdc2b98b830369199659f82c7081e0f32330c715055d197e1578bdf0b5d196e547829e8cb32cdc28881610cb206540d64659966e14440b082bd0afe06b232bc7110e1a07322bfc1930395068e23a80c9089905f62db857f034605f232ac7050e02073221bc61f02dd0e6601b8436814f0e6406680a68ca71c4c5448a40866b0cc45d083348ca31c041f8464f83a60cec43585968c9b27444e981cc8c97213c2e1464393a2190a324ca1b143a074a323cb3703b601040d746458e0e2964526464390aa170a2a1c4950a8510de13c84368c832cfc0eb8625011a0eaa31fc037019e06342bb463b968216641008486875b0eb45a04639968216d42bc8631840a080c0e5462f968216540ff85528c5b00ec23641d783ae076c1a24287850e16ba314cb370a3a0584313c1ab171606b2312c1d703b60742311c091078911b6164851d065d029e053808508d9188659b827902aa06b230ecb41159e27542aa461b807206642bb46198d1e153a30bc3110626072a30ac9db13ba0732309c86f0b71118e4ce8463167d18464ce89990a22010c198460f96761bec406855c8c1b2cec388869d055d182e137822281f303e45b680f28c133d547b746079eaa3da216ecf471e360b72302cef11e09180e7638ee08c033b1c76d45ff9d3e3ad2160ce731d110a8615082c08bfb37546f445fb9baa37ba2fcc4b91b7d17de6d48dbe8beb36a46e244ab8956366a155c2ab1aed17ce6af8d7689b30aac6b844d79abe35c2265c4c709b2375a263c4b909ae370225cc4b9099636aa25cc4ab098e3672255c2cf0972361a167c2ab059e35ca10fc1e500260b9c10f42ab856a0aac6b04033801e00340ea805505f200ca1c1c38311da23cc1bc84aa8be32cec38888290d261fea2f7c70d13a607cc37186cd0d89131657d86d6895b2c2443043a79612206a14dcb0914d908861108ceb0536131468142b584420ad42568cec8417082c1d34539841614e226dc4db0a7117b67ba8f8a8bd73ddc7c445e99eea3e222f3cf4f1ec10b8678882e08bcb3ba477f45e39dce3bfa2f0cee91df9177e7738efc8bbb3a5475545db9d2e3aaa2ecce971d59175e1218e7e847337d411c45d19bee08e22e5cdcd1bc1171e6e68de285b7368c6da400b8016364a165c00b1b2108861658221198d0b2e6618cda85533f7c15442b19fbe3f8a122c2451af50a761228d78801709140058d7c848f0a746b142458b8e0ac416d82cb048e091469545c7853a359a2e2c29d1ac90aa67f082a8841f3f4c10743a79f860e9a29ccfc1074d144e7df853889bb3ef429c420b9f32082a26dcf97041512067ca848089a33e4c240442b9f1e10aa170cf2305c10b7e79082de87bb3c7c1ee84d11e590f761ee8f3a8487390412142d99c7e0b6216bce3d05ad0b0671c82c08473381c11c42b79c0a0ada156ce0305590a866ff82a089b336f426bcda709973664263cd83097335bc167c2ab1ab90ad6680829a8557131425c82cf056a348c67f82aa897312e46a744c599d212b66618cd684bb315c12e42e398aa0972154c2e30552131c7f642a985523fd2171c2e3095a131c7f544ad85523fca105c20b1f5a132c7d1420b84163eda240c4811f56132c7d0448184163ed2215c42b1f52132c7cf442b84163eca170c2e109a23cc2170c3dd1e7d0b7e16f84d11e5d0b7e1ee8f3c85bb0b742688f2a85bb0f7479c424385ba0b7c1218e5085bf136472f42dd89ae39b216cc2d905ba090c72742dd89b2397216cc4d71cd50b5e16b82d90486393216cc4d91cb50b5e26b8e6885830b0416b82431c950b5e26c8e588583135c733423984720b042898e148583136c71142b785c20adc2898e12856f136c71042ad85be0ab42898e10855b136c70f42a185ba0a842898e0e8543136c70e429d853a0b641238d2705810a7625c8d5285370a6c16b82b7055a349214dc4b91aa1097615084ad098a0a7412e829b09b90ede78b8f15076e3c542318f16876f267459f42b3876e120459a40d180020cdc02880d105650bc64b1842a82d72d042da82f0829b07cc0cb816b029913f67758eed091a13f22e1c001114221c442445c183ca196c32c407f83ca021403f45bf967620a427844a78002129a051c1e5018a028c03f443380a6015402e843316790fbe5a0859307dd) (ReplayFast.packedGroup 6 0x86659e8219174a0d6237ec9010e59150637e85408f170ccc5cf83308f13142403b4783814a15ea3bbc0c5018e072a29ac5190a6a074239fc73f1eb91dce05484028ee32034408876d966e064c2b54769973e0f223b0c69d0d3607323abcb3f058e1a7a08ac11316f20452224cb3b0d3a1122015c9df005514de3bc8318805715bc2b18559167600ac0f985370d321a5c59a869d0d361d5c0f981cd0ec222ac2dc476190ea1d7612081b08eb322842dc886f10e606c23abc69d03e61a6c0e682cd0d3e21540ac810c880710145d284028eab2284298469f967e0f345b683c68a6f2cec29b865f10451126099812f08922cea1e5c05b079517c60548404805700ac59d85f10cbe208a310c04f022d17c659b819300861444310456b966e144405d4537966e064c02185110c41137e3ab8b3a8893203432a85a682572b4c561410595de2b0a001c003083e074205dc043035901de17b8448805700ac59f890103e62cec2ac85630ade1a5c34e869b166a073419e85f1167a02ec03b8aef15862b3c455810d0b7221d41208272817715640158b3f12022cec34e81f30d36073419e85710ad61a7c34b85370be22cf459a85c90b9e02ec5678ac315dd02ee0ac82990afa137c26080ed0166074418b804f016603b40e8812b007e0b9438c807b020a02ea086c2cd02e102ee05d810c8be3190c2e182cd02b205c229bc90115a62b0c57744f7807e1c6225ac04d03a10d5605580a906a509ce23d874507fe02ac1a9422781be03a4277413b859211e205cc8750b7102d65688ac2813309cc4d488a70969025609d827501dd01e61488b3c805700ac04885d50b92173c2ac856b0ae201e445784f701322cdc04a834505ee2cf459d808103e6118405a8b3b02462cd429885f106a102d63b486fb0b4d020634f86b1010102563b081510afa0254113409983e62cec2808099167600f405c8751016a00f459d80770ace0d5459a812301fa1a7c04040b582ae15f204cc755068a15f404c8761098202d434c875c8a0305540f6c279044907a623086728113056425d4081807e118407b407996760204044819300f22cdc38a80fd044a205441185368113020404481590af903f659d880d0a9102e60f481ed01f9022659d80b9016a203404440b980ee2cec112827d011209e459b40b5967602e4408854881132cec38385a68103140459d869d03e61a6c0e688ab13d601dc05a807701021db43ac8b3716be09dc2b380fd011207b41a2476d81721d8205ac227044a09e413a8095166e03f41a28707016a297c5418a4c8a032cec280819300f22cdc38a88230c1e157440a82248a0305642be412d94be293205cc08100ee012c0d98089068902de1408224816b0dfc230803f066100ae0488b3b0b92173c2ac856b0ae2137c2858b37017215f42088501025a208c32f869f0d2e2cd438f802b016a02dc3a9822880572cec07f86fb0aba20540a8802b01f1140628080fc805700ac1a24769902a00fc07740b980ee02e42858b370eb102e611382250172140407e435596761bec1aa4765912e16e23a9c75316751d8659d87528ebb2b444e78ac315dd1d6659d860f10451d5e411860c8eab053c1a246b18d2e1ac23a9c8230c1d1d4640688110ae51a6634e83508197032c34c8b348e9f3a0c59e8ea31d4a140c73782c08e9b2bbc2b0474b966a048404f81188e9303c403580f28e8f35fc6c081e703de07423a2c47b01520ffa04dc1ad013615ca390c225014208a22a5c6350a951c7e0928127169519a641486688c77229429844ed8a1213b22e2cb410c76127c2e284668c772d042cc85810b0607fc17345c585ce18ea15ac221056a04a467243c3967e02441e185a5175e0f12298c9b10d2e261a217c463056610bc4c843558d2e0d521dbc1fd03a50b861db82e085bb1c841db82dc885714c421543dd876e0f72265c71f0b890a8635082a085af1a8416b425d8e3e09742658dee85b31a8416c45d78d42175a14ec71f0539091e38f82468557097438f82aa848b1c7c12245f98e3e09742fc44c78e3e097426344d984ba1c7c26c474384ba1c7c2658de889571c7c12e84aa859f1c7c12e82ce856b1c7c12e82b484431c7c12e822089731c7c12e84b91b890b6e00582da89b714c426d420b8a62082a29cc5310a711206298848089a314c426845e78e42179a16fc3b705bd1d063908f4a8e7f1c847a6473d8d2224644c3404b835a012c0d94451967e0b242288385078913ce2798b3a81eb03dc5af80f48d5321c4354473b8b3e2fbc2cd4739966a032408c4629966e010c13c862887073a641c18e9a8e6f373c1378dd087872cfc04885a507851cd657786e70fb1105e59d8417104a2f7c3fd473384ba1c7c167854507f91cc61b2836716951cb64cc89888e3303cc5b580f6845b022c129822c85c7169417142cb967a0dac753400b8e3e0b2c3968d6d0e4e1c64005472d853a002a393c1df1ab11c867a089e51e851c7e68f81631a411c6612382448e2f1a44338854e867f2d0457789df067d1c462a28d5a8e172cdc01b850b0e1305840d6446b88d61132381c3ab0cca07420c4cb3d05da062419d46f795de277c561412999fa04a467d41a5834a284237ac45508991a56348869503991bce02a86f1806e15da0bbc55102ee1532024c035009215da01dc03b0aed06960d28a088ddf))) (q (q (ReplayFast.packedGroup 6 0x9721efc38d07bd0aae43282aa8bf321946cb85f8898f21946cb84c689b3219426c44b990ca365c3a144ab90ca365c25542cf90ca0b3a110c86504410ff66cb83fc8797365c43284b885b7365c16d400b9b2e002c6d18db6841f0f2c10743bb87960eea460c38d1d7122fe6cb8da0917b365c6cf48bb871a3aea2a8c71314ae275444983da87f70fec2a848b99682161c2d58582916f011c2bb48b59682160c5cb85528cf71f8433d48b382ae15f2458c1610b2a12ea454c2571b71229e057822a913f2d0415281ff05dd22766ed8da50bed02ee28f8a5901762cda44acacf01222cfa30ecb41120218722fdc5fb0559222e59b80431115223e4ef848a911b2d04568855491172cdc0ab81ad8a3a06b22a5cb351362152a225c67110f505f6225817c829f053c2be432d8a3a0cb2444ce830c0a3a121e5cfcd15f23f3a1accdc906b10cc61e58b3c84df09bc13581d08083010419844bf89862e1c25f405780ae074235ac5b50d69221e0208076910b1cfc7b8487b9142229c0e6414b82d2052c3248a290a1221ea441cb410b6a0eba396c4610e592206389853c90fb118443e487f859205c22bfc1950afd17f62fe82a08f13074401f87888a470b242c984c286bf0bdc3988b4b0a460d7a43ec03f067110262038b77081121ee2c982c90926130a43cc34507120f3a43ac595045508b60b0822c90e7124c2ca86aa845b09e4116485188c22142437c865166a339c09482ce829b05640a648698fbe290215ac2b510cb32fc0658cc090c71e04748476592161d92355c50b0d5521860b08802875b16d41c4859906962ef41d646b5892617541cb86b490bf124c2c0485d85ca0994398485b967e26641fa485789ea2cd2429c71b054d214659f82c907850ede20f895f076d213659b803d005e06aa41dc1231075212602f883a89233a642488e9a908f0ab46ec8dec8c3f3a6430f8e9a908b194c59d484387fe2ebc200484182ae12ea16cc3c500de0f32156c2d905590a8616c82a0856f0b6415b45d185b2174211cc2d904711fce57787f2876f0edc0e842d185a2167241fc5430a1213fa0becb3d136205f22c7c58f042920f6177834a907700f407c483996761c342df4069881201a41ff4349968224041a4483784020e7c052807e906b148476b46bf9bba0d6429386be8337066c5e886bc8f2335fc3c88d8090633a644798e9a905f164410a482d9412302c5054775933222444c847678c561dd43b3467388c626643394805826204bc34e80988f5b00140e9406b80d61eb23d3c1710a121be605684c287cb022c3d342558262050437c86cb0dc22012127c255049e2d2a04ec09d07c9207e404881f0ab920865288a771499206e09087ac902f1b941534815914a0db2408c8a504e10b666fd82811bf1091616c8245100e35d2122c2451b19201e6bf8d81172235b21c6ceb11d5e0e344828b3e900b185434246b98b522b3c1e446b78d6e1ae40e94803812209e41128b93044520062268459089e2d2a3ffc509057a0cba3fec89b139a2a0c52b8a4c8d270654379468f88c2010c27a421f8eee087a1b7c36f168107763478693039907660ee81d916951fee03580710f5e030a016cb3508ea00b20efcd5b0be62cdc6c48d8b03be35b426b47f9967e26742cd47f7909e042c2dc47f5823a1d8a350c6350d4118de77a8ef70a423b5c300405d8c6e017459a47f38dce2a0c50447ef871a240459f46a190620a7a2e5cdcf04d637421c8ca83072116065a085950b01171e2e585c71b9e37446e38b9b1b710b5e06585a6855b0ab416b429d853a363216cc2451b1d090e16c86a104863a023c2c2d91cf91e0616c8e7a89fb0fb459f84310f0a1e0427e464f8c9e2cf2366c47f0d991e960a187a48d4b008435247ed920204aa3f5c46301ed1f2e0a187ca8c472cfc2d28622821b215408646f3818e1bca354c88f0d511f9e3898b3a87ef0fdc59d464b91fe192a30dc3030c35087e006821e831b014c0c6461f91da124447983b68a83187c2a04495892a0e1c15f84a68e771cec59f465f8cbe2cea3f2c6c90e020a9a321c8ff0c8517ce26585f28fbf22b445581cc8faf2d0423385528fa7058459b42df9e1a0b7a366c1cd023a1b8436640f7807203da3e7c21b0ac11b3636682a68f9b06940e947cb826623dc43a87a48f8b015408d456595be15923e1c86d0d1a074a3e0c4990936072a2f3cb3502322d9408d42e185c2179a3ddcb3b10461c4c157418d818e063437847b3859e12ac1fe81df1ad91ec628887310f150f9659a811916ce0f923d7c06500ce08a23d6c08b09c91eae4e68a810c891d0677a83dd8e823c241ee407180de01d4114406b80d601c411447a980aa0d3a3d3c021003e006421f86a484fb2cec13e85a68f4b11fc42a85b88c0b3a645d68e9a85bb181416e47a3966a11ec02d811a8f432cec37d88230ab91e7e4828389167d1e7645582168837227420d45819682154c5d985808f371a7434d84148f332cd44d8854c8f2f1f5c5eb87d48e1f1c3c54189e314910a2654082888f2b03a40e8406d844a01b411547939b72149c6e18dd8856b335415a41db807a076c0db478f843622ac2dc46a5862e1a9221fc251087d1e36021827901dd0e6622a80cf0731153e48786750a9d1cb601c832e8ddb2cec0e6869b055d143628386ec86b3377c2868db91b85) (ReplayFast.packedGroup 6 0x208c15740638eee072c03f80630e420c5c272494b966a11ec08a49498d2e105a4a2c369043120fe15e883f1287065c0e5447382be0a62226c47308991aa64f386a88aab156c60985548953085c254474f8b161d3a437ca1317b6283a124c06d03a107060e082488bf3335443742a1854217e44a145038a0639ba4a1c5270bf90e8e4ef83a28b1f163c59e491d966e09e42b5489393060aba247c6e70d16067e3e8819f0fb10e8e57786e707461cd4345819f8306067a225c859121105f659e8823166a1a5c31a848f089605f23ccc82305021572384c2ff11251a260a384308ceb19d44a345a1967a3a141b5891c834b09e4384419f942206940cf81d288b31a243cc42a98b421162107c20f055122fe04f811a8feb0cf4082446b8fea14ec0e9444f889e11aa2c7c33b0b1d20162d48ad311691b6e41186da8a9b19c42a6417d967a2cd441489b102f91f863c28e908efb00f40d740a3840a028a2c7c62b05d90a16142858e8db71b6c3f0877c8fb7119c25346858cae1a122c8c591117d18ce5e887da8c272b3c42e43a58b320e241d245f18b6a17c214fc657053e0732211c9a9100a108c30a861303990a7e3198823053d24f604d81d09277032c34b881b166924e65678104905b0a9457c86e710591e4e373879288972cd422587988efb1f6c5e886768ef71dec3be8b4c926f275c30949358442135a497cea7117510ae2158eca845316640488228917f162c38f4897818a129a363c5ef0d8d21764e781048fef26a43ba479395ee21dc416478f809e01ea375cda51b5a17d43c946c78c861d821bdcee51df10ab605485e683d735fc0f58d8084171cfc7ac8f710dd63db410542a19b4a131c2fe88a90541078e0f18006849f093c1bd82ac843f217413187308027004c00a821e8baf225c0a287f68ba304cc0a1878e84ab278c3634243828a095211cc23904850ac62e885d6841f083c15848bb91763b3a14ec29d117d091612288be856f37cc15b48bd9b1622f21afc35f167920de38382ae8e3b1c74497437586ea2cea29dc53b167d1fd63fa8b3e8cfb20cc33e44f189e22cea356ca810d59184e47b8612875b0eb45a046b583f61ad2334c6970cd11e9609987a48d4b007c352481985022062019c0c70065031606288369267274c3728650852b017414a429782c60a5a498c4cd099e0c5a497c633125b208c34046d9966a1c7c36c8b4a92571c4c1ba4739966a1c7c39c48c38cea208c1cd4621966a048c310468784020214112400599fa33ec00286868d7709e435d486590ca3dea2a9c5950aa512e618b824882ef1b944614097904a05da041c09701050a8625c82a091f723ec7bc4929914a2902004caf300110dd641182ae855b0dd421f425d84ba0ab2493c71f01f11aee2ca86ba924b0ff42fa420b9f02134410547cb91561f2a42dc28d000d159e02381d08a2706cc5af856683bf077c45e442b9cee24721ddc5271bb1082e105842b041e144c15883bb0551216645688ab0d991fd642c895f10b51ade2618b830979198e4ca89a5132114ee33189650e7512a620a853a82e707340b987f485070a0c59a43e79ef23dec1f384d509a612a2002c0050d6d045608a8b34923f134c26148c18f7a1efc2cd44f1904a13c2418ce6f167a3a141b588ce8f673a6474d88310f651d3e2d5834a8c0b2304302874e923b3a3414747938f26095c6ec491581960aba489c999113626220d6cb37008606b2212cdf1056d0ede21283b690eb058443a479580c21e52485cd89117924265228c0d14810a3e75188c085070a3c141466b81160b921ebc1fb0b6a0f5a2e0c66b0b81241e4cc876105210dd61ba824e91fb07fc10081ca80cf019c03a8402887b0acc21e89908ad307fc2b6856891f723847bd48f387fa36ba447c3fd0bed187e7758eed0d9e0eda1c6c88f16810b06160861f0719129673c8e8c876f25941db411d823a1292478cedf11df3a8c4608eca846708cc11a83fe91db1a2c0ce489d967a0b4c1b1834e8f2736bc6dc87931b862272475cded055915ee1fe8daf1b85020e041857a91d30b541ff422f887e08ba473c51f149115a6100856911ca072a1ebc9e513be0f5a422c8a51089239616a859c905f09ec41746d78dae23023e6c59502c214743e084ba833b06743e648e38a3a22c233ecaf50cf9238626984d503a1237e3b0881091b7027c2f3405380a6031c30d46ad93be236a09ac1350d5923764f086a891b71c1c09646d9851a0922363c6c70db2214a253c4a70395236656986f6806700e401941158152045246bc9a9114a26423f2c6e30fc902262ca808888b3116410a48d593be2bb409548cf85820e3205cc84f0171233622b832e9057045459a400990560022465c1590af9219e43386dc91270e5c22b81a2825b224c09648c98dc20a9a183c397060d231e59d87070b4d1e1e4e686448daf3a1459e8e6f06d61b5a0b7c63302dd184e42a8612883f3bac20f8eec82cf295c4498a4c80073bac77686cf000610c20a7c167029d111642a84448eff1dfc3c381d290d7373c1378dd08dbf192450983f310d61b7c0e948c582aa15f2461caf7051107d60fa81d28e8705843a148b7806a22da432ca23144e2d323d9c8ed03a5129e17784a689bb13741dd47438b522b3c25d47339b2e21943d945ff9b2e2194399438d871a17fa12ec8651b2e)) (q (ReplayFast.packedGroup 6 0x1adc34f40a58a16210203fcb3b0d2e2cd4065856f0ae2029403f42d980ca0bdc59e426195a218545614101813e029435240658baa04044578b3b04c22cfc2b785590ac6010c28281f300560b642a8846300ca208a2a8c5d5167e240459d86c7052114164578b3b167e24042988b35018a0c7a211c6b316690f3e59a8121117d019659d8423120214c459a81210c1a0f3c06a82870566019407743cf82422404065869b0ec203d430a885500de1d6216cc15702e1098608088af0baa15bc2ac857116761184130808d08260f3a130c02b063e021c1e289010a621da459a4013814a004a080c261020207a2130cbbd11c62cec2ea8b3f120219cc3638290820317544488b3b04c214c459a874f0ade15642b18571177a04040a2814305b21aa40ca88910a622cd406388b70d3e154428242d985b21da435b81cb0d3e00ac4a486a6820317544488b3b04c214c459a874f0ade15642b185710ed215fc07e869f0ce61fdc37e8907087a032c0f9870d080a072c01b86f10f32040407c42d98ade15642ea842708c20f1416c873c8d6f15c43b484130d49141635b850b097602b41a240fd8e9e15c43b4857f167617242e78413082200ac3bb81cb006e22dc1a287930d36152407e82810a0a249a3c9cb3b0cae1e4a130c5d516761d3c2b785590ae217242e78901122e246459f869f04c2195c2098411166a00ac3b487770afe072c01b88b7068a1e4e411860f0aba0a0407c809b0a0a1c7a3b4c0a500251cf604386a58056072a130c9b10e7a1d7a12dc6a504b609845a54343904e0d0a3afc75f16751d3e3a78b3f01221d3c59f856f0ab21da415f8b3e8ed311841e2475f8cae16fa3a7c2bd0e9d03f62a480fd0502026a3adc6e30d091d3e2ac87470aa51d3613c843f0972056c14c474782c211a22b4c9010ad22d02347c281101a1a3c59b47458b6a1d12385cc1114851be623087488dd7240437b406580de019420243c7967e1da41e346bf9b5a372435f46a7803e006404f8345080919ae54787928c4b2cdc28581610c4a063c0e143cb85920f3a1ddc51f14be06ca12ec2b5099635d44858daf07960eec12e4651966a048446d451390ca3de20e1c513166d07060e181c089b302140f64357966a339c09484d88647150c191434f967a0d5c5d5834e8c271d1c2a28b36822702ac35381128c172d043a640578cce026c02b45fb868a1a7a0d2c1a5166d160659b82790e1515b65518aa707e5141e04882790d1d131e148899111421d821fec15b114e06da12ec2b5099635d448584d707fa1bac6d284c704ba22a42fd40c185ee0302245cb4112021e22060c0c11682277c24542a992aa12e213fc5070b9a09fc15441ed82c207b22b4c90512022582299c159053114b60f982ee882f1be425d41e1824a049c18b815f097612f4267850c8183105c59a81e10926030428480530112225a041c0830395109e47a87f6864f109c1e74111899e044408784cd062e0c9c0e84331867a205a0cbc19703320cac041c8fd0eee020a10cc9e9054d07863838753139a29642a9852d0b0217242e785bf166a165406082810a660a042c085d50b92173c2df8b350b2a266444d8a4d03c224142b6896b122610f4468893b04320cc2299c50900a615a4299452d8aba169c3ad86510ec222ac3af8a4c84330b9410f847283c32cd402985c90b9e016c24980c10a5a15a43a7896503c20862299c4ef043e0a64299815f0cd516062ca8493018214b42c089010c16142427f460b959e2b0c57c8199032e182c17785848c1708042534581892614b430584930332065c2c080c109260804253460b8a1213fa2bbc0c70aed105e34b84168bbf022c30545b384ea2d2a2a9c9010c250a361ef85de83c30d9c59a847b00b61cc438f8275051a07844a9882a843f0d8c1b4821e89071a4c0e5421f84d2087a151c5b309060a8a23bc8fd0aa50cde3988477066d1e1e3ef87868f132d04360cad30aa912e621f87fb03a105360fb814c864f022c0614323839607e40a640c181822d044ef848a827b0d6c3604137826e04f40e8426d87ba23c477a425984b21cc20ddc9b110f60352060c493107e03044af84f90b0103064ab8b350376031c06480cb018a11ec2ca849300b614b406082bd0e0e0cac3bb88fd03e6232c0ac816504da1c1c19189991136244c10c898b0216234c21b426d922a0d6c41582d7013e203405b80db0f1106ee249883f0376257c27c85808377255c59a80c508f6124c02d852d01820af4029832b11fa072c465816509720c5c0dd87a304da0c7404f878903a20c9c03d432b8332250a194c2a70ca2058c2604321901a02da18ec31d06421c62136c32906561c62134c26d04d207424b5c999113626424b4c69d0d361d8408587df0b71078610f81e10e61259e40e855c8ff7022c3fd4965914a1eaa4abc69712ad258e2d88b4a92c307ec2da834a92bf07fc100830892b70a040784959901a169a4abc8250cbd0ec628883b083c30784003494d83f616540a6883d8b6a20f241fc707107d25264cc841b087912e659a80c1097120fe4a6894905ee20fa1b0c15f053202cc26040c1818203741b0409d966a048404e483f966a014c29680c5107d25364a48b35129a032c02982bd166a03140e5802b0242027c3d1406780ce022c090809f00e2030a4aac25108e5254e04f82e4929b) (q (ReplayFast.packedGroup 6 0x2d436586e302e22e841948b3b0ae215640318b37002602640b180b50d921b2c0b880cb01c6092c0598317063a0dfc37181f30d2e1bec03c80c503a2072c01f804700f601943bc87f104cd02d63b0810d01f9026659d869d0d360cf416c8b3e80f3032c0318b3710360a043d0406f890a159c211405184ba23aa009c013167e089c2ea8bbd00c62cdc03c806f0ade15642b185710b92173c04c855300a102660098b3f0baa018c59b8b3b01822cf403c806f00a615bc2b181010132229406a4099856626a4202407980f2024c2ea8b3b00262cfc0318b3701822cf406580b50d361a5c34e8053044e15bc2ac85710ca2026415981f3098e248407a40d186fe072a05ac07900262cfc0318b370ade15642b8802b1676024c02980998d36032c34e8783039600043b086550aa60f34198407980de175459d8013167e2ef40318b37044e15bc2ac85630ae217242e78099000201e40098b3f044e2b3c42e407986fe014434d865500021d8434d869d02c60cc2028cb3b01822cf415e850909860bf42ce80d903c20dfc03c8291049a13bc231847900a2022c05a8211013e030a05ac109167a1ebc36181111696040c40884048133004c59f8099159e089c42e409980a6156406880b5059a175459d8013167e2ef40318b3701822cf4029806f044e15bc2b1857101a62a8c5538acb0106065c0f988cb068603f437482910cbe02644ca881d0eba06f2069c2270ded03460b88159018a072a05ac02b00a603140e5406f80a60ddc037802b066e0af45de856f05fa16741bb806f0baa2cec0098b3f00c62cdc0608b3d044e15642e485cf16d60344231845f01ce036c1488697016a0dfc3d385090426130c087824f09de04243ca885b169503461bb8b3b00262cfc5de8b6b0ade0bf42ce80d300de089c2ac85cf01a2032c05a87a703c211f40e840d186ee175459d8013167e2ef40318b370ade089c2ac85c90b9e01e406882fd01ae1ffa068c0d1020d0cde04281ca849f0cdc159824e816b2b3c05a437780c62cdc1bb8b3b0cbe208a083cacf10b9034617e837f0a120af40af80d1098613bc40d810f0212041c2d9424d80022cec406844915a6197c20e81cd0cba09341f181630da60dfa1f1c7c70f910f360b1837f857a05c21bbc5710ade004c59f8063166e2cec065878300a615641bb8aa7159e2b4c1bf869b00020af432a876102e2058c40b437f839600ac0ac848886ef089c59d80b58d361a743fa40138122004c0318b371676208c26f865f0d360cf2009c063166e15642b8801302c602d219bc0c10eea2cf2193cef707b90b662b8855900c62cdc009816310fe1b4c16c87a08133153c04c42d98502024411240798182266403c40b58ea602dc3d0401395de1564009887f044e018c59b8571016a024405b87a084e7118c148425385921e9a009c0130ade02442ac846105920f12009c2270ade15642b18571167617545de8253026609cc3aa88a1166a004c43885d70b722154491846106da10f40ac85090d4e0b62139c063166e15bc2ac8571167617242e78b3d0df616fc59a8377050220340488721064e018c59b8b3b0df617542df813302860514113856f0ac6175c12089990836264459a8b3d128209ca193c327122a208a193c2f708c2206c272846f024e04941618327066d0dde0318b370f410b6618f813a84a7018c59b82530cbe2cec411425380c62cdc59d86970d361d8432a81f3166a094c59d80c503960b6414088230ab90b660488b3505af118401c84f484a7094c0318b370cbe000459d869d0d361d84000875a84a72cec41141bd87e628240de8a791699093e1f185e6844f018c59b85590ae22cec4808ab3122e246459f8227101a024405b81631046197c306875b0d31089e48b89191676018c59b86550aba208a032c55d05ae0d6c07f406380ca15642b881ed00ca018c4398bbd0a1622c4071874f0ab215c41b0808b03a202142bf874f003200ac1278303006a05842858b3b04f206940db802f0df6089a127c0850395089e2bb8b350b7d01ae1288253049e0ddc1bf81d080c70f343a7806300ca15642b8802b01161402031c063018a0c7a031c063018a15fa031c3cd0e9e1ddc24185d505b2010c28880630ae201942ac827907fa01ac0e8851908c6089c1e68507167e24042b78563167607540198b3d05221a6c30a88150eba1fca241c0c50395018e0328279079a1d3c2b785590ae2006400e802b00c61ddc0ca8303116d0f3659a83cc88b7144400c801b110d0f3659d87130b7d0186030834e85b301942ac857105b215c4032827905c50b6622d809303d909863be81d080cb019459f8ad30dd50196164806481fb1a7434d80f5867a07341a885c280ff023407a40698612120a032c065167a01a407e807f167d03f6034846300ca2cf42b7855900fe0f34209802b00d2118c0328b3d16761d3c2b78559078a021c18481cb0d262cd438985be80ff0bdc339406980ca2cf42b785590ac615c40348901121a245c59f807f166a11ec353802b0d3e1da418480fc80ff01a448b89190ebd01a60348b3b0e260dd2034c065167a1d3c2ac8b3b177a1a5c59a82d90d2601fc0e580a516761a5c59a8065167a0b64349874f00fe072c01581f30ec21a6c34e82610a0a15bc2b185d510aa1f7c2e88991087a090449f80688a0b1d3c2b78559167e) (ReplayFast.packedGroup 6 0x2b0c2d181c513f61c940dc8191061e2cdc537841d098a2cfc3f6829685072cd402d828288030b4c06f84008b471dac411459781c612ea023cb3503a20c5c023811688b3014c59a43a1967a0e04214859683bb078422c41718502058c397817082cb24041d04097966a077404b415182a2059424f857c8b432cfc1c485fa85872cdc1618511127905ee0bd85b68b072d0410d8348851f1684302828e8acf2d041cb85d50b050f563cf87ef1681060e54783530e6a2bbc373868b03061af41ea8a148abf23d446b4139868204e21d1c567167d039e59f846101cd090e59f856711f904e659d879d09e22cd43ef88ad0436232409c8b3b0f3a208c2ae88ad0fbe086c46484f1166a22bc121818d00a62cdc397870e84872cec3ce882303f60e8a09cc13904862cdc283825d167d04e60b185750abe2a0c09c84bb057a23f21d1ca830745116623d857688a72cd4348867108b10d060a1814116761c4c3b084728677080447e82bd0f99084e2d48593042509ee59e833b06822a3c315864e816b168c13d84530169185624f88c482e305c459b45ff81960aba2edcb3508ea04622ecceeb12ba3bb2165ce850f0a0b2a2ebc2c503a10b2e74882ca8b371654127443782b610da2b3c46101ad146609184a3807a03ea203cb3f0946166c16687428363010c288845705fe1462055c407036202ac57c87d08ac7159c59d45459ada15142b144878d7e10921a5c8f512222cfc2cc822b890e2ef41a540a1966e056c050822a8ba31c4c2e1ca83149916e603386308b671c4c3fe45ab8bb2176c4448e908b1f2cf431a8a8f0e1a195c59e89b110e221ec2db457783960bbc4744571951e1a82033c47b01520b5403344d7856a135a2b7ca830e26239a2b3c7130b7d158e6ba890a8a9b2cd40ee854d039915663ef841508d9155617e859c8aa304340d143f586061cb2078cb3f07ea2674078405781e61d2402b4307968217543188306878f371c6ee41f58f2207d21e2cb3f071216641e340af8b5222541e240a1814202bc0d943b187622d02298c51f0a2229220bdc17b0b2d14ae0e9867b0cde1f7211fca830f0d08a611f822881af2cfc048859901ad14164528652835b2cdc0b081ac88db1c4c5418a408273147c2848a48811b04e404680ee883b1184021846c84d3229404c426584d2099413482630839099620e826503a113962c988e109ca0dcc0ae81d089cb0b1c48f44ab8cf22322253c2f7094e2cf224bc4971675129e45782ff0a61125e38985be886b10d423184c689130af43a3407f804201fa241c159002e23f42ca806c88ff214459f447d8f82072c1778477857a2392239c823055d11a6085890688cb23f424e82a480770654181803a88bf1f640c187d0889316a42d28595167e24040804377825e106c1bb40b993c202e2221c66f129e251a220caf710ee282a21bc1fb053107d636881f50c2510b6498871e87372cdc0c7891c83370e6c3378af70dce066c34581d30c9221b450a4167951211fc0b3441d8a4a14ac5a544138396150c4594405857e11a21fec8af11220fce28880430a3103c62cf809301e10f6e45283da80f3147c2848078849b03041268b3687c72cfc1c2807087632bb42b04393870a1bd21bbc705086d0db6451893686a318d4547834680ff0c5c03f81d0868720e41a84337860618b2171c27905c50cc62d58962865f17fc3998b3686531fe4166832e8637004c221429d853a35fc12282471ab635645c78d80861f147c535430d82621d6a180c94d16810bd63cc8b3a80a312ac02842d988ee2d02156c1490b1d0a1641e8b4084bb240449c407180e22cfa127c9611681093617b83b0844f11941424009951a002210cc92b167502e647b80b8842b23e446a421395822d02037c39300dd084631987d882270d6c089414d892e053202cc30d00b10786187869283bf04cc2eb41bd803a006430941978046007c30941718086041a088c2ad166903d626080f50365043e40f8b3a821b0bfc457844105ea2cec59e86530602111c17d8a890e2610b44ef8638805b2cd4054802c8213275444641078c4e2cda06bc0d7167d040e59d870712b104062aa8b4081eb012c37740e7967e0b2431140d982c6232206bc2bb0789034e37088c90e461daa05ac5cd0429028e288878a81331a5c4d880d4811f2a043cd892880f31c2c5224071811e104c1e4406f810e028a033c01700220bbc2da83fe80cb242c2a281de80c71c5459d402b8e020862009c063166e2cec0098b350df616fa009c013167a2cec0318b370df615bc2ac85630ae20194307855d050200ac00c801f0042048404f80710116019c25c80c304de2bc4257402b9676018c59b86fb00ca1574140860f122a03142df8013167a15bc2ac85630ae22ef4015809900de02d400d82a900f102d659e847b03a20c5c02783550235026614080c508f6026423d80a90c42102c16982a8813301e404c82d505a6072c18b83550f89026623d8355081501e639a826b08e501be59e830908f60b4c06f80e90f52129a032cb3b1045004e59d8063166e004c32f882280272cec1aa8099044e17540318b370df6004c18d87610d52190c2848bbd0ab203f416687a700021a6c43d8697019615bc2b18079018a022418f81cb08f2118c217836d00dd004e04c8b3b0d3a1a6c19e8063166e1bec2ac8bbd02c6))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c121419787120d142014005832e0012226c04308c20b2420e8ba706590dc634d837087bb042c1ee40cd88aa0334185844c879b35d41e6428995ee19b20c5c8771502284c0c5828889371c6c2ae40298fc200a21a3ce77065e0d1a243c2fd0c610fee3bb80fe866f0b2419b83fa875b07ec1d644838b362d0223bcb37039615fc2c042db85b62d020a1c195166e066459d806308ee1e8434d86e710462a0c3cd876b01a61ca40a144779676065459b88230cbd0d561aa8b3a88e71654154402986d624ba013cb3b00c6009c2ae8822804f00a4013847708e511f615984750ee911de048846112b511ce5a08b3f12020542232cb3b0d2e13ca22fc0130201011e59a80c7008d10ee45782b30876261a1bec05d06f9116613c81610a16076e0c781da82630504098864d052d0ebe0e68217102d0c6e1c4849306360eba21cc50b116110ce2ea898680972cdc285804a88372cdc0c785110c8d104e3d9836b1679102615a85451ab50cd622b8334841735b410541f583ea223a1a3c92f068e222474643fb8396150c052417986c605e2199c73106650f7620d886703990f465a081fb04950ad615a890b117a201c26b43558026152219ac03f06690c362fe8613111d095e4928847061a095c1aa43cd92161c9c10943c7967e0e1438142918ec20a4423184690a222474021857302b613d40458534874b197c59b437d80b61d8a1bbc5d501a906462ea819086e326a4487898686ab36e4447435190461f421a6c4c1174212f21a5cb3b00260aba17cc713055d0b6e47e824a844324045a085950ad1084e110890b117a201c49a420b833a35d445e85451ab624d20c1c2db0415002e00582f90b8e060c10940bb921213ec05d8a4c805700ac59d42ab833a0aaa1a3cea911750cf63c285aa865f1e1474943238f0216aa186cddb11d50a7614e8db2848b09146d842f9848a36ca005c24500150bce19785f485970cbc6d742b5856a17ca15bc2b50995088611085f28157102405542b186962d02156c47316750a9e17c847c853f11945a04297828a0c3209ec13d16750a0e48088d884df064c30a4191870a0642057cacf015d097617984768497217c5a0423982620dda115c147055904260848b4082a305445a0420587f62cd20c6cb410b6a08141cf822a82eb08ac5a0414b801e120a05cc8990171019666a80650e2613c2032cde5056a132c1228b3519ce052c094806502ea08e4212818d065e1d4c6ad422d8baa1c22105c5c70415084e21282388417121c11c419d8442132a0c6cdb31b5e0d620c1cdb90a4e0f1a0bcc2c509dd05d60058db30b8d05464ef860a82972cd46738129055503ee18b80fa82871f7c52641398e1a04e209ec70d09e504e6414835082670d1c371876b02f2067208dc1fb12a9044e54787670a7e074a07ec0910b3207fc28040898936022206ec2c90e5902de5418346801b005400688fd09b102060ad81d1062e128a009c0130d2e2cd2009c0fd01ba2cf423d8e850026277c7c68aef019633540948175056a016c2658245001602dc59f8ec10d2e1a6c34e876104ba1fb467382830ca2085c0f986e51ea236941558db9010203146d8806511f6171c35f8dad1b86044c4c28a831481044e7808113150612a2089ce6f06d60be444e82b10bba11f443583df1eca06346ec8de51ab20adc475832f05961b5c2fb88bb1d9617f477288310bca180c31b82e11df60f742f482df041502de06e8b3d002605d407e847b13be2bbc06586970d361d84141821703e61b94429808108fe058c59e805b13be09743f689010426031405b85750272046c52140b78122058c59e847b05c6092c05b8b3706e2044c3ea82f9113a09ba08dc51f09c502ce059829881fb04cc0a181450026156206bc0d7167d037600989df0a09035e207875681031a5c06586b1009a179c09e80fe80571c3415387b50ab9004e015801300a62cfc2308389018a024406b88fd0656072c04083c502a20d12009c02b167e1a6c34e833d15de032c1aa88230dce037459e80fd0236004c22f40fd8aea127c24e85bb039601a401c8b3708721e8206ec4930dce208c0158b3f0d361a7419e8aef0e26004c22f8a8f1046060c35e868b0296074a009c02b167e004c1d2402b95de03741168013018a240402985530d361a743fa84670b5209342848629167a03f40f986e500560f340e5422d8d361a7419e88230dce117c08dc8230e262a0c37388ec81fb1d8407e8001059a02240e541058b2e03d2074ca8f053d037606e89e713d21d8206ec90101ba2bbc2d48ac281bb124c0fd85b500262bbc0658585073a0e7c34b825d0fda0a5c37380dd002607ec2da8585073a0e7c34b825d052e2bbc3f68a8f0dce208c0fd869d0d361a5c57780cb01d2004c0fd85b50b0a0e7c1cb839d07a20f9428481fb12aa0414373811b058a130c269856c82371b9c41182b3062e074401f871908c610bc26388a103e60c3438681cb049610cc11b80fe81d303a402e8115046e092c1be868481d31f9c3b140dd95062cf423d86211046255411681d101ba01743f3876281bb2cf4169847b0152045408d834f05160a4c11b812701ba03ac07484bf069a1432116c3cf045a01741c78b36852f116419141c58afe104a0c8c4550aa105d64ef846d02ea22bc4408a830e262924577869b0ab222ac4bf830d0dc6) (ReplayFast.packedGroup 6 0x51a03fc07f089a023459d8713166e20340e985a6811b02342548b34811b01fc17b808d0086028c1b3836501ce07a41df83b5077a0aec2308b3b03c21a3c1aa8b4100de089c31887d70292173c1e1871f04b60a2c13b8258811b02342548b34811b2cec59b807f01ce20341aa8b4100de0bdc307854906b6027408184610a12037203fc46101ce2cec59e84e3008601fc2828713095222944f289cd13be1e6c59a851d16820b2420e832d0b26148c20b88b501d6111c1be80d5056602a42da88830d4e011c05f884280ff138c2888b3b167a010c23080e7011a09b45a084e3167a039c59d806f050e14442308b3b01961b1c03f80dd0592124c2c983f0850f0a1c5a085b5168214441e083bf02ea07a41fa8486850f1a3c2a4408d966a20a434b84650902152c1fb8715120616bc3a88287094e0234217426d89c6039c59d8ad3120209b422f8355092e039c4808b3b0d1e0efc1dc81e908760c142f84497892e2cd2271cb3d16762cdc37d880d09c6023c46344e396762cdc40680e7075a0d561aa826c82072cec2f7810284b3144403b825903c5040e11f869b0205129659d882289032cec2c78464858715fc16143bb82ba0dcc05883ba886312941b588ee885f026c29a43279506075419386f08807017429b414988062d02079c42f01e5051e0a3814908610fc6420831e83a71a7434d879b03a50df604788108653252c373837c82771ee419440dd8b2604ec06e87c080d723bc76f87411dbe3d441ac850105c201aa1efcb3f09ce03cc23183f086f73c04083837b07bd104e091841287bf0b841ef44319dae3b0459f868309e614bc30f4413807e0da43c743578ef21daa12fc25f08622bd433b42c185822cd21a3cec1068e051c1ac84e2828f3b041a386d51d822cfc34184f3028e10c2082c50b02c20414355430d99aa339c1058d6d06ae1454388857a800b0014351857a85e717bc17942c1879e104c3a5400599ca084c0028b3484db2d0448086c083eb0ad421641bb8d2a06ea0b4c4dd0582120200dc30d04da05b40b4801b03e9054e760828f1dbe054a027cb3d009e2512256c8a5135e03520bec823167a2a3c0be43cd879a0a72250c7130ae1006e0b6801b10d5054e7608152801326ac00441d38fca15620c5c18b03a51266256863c87bf17a416f888507be128426e820e84bb12641ce825c80d70b7c03542c19eca14e20a9c53d02a60b02035c5030a1a0f7c035820e851f3a0c147453f935e19f229ecec1167e1d0434482c19d060b0459e451b94922914456841489632324434406b89ba12c47b286c4808310fc035804089fb3e0424044e385c20b7c271442b9cde10aa271c8850a36134c250853e879b082c0ce83cc89b73e1c27144b19f0e12c2240cf870901134e7c284e289433e14258449f9eb21822197ce79065d0f7e7c684da86b30f7c27e42cb85960d62194c73b065101fe00c807e888b134c59d4323893e2cea0c1c42503060c8a204c9a910f6261a1f8cb3f15c211120e6c3f1039907ae6bf8d8103d61282194c3290b3d0aae1558408833f1b9c57a8833033d0fb676b83ed0d0514ae41189cd0e26123a1f8c6e107e114561658dc289931b9c547876e891f2a0c247448d8cde1f8c3cb447995ee1b9c411852a880716242d6817485e7190c074406d82c21654036848d11c50bb618f8478859f017417642b58a2a12ec26080e30992074212bcda51ab20ad46d68b3705e60b3c42387371b4a095c42386af080514be76f801b11dd12362eb815f0a5e0d32229c4150a79104e1ad837c864f017408e425f8862123412f430d9b4a1b3c20f830d0826172c001417d966a05f4229858e8337208c4e6819a851f0a3c76542c18e820c9c36782c10c01102615b84088787010c3d842c7858e0f0a268c36910f90ec65a0890d13be0ec21e5c8f5079505de4f18176888712dc22143cb95ee0f2a258cf8d09a1110e25884ee879721dc4d48442861f164c1e5429b8c7a0a6c187407f803e01fa29fc4dd041d051e76f814711dd0aae1098727055514367b285ec8a073d6428643239d062cf42ee8503064514e63038f828a371cfc2f5450d8e7e3dca280cee51df513f677185e289e73b8c77d44db9f76136a271cfbb0a7113767dd84dc89b30acc1ad851a85230a4459b43af882a0eba24dc49b16750ac648682b0895705040a284aa852f050414b42278b92089a254c4a916750eb61d68b4085e70b2c17940b58a1e02d2137c1ff04dd08e634e8238805300a424e42cb856a0b2a117c27902c2022c117446f901e296c2b24085810a11ba117c1fb0b2a08ba15fc2bf0c610aae155890a820f0f7c2f04045808a041a26bcd5b0569027634b80cb0139134e34b88250cbd132e16483f485db2cf42c68bff05d9125659a89b10a9901a624a8068821b0e1408686f4898b1ee439a41f583ea17f2113c50f044d130e2ea889101310fbe5a0838907dd02fe05f8630897b18a43a9425984b20b92201c6d10f22100a254c71308c9123624685d909510ea638983a889531dec27e42fb85f612a224ece83167a1f8424e44a98086147415e88cc8947229433140059b860b2c00288f2851f39e4746828e893f20244b344139ba21fa46e7416d804600842484147828e0524209416982d205b4209401b8032006c248449d925e140c1a344038f5a184a121cb3f03fe)) (q (ReplayFast.packedGroup 6 0x192c2344067967612f4004882300761b6c3738af7118608442468b3b10461c4c34687c30aba137c23c87b5082a0ebc4258764801300ec59d80090e2622043cd82af0949002600484a91669002659d8713167602341578069001212f434d869d0f362a0c249847b019612a405485b50c1e2cdc05181e1167e16e4285806707aa23fc0858165023a1b8c14b84fb00ba1dac0b1842303ce070a033c00900d22cec25e808d0c1e2cdc0f0806700760abc3fe849300260c1c2dc80a3167e1574541847b013a032c25480a90b6a25ac03784fb01560e7c2ab82ef038a02940a786e9080201aa055cb3f1332203c44d879b1042004c54185b50e8a1dcc0ba82410b52077c29d876102661b8c12a829703921dac17888c080df2cdc59d84bd0076002404682af0d361a74285806901462cfc4cc81e10b721e6c0098a83092616d418a816b03e6064c0ab88b30ec20f740e186e9109e1dac0c2877e80d32cec04682af0d3a1a6c01d8b3d02ce01a42498221167612f404682af0d3a1a6c01d8b3d02ce183c59b850b0aba0a0408780690926032c004847d00de02ac1cf839d0afe02e427c88dd0ec20c9c29640b9811a0abc1e88013167502ae59d803b00122cf404682af0d3a1a6c0b38069133211bc2498a89113602ac05c8adb0baa25ac214879b104102e659e8805015501be05485b50712164c41d86a70be212140e883b5082d01a624985b5011a2cfc03783890b260c6c06b855d0c1e0a0459b850b00d2007c0ae80f5080a15fa055c03b11220abc06584bd08ca02a42da847d07fe17c4120853b0456062402e80a90b6a00ec23e85f1084607f423540a3801201bc05485b5011a0784033847b03ba16e4233857f029e065c04ec2af08ca032c310406981462cfa004cb3b0e2601a459f88f5007626640468b3b0012226c23780b9055e1d843cd8821052e157408784e9118101a604e803b167601bc2da819100d22cec2d9803a80d30c6c1018069167a224421383710e2616d418d8b3b011a124c1c4859300de080c03480d700762cf4306850b055e1574009828107de10541ed84fb0776028e18b8593055e15740658281107603e42d08037057d02760468b3b166e1bec406855c811b2cec411402980522224497407d8b9e14a4151405189a61b1403e403b8076023459d84bd1506208c38986e70ed61a0434584a90ea6137c1a0855d06ea203c04e8b3b0e261d4c59b88230aba0a042548b3500a200ec0f0839f073a0bbc2bf888a813b112c28d808f03720a6c14a408d96821fbc0a8406b85820742028c05116762cf4389808f06e90146028803b00d62d043f781090f12040459f85a907160e1c230833680ff134c03ec4fd017d01ae01d805100d606540c982ee80d71d4c02880430a220692001ce83167a3de47bd8a2b09aa000c1c188cf028d014659b8752807700ec3a98b3709be0d040468b3b097a0d0426f88230e260abc2ae84a915061a34340879b00fa027459d84bd00a21d4c59b84a90e262cd4541807d167e208c157879b0a621a34373855d0682137c17a803b0bfe010c17b807f08f601ac59f86e7104617bc57088590d9a042c3d2885507be090407886b1076e02aa035c49300d502762ac808f0962112c2368145052a1ef43df897f12de12640d3408d8b06113459f407d8ea62cdc226803a80cb0fb4046403b96761c4c02888230aba027459d84bd167a128459a87131046157410c808f0ea62cdc02182810682028c59d84bd10461c4c1a58b3d114a157410c808f0cb601743a98b37019600ec021828100f2128459a86e704ce089c17480f905d6150c0928127002e064c3b8806503e201f427c83310af1028e59f82f3092601aa04ecb41098a0cfa03fc28911ea084419287b7027501ae47180c50cb1019659b804303d2028c17488490df20b0a028c0e709162cec04e84a9166a1c4c03f80dd015216d423d806b16761c4c0958b3b00ca03741b580e7013a01fc0818e850bba148410a84bd09522cd423d8d6d19ce0f340948a830e263b047378de50196074c34d869d0f36188459b8d5b0ab23354236856f0bde1b8c16588af130a3d44160842502f223ec4318051125e1b544778f6506f504ae15784a480d73b5c2428f6502560dac59d84bd1ada12a467383cd166a04a43898ec100ca39bc6f280cb03a6004c047869b0d3a1e6c3108b371ab63a142ac8cd508da177403585ef04aa0b2c4c286cf1ea2109478088fb00a20d1a095c2af0949040e59d8713011e0862035cb3b00ca0dac2ee84bd1ada12a467383cd166a04a47378de503a61a6c34e879b166e356c2ac8cd508da15bc2f782cb115e261421281791e02218c028892f0daa01aa06ecb3b013a2cf41eb8504813b039c245850902062cec2548b3515061c4c07385b5092604ac17b825d0e8a090404e8b37008607842dc80dd055e0ca4009879b05260a2c31c817509f617242c38333059a12cc4b4856b0502126a095c10309522cd4116849301ce120c59e88a50b6a2cec2548b3501522a0c389890113be0d540958013021e128c4c383db101e0ecc15782b303520d6c1ff811504820b3a0a3cedf0e82140c286860105ba127c26d8169041d00ce0a180328207039c1d88493042a120a06ecb3b104502fe26e820e813b183c2524051897a35b459a812919ce379402881bd045e184a046c6d51dae) (q (ReplayFast.packedGroup 6 0x2134030400f801e2cd434b882900a1003e02c8b41001e208c57780970ab5003e23a80c900b22d0417f85a9015602a4040850b004e2404569827901c6029c0b0827f1046003c02e8059168202ac040802715a6029c07182790b5200b415481f7000e0584244803b08ee15743958318801f003c2a1874300ae00041ca82fb017a26640178b930446024c0458031022a045c1498123006d00be0b0827910c202a4154829903da048c049811f080e08d4017823280af058413c81f905520a640e281230462047a01bc071062d00c630c875e805f2544205402d80ba058405382790a160bfc003803d006200bc4268335036e1bec11c857f000202dc3764027968202042d480c9004e0a042a48697006e00b41ad87130ab900de59f82810a921a5c0648861015200dc307835b0bb603942284037967e0a0422a83c710462d042a489830d3a018c051402796822cfc2d4808110c2032423a810d070a1154332850b015201fc013803700ae1d4a03fcb3f0b521154064883b078e057420285cd0ba60e141d5850b08ea02bc043857f0a8601fc1b982b50c1e19a4267835b0e7102be2d48450810316a40648ad1112a2b3c59f827908aa0e1440183e3015e0202055c05906a62d0204bc9171232260c32b82ae812b0e9c40c40718a16057408085a903ea1302035c9cd01550166373806b0d6a0162035c6b5072e17541a88af909260a9202ccaef06a1003e0ca80cf0de1001e035800716821754189831105b5001e25e800700d600345a0400780d62d042ea8007001e005c16d400788ae01ac5a085d501e2068c59a882500d62d042ea800704950126287882e800f01ac5a085d501e2068c0038049031e01c40ea80590c7e2cf402e8643092a24cc2c0407180d62d0459a86970092001c2ea80f1053e072c2338af9000213c451c80951362085c0a089030b8219c404b8070812b01ac5a085d50092093459e4071939a1b7a024c06b1682175407884bd167e115407e80f5167e02440358b4108aa035c206841103ae103c078859900e2175434b8825016a056c0e880490b8a16c401e84550122197c07c809508b902d659f8b410baa040c25e8b3f04f21664048822308aa035c206841103ae02d40c785b10cbe06d405c803d04c60d12081c3990b8903d659a80c50c2e068a024c0cf0091001e0358b410baa03c425e8279031e21cc0b0850b0b2a124c00688b903b6159c317800b0c2e16c427f80070e2613c2003c52504fe2cd40648475085a113c36c8801038209945b2800681b320a4306834280d703d459f8aef01e201ac07a8b3f08aa03c422280d880d72cd42d284bd04f22cfc0488455019214641e4834502b6200c03540d984f2063c0b0850b01b219040d940f984f2063c238826081eb240407a89df014503d607a844504f2063c0d640f5845a2cd2078c3d5072e2d044ef80a281cf006400f80210971038e0d88b3b01e2124c0738b410286160407186ad167903c60058b410892142c0b085970d55039e053854281c7142c0b082790616050c3798059006e16040678b35036e1bec37888290805006e6d2801a81732cdc0ec80b881bf0244230887881bb2cfc17383a2815f1ae406f80ae81b30b1c59f40d7967e16641c483c8817f26644488990817311740e140b393ae1912058c8a51512237c4ec8644815b0f2c08940ab8df629642e140a58052057c1a640a396822bbc2b0409d8d7e060a03fcb370a1605740e180b106e501be1a0821a80c72cdc0ae89e50a160dcc4f389e901621bb403181c280d30a0413c806880d709e40ad822304d612ba034c7a1166d019e59d882300a1012618981990091014617c8b3a80771bec38a891c80572cdc5a581d90a2e06ba006c595001900a605680b2801721cc071843880132214028400580762cec00287130682137c22940058012149c6dc84bd1bca002c4238005025212a418640058012149c6f2800b108e12f43a98d5b1b7235b4672820b126a3354002400b801612a459a400b80de3d4401d806b167e266476080671dae2cec25e80090ea6356c1238b37104636e46b68de5025200ac373847b0e26226c254834109ae11bc17a85ff0646137c6738cd5053a002c1658425067a2a0c3468283082a1dac160825f10420a347b2848f033e2ba45a68209014617542e485cf09f63c04170809d07ce00a4150861303d6133443940299e022cec26f875305ea00ec19780290d060b7c442850d00fe1b143a08edf08623a142b580d900d1028e59d806b167e002425e87130682137c20a8823091e2be401582830ea62cdc0f08493113e092a04ecb37007a07bc333408d966e09e40218658805700ec59e889100d62cfc4cc8b3b097a00244118713068208642378a8909be0c8c37384150a7e192c4108173075e09540158187095e2ba41c08429169a09ec0c085bc80df2cec2d9803a80d701ac2548b3480d72cec25e800900d601bc0468753166e142c249806708f6137c3738389104600ec389889b09520d0454182f50bfe0b0420a883b0ba21394247886f15f21d741f7834509f60eea046cb3b10461c4c1a5406f967616cc01d406b80122cec25e875309be019c1c48b37104600ec59e817d11222a3c38983410b6614fc10c82f50aba0d2c19184150196203c2e888210926142c41d848f15f22ba41f783a109f61d741dd834480d3) (ReplayFast.packedGroup 6 0x6fc0e88317063a01ea023c49308b20cec03640458c861934071404180822cf415e82fd006e2cdc339855e808300540088017057a1f6a01ac08b0d7500a6014824880631c4c411876a805f0d0459d87131506146c28f847f01b200c4411802f0dce137c2ae84150ab2071c40b81710e5e028c3b5868d052a068404a863c80632cec38985be805f00bc37f8b3b011e0ab2017cb3704f2229459d83410e260ea4282808f082a00bc28f816f02c20112017c8a5150629044f18b3b06821c742ac402d86b220d4083402b80ae2cea012c0e100b1008623184f4803b1a6c0334013967a09a459a400b967a273442280131676019c59e8643166e1d8403a8269166a187406280430a3a002c0ca823b0261002e0fd8467001601fa009cb3d12ca2cea007ca890165002e59d800f00162ef42ca8013003a259459e401d858a138403384bb0d360092009c04b00622ef4064839d0016003c0098b3b167a07cc0a6834101d1004e22284fb0b2a02dc0e58b3500d202143bb802b115e22da005c00f0096369400980cd167e2cec59e803119aa0adc1228ec11dae3d940fd8de5177a3c0400088a10c861d547a88b3519ce16544aa8129018a02a4155809d0d7e10940058257093a0d64170801d00962ef42ca81fb00a2056411e84fb0af900760e58777005e2dac01a8e83167a0074010816d005900d618b87eb087a044408b811900ba0d6c37d865a805f012c59e86430b2a07ec4aa8f51114200047808e8301ce1244015801d005b107c47d86830bd20b7c00487411dbe2374215402b8b2a07ec0738955010a2cd418b81cb0eee00d407980468017012c2ca81fb12aa2cd459e8279001605842858875087e0c5c11b823d151e208c373802b00ba01341c7884c805709bc1fd400f8096033459f8bbd167a2cdc0078643001a00b2007cb3704f200c40668b3f16762cf4007814103ca04bc34d890704e601d418f851100860fcc01588250e2e19c433080930522026c039402b801e079459e80cd167e00c459d814100ea0c7c0978b3704f22cd427d8290801f012c59d8bbd005e2cdc0668b3f16762cf401885c90b9e130c04c8697037604e44578273031e0e6c021800f07e6056c10e858b00561e32017cb35018a00bc0164031819a2cfc5de8220805f2cdc13c8b3d150222944e682170176019c012c1630d3a0eba009c07900622cdc59d88f5004a1c04009402580962cf459d842700c6142447a8595135207ec5de84350082032c34b8761166a000401780c501920fac1ec802507ca0b1404482ec80f3033459f4041967626a447a84c710ee0102031c031166e2cf443b89a9167624cc03188f50c86131c3b0804080c7033459f40418812153c48d80f080632cec018804b03f62cf454786fb10461b9c335844100c621cc51482e3015a2cfa018c04b04f22cf40fd8b3b177a00c40658697166a010412882370cd6002c0b0850b010a0c5c42680fe8083012c13c88748063012c13c8031167a26a40fd85c90b9e151c1398433115e0ff4288804110e900c60fd88f5056208a459f402d966e09e401680c9073a11da009c03100f1000e7b288850bda3b041478f011cde054c00480130005012e0028b3b08fe012c06740578e26015a025c08100961d84033402b826e04d4015407380e60812051c713125902160fd847280c3018459a4075966e09e40aa876c80e704fc0774031967a00140fd88110abe032c23185b50062022c039807501ee0df42ca849300a2028a018cb3d1022032c2af846304d22cd44d488f5017e00bc0184079967a18ec59a89a9114a2644231898701960f9403c80850b6a16640fd8b3d071202d41be4085967a22944d4899108c6024406b4079967e02fc01785b500632cf44d4800503f622941be867f00f21654042895509f200c40e840f195ee19d2072cb37011a10e206ec011002e0372038c77700e1038e37d81cc81b7124c0098300816722ac05940498b92012203ec29300f9036600282831681033e0028348807b00f45a0400980260022066c013075903260098482817b004c1e840b980260b6a05bc013031902d60098174815f004c12540ab80260b62053c013049d028e0098284812f004c41640878026227a042c01306dd020e00985c4810327ac5a0407f802605aa025c9ed168100f6009838c804f142c01e802700960b542bf40718396020c04240618eee03ea009cb3b00261eea016c5950926052c59b819300c1001e01680070749003e00281fb166e106c1fe800e80df07ec1b48363001d018e25e859503f6124c13c850b001605840ed874c80c32cdc13c810480b3036c112405790460aba01bcb3b000e00b459b88230cbd00c6162837909dd009621f8b3512aa01440e8831703960f3c0128718805b00c4016803680a307dc299403796822bba018cb3b0d2e08b459a402f824613da016cb3b0d2e2cd44c1869b0d3a08b43e78b40800f2cec003400f887e09e421b84b8800f003c5a085d5000e124c38983971682165415288b515f2208c1a084df082a123a007c00f005a2bbc2b084df00dd00b641187130695003e01680c9001e05fc17f802f001e05fc4c189170cae0abc411402f9682175423a8393167e23fc32b8893104500b659a80d9000e2cd4414800f02fe260c1ea8b410baa0014306813d0ebe042c0008b3f01fa03340be40278356)))) (q (q (ReplayFast.packedGroup 5 0x2272009c7db0572072a008c0c70f89003e0068b3d08f6158c0178493000a16540fd811b017a029c03e85c9001e16cc000400f8a120bdc0bc800f03a20aa41f28419084209d41e9835e801f0bdc28480050b2a046c0fd80010032188401f836900ee110c012400d801a00bc0628001114a2a243d5831f0926000459b808d08ee09e41ce859d035a090427d8096801b00bc0148823055e00bc03a81f30ec2003c0004009966e09e40d6866080072cdc0b0891c800300140008b37001a00bc24980e4800300bc0048b3d1676004400080030f41004659d86fb0559002612e82f700122cec0008509092601a4002859509f613ac00888fd014a004c59d86970f75004e59a80c5054e052c46580890dd20b140e8804f08262a243bc8030802300cc59a8562801302bc10081ff00120a9c01985631669002659d80010df62cf4411855d0056000e41186e706ba1e6c452839080032cec2498011167e001c2ca80c1167a004c59a80c500a600e46f28007000a36940098ce7033a09140348b3500a6011c6ac82130d7e10940088b3f1676030404e80c501b636e40948b3d1d823d44780801d19aa17e412b849d005a0b8400a8a810e2600dc00084ad06ee169c4d2880b1026144c001812d0a821052001cf650bd23b5c0088ec1093a3a0c59f8f51000e00147808e6f0daa019416f80090036000a01cc0af114a02e4043837f073a0af417e82d10b3a0f84000815f041a081c18b83f90186035441b84b509b100060088b3f00022cea01bcb3d1502001c47a89a915ee21dc1e58271006e05ec3cd86dd031500560088b3f167603044528b3c8027004459f8b3b01822cf40038268802300bc24980910b2a142423082530592004417b84d110f1004659d802f092613b40ac82c90a1212fc2ca825308c211fc0488069167a00ec0098011060600e42658339098603ac0304013967600bc23f849309da05641648509097e16541298461012201a4173830f01da011400a8071002501162308091005e124c276815905921654129850900d20c7c06f803f10fa017c077403b805e124c276815905921184048803b000e01a401c826910ad00ee17380ab01060c3c1f085548027001c0094037800e2cf446f8176800f00bc59d8823000d00a601d86fb0fa500060178b3d006e007434e804501961bec009882300a601a401487a111fa00043b0841503e6012c2ca8b3d151e00bc25580d302c61c8c34384c900ba186c0684029809624ec01785950d3a032c014800106fe058c1d740298a12014c249859503960cac0ac808911960d3416281cf005200fc28484930b2a014c47e836103960cac04488cb058a) (ReplayFast.packedGroup 4 0x22b4004400d96762cfc04880dd001a0042004c0010012038a008cb3f01220e240178003167e0f142cc83e90169003e2b18b34801b1bec47e88230aba0a0416b400580fa0bdc002899d13321844024845b06c60d9c037821f008609e42c5859100421cc4045828b03c60742001c0031675002634d82ac8007000c0048b350d2e20a432f400980062cd434b88290011000e23f8001000624cc1a0823e800700bc001800f0046007c312800d15f20004295400d805e2cdc2858279000603142ca8011001a2cf40178b3703c203140ff82a680232cdc00280a1016a0e742bf4003801a2cf423d80c5005e000c008802f001a208c59e86e700061bec060801280232cdc13c801080272cf42098a8306ad004659e8b3702c2009a001c00f001a2cf423d8563000a03142ca802f0002000c0ff80690026048404f80110aee1f6c57c84b70bbe12ba009c02f001a2cf4001895f03fe11ec06281d10026015444e4003801a2cf401786e708f60314001800d167a11ec2b18005018a00bc2ca8001011600d4090809f166e1bec0088015001a2cf40028035005e2cdc060805d014500561e780cb0b4e09f4190814b096e1f6a001c1d105a6005400b801900ba016c00d8b370afe000a00dc82315060e3a00ccb3d05ca0d3a00acb3d08f60314184801300aa)) (q (ReplayFast.packedGroup 2 0x240028b3712ca0002003c0030002001c00940058012141c59f8003000e00bc59d80010abe1c4c00680050015004e1b680b0801b000c0008a8f033500260068507167a004c59d871300062cfc00089cd0f9601ac4568008802700bc03a81e1018a0a9a006cb37001a2cdc59d86ff000600044e687cb00d6) (q (ReplayFast.packedGroup 1 0x60028003000200bc59e80c1167500160008005005d000e59b80030a0e2cfa002c05304860042001c001005e000c02980c500ea01040e540019676) (ReplayFast.packedGroup 0 0x11fc01e800f0006001400080071675))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008000000008480001000000000000060008020000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008000000008480001000000000000060008020000420000020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008000000008480001000000000000060008020000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 77, 87, 101, 102, 156, 175, 178, 183, 219, 231, 235, 250] 0x400088008000000008480001000000000000060008020000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
