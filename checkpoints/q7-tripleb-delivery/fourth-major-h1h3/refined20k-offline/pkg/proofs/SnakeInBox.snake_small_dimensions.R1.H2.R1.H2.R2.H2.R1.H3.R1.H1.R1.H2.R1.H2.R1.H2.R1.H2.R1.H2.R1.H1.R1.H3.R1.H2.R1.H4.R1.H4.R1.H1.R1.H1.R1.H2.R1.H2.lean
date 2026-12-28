import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b3)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x10aa13) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c629c51883) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5789f)) (.fork (leaf 0xe21a433865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235462855)) (.fork (leaf 0x1021e434839) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2c45782f) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xf61bc3584b) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x14624c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457891) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1c61ac32863) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a22c448889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021c437869) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0x121812))) (.fork (.fork (leaf 0x10213d) (leaf 0x1e23a472869)) (.fork (leaf 0x1422744d895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ea39462865)) (.fork (leaf 0x13225c4a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x73066)) (.fork (leaf 0x1622b45288d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15626c45883) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14224447889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3346584d)) (.fork (leaf 0xde1ac2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ca38c62865)) (.fork (leaf 0x16e27c4b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x15e2b45582b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768e9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235464859)) (.fork (leaf 0x1922a444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622b448831) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639c728e3)) (.fork (leaf 0x16a2744a893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3446784f)) (.fork (leaf 0xee1d439853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16e2bc53827) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19a324628c3)) (.fork (leaf 0xde1b43582b) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744a81d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x2022043e879) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea15429815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc56891) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c48821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bb)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e851) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b633c6584b)) (.fork (leaf 0xde1ac3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba35462895)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1d432845) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca35462845)) (.fork (leaf 0xd618c2582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de33c5786f)) (.fork (leaf 0x17e2844f897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1b235c64859)) (.fork (leaf 0x15224444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822e45a899)) (.fork (leaf 0xd619c31843) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023846e8d9)) (.fork (leaf 0x13625c49883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021c434831) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19631c61883)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239454869)) (.fork (leaf 0x1422744a81d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba15429845) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce1a433827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45682d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844f899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc5a899)) (.fork (leaf 0xce19431823) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da374688cd)) (.fork (leaf 0x10116f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xba56d236))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x5b036)) (.fork (leaf 0x1762bc558a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1141d9)) (.fork (leaf 0x19623445883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1ca19431825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61d439853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x10ea1b)) (.fork (leaf 0x1722a453889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca334628c3)) (.fork (leaf 0xf61b43582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x20220430841) (leaf 0x131832))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c53867)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x106a0b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5388f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227448821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc53837) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b7)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1021842f851) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219c32849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1762744d88b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b23544a855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10d1e3)) (.fork (leaf 0x10e195) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec39853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc78881)) (.fork (leaf 0x1d22c454889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4d897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c23646b859)) (.fork (leaf 0x18628c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xda19426845)) (.fork (leaf 0x1e22c457831) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619431823) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x106131) (leaf 0x1be35c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c437831) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a472869)) (.fork (leaf 0x13a26c4681d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021fc3785f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215429815) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1722644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e234467851)) (.fork (leaf 0xf21dc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19231c62889)) (.fork (leaf 0x1da1b435865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 23 0 2 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c32863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224447889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba344668c5)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21e434867) (leaf 0x120890))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5602c)) (.fork (leaf 0x1762b45588b) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b23544c859)) (.fork (leaf 0x13623445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45a839)) (.fork (leaf 0xe61ac31823) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61d439853) (leaf 0x129822))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15229c52889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca324628c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043c861) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2d45683d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c63867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2ec1f83c0770e41982b036) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x14620c11803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43282d) (leaf 0x12689c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844f821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc53897) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bf)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021842c851) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe21a433829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17627c4d893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc5588f) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7)) (.fork (leaf 0x1762bc568ab) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1131c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023c4778ed)) (.fork (leaf 0x17e27c4d897) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23646b859)) (.fork (leaf 0x15226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822c456891) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1c61ac33863) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846e8a1)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c632c61883)) (.fork (leaf 0x105169) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x2022043f871) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde19c23827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c234466891)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844f891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619431843) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16228448889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3446684d)) (.fork (leaf 0x10616f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21c434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f42e83d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x107151) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd219c31827) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da39462865)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d432855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6a054)) (.fork (leaf 0x1762bc5582b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x15623c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5589b)) (.fork (leaf 0xda1a432825) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639471863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61dc39853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1622a452889) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca31461845)) (.fork (leaf 0xde1ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a899)) (.fork (leaf 0x14622c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c457891) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021e43a869) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x15222414809)) (.fork (leaf 0x17e2c45788f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x10815f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b5)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1021842f85d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62744d893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021e42c839) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xd219422825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec39863) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722c454889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61bc3582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1c23646b899)) (.fork (leaf 0x18624c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xba15426845)) (.fork (leaf 0x1622bc48831) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 2 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc54839)) (.fork (leaf 0xe619431843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x104131) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3346284d)) (.fork (leaf 0x1021c437851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434865) (leaf 0x121892))) (.fork (.fork (leaf 0x10313d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x130830))) (.fork (.fork (leaf 0xe615429813) (leaf 0xda19416825)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xde1a433827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea39452865)) (.fork (leaf 0x1422644b889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7506a)) (.fork (leaf 0x1622b45282d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ae33c63847)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4e891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1962ac45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c32863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16224447889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf21a433829) (leaf 0x120810))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d439865) (leaf 0x12b826))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4f01e)) (.fork (leaf 0x1762b4558a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646a899)) (.fork (leaf 0x11e23445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2e45a895) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac31843) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c658c7)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa324628c3)) (.fork (leaf 0xf61b435863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x2022043e861) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce19c23827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c71867)) (.fork (leaf 0x1b22e44c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x10e1d1)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43284d) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2e45b837) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bd)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1021842e821) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da334658c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d81b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca19422825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d2394718a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x85)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xf61ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x114a27)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23646b899)) (.fork (leaf 0x19224444809) (leaf 0x132834))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1622b454831) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822e45a839)) (.fork (leaf 0xd619c31823) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846e8d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3344684d)) (.fork (leaf 0x1021c428831) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c631c61883)) (.fork (leaf 0x104169) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x2022043f879) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xee19c1b827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e2344668c9)) (.fork (leaf 0xee1cc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4c821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15a2744688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac32863) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3446688d)) (.fork (leaf 0x10416f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a83d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xee1a433863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1762bc5588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be3746d89b)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2d452895) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xda1a432845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1d22a453889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xf61bc35863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23bc738af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x12622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61cc1d833)) (.fork (leaf 0x1622bc54831) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ce31c53867)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021e43b869) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5382f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14e29451883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc4b837) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b9)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1021842e859) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c32829) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62744d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x1de2c45782f) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ca1a432825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023e478881)) (.fork (leaf 0x1d22e454889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca33462845)) (.fork (leaf 0xf61ac3184b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4d81f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xea1942a845)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c6785f)) (.fork (leaf 0x13625449883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c434851) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a432829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x17a2744d81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1021fc3783f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b45282d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xce19431843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224446889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a23346284d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10317b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1da3a472865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc32855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5a034)) (.fork (leaf 0x1762b45582b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x15623445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd219c32863)) (.fork (leaf 0x1722d452895) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1c61cc35863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2744c895) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba13425845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622a453889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61b43584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2022043c841) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x105177) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d236464889)) (.fork (leaf 0xda1942682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744c821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2744680d) (leaf 0x134838))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x63e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10218428821) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1141dd)) (.fork (leaf 0x12223c46889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2ac4782f) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da39471865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21d439865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x87)) (.fork (leaf 0x15e2b45588b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e324638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124818))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b235c4c859)) (.fork (leaf 0x19226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e22c456891) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(finish h)⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722d454839)) (.fork (leaf 0xe619c31843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf61bc3686b) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x2022043f861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc33837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b232462889)) (.fork (leaf 0xe21b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2e45b897) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619431823) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a228448889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3346288d)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023045c8b1)) (.fork (leaf 0xf21a432849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x109151) (leaf 0x1422741081d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1bc34867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da39452865)) (.fork (leaf 0x10d197) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde14427847) (leaf 0x72064)) (.fork (leaf 0x17a2b45582d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b435865) (leaf 0x12589a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6589b)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2d452895) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744a815) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1b235c6a859)) (.fork (leaf 0x18622c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822c457831) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235462895)) (.fork (leaf 0x1021e434859) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc588af) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19e3346588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15629c51883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619430))) (.fork (.fork (leaf 0x10915f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe0c1c4823686433ffc80742b5856a396a18fc2b51cb10c7615a8e5686370ad472a4319856a394a138c2711ad90c5e1388d6a862b09c46b4431384e2359a188c2711ac909de13b8d5e861f09dc6ae430984ee356a183c2771ab10bfe13b8d5685070a0c6a042fb850634fa17cc2831a790bde1418d3a85e30a0c69c42eb801634c216fc2a519b10b761528cd685b70a9466a42d9854a334a16bc14b196d0a461488ca685ab0a446524295852a3262154c295192d0a1664482a9050a31ea169c2a918ed0b465a68308859f2d2417d4161969205820afcb4902bd0b364f18c2b13cd0b2e5b08b1911c229f2164c32709ad0b1e50a89e0858b1eac5f987a885871a5442a42c18f5a1c4c3b942bf800e21b441588a08577095c31a862a8573043c5a942b59c9e000472842b3811a021a153cb550eea1dcc495834b0bee011c5a842a3869a00a41aa428d96aa1dcc5f48770851732bc65882878c7e2d5a141cd3504b234da13bcd531aaa0606398873316b206045b042739a862e946a242719ac2097c6b141079a42347c6798b9f19e903f668480fd1a15002e0058d1b1a12342c0a6800b05120a9468d810719923364675800b054a052c68d81071a3a34046818cf319ea339c66b82b3198d053666e8b9d19bd041e6858d09197e2e4c660400b856a041c1528cdb051233341518cbd052232b40a6827304ee0a0c1438271001640348058c3c8017002c625427184e23162143c28b18c50a0e1438c7084ef0a0c640427384e632420a6c28d193d041e152828902960a4414a8cef19e2337466f8cd91992332c65f8cc11972329c64c8107050a09dc63c8c7b18ea31a40a68c66820f32246418c85020e0a9a15ac2a50512052c6828d0719e633d41568ceb19b2332c159ccb7195e2e3c65842ad99ea33cc66e8b9919bd0aa61548c65048e319a154c27718d10a9e3658b52854b333c12d8cd08513052c1518cba82970a941538289050a09dc6458c8d190a31e463d8c7518d2052c63342a7852a326a152c29119510a8e1518295051a3272151c29119550a56649800319290a46650825719450a361398289191d09ce141827318fd0a0e143828318dd0a1e145828718c10a2e145828d2016402461d428d80163122145c27118ad0a26139828518f909ce141827318d90a0e143828318bd0a1e14382892012401c61c42898016311a143c27118a90a16139827718d509ce141827318b90a0e1418285200e401461b428580163112141c27118a509de1398c5b04ee0a0c801900118650a0e0058c4084ef09c4627427384e609dc8029003186909de0058c4284e73144138cb4d1899002e5a48c3e801300245f3800a84db00245f2800a84d300245f1800a84cf00245f0800a84c700245ea800a800f00245e0800a800b00145bf800684bf00145be800684b700145bd8006800700145bc8006800300045bb800284b300045ba800284af00045b98002848f00045b8800284732d3c5a58b6a846f2d345a48b68846b2d2c5a78b6684532d245a68b64844f002c5a38008844b002c5a28008843b2d04005421b9666002a10ccb2f00150856596800a84272b5c005420f95a6002a106cad1001507fe567800a83fb2b3400541fb91ee001a0fbc8f5000d07d6479800683e723c400341ef91de001a0f5c8ed000d07a6475800683cf23a400341df91ce001a0eec8e5000d0766452800283ab227c00541d1913a002a0e7c89b001507263a38006838f1d1400341c38e86001a0d9c739000d06be39b800683531cd400341a58dfe000a0d0c6fb000506663398006832f19b400341958cd6001a0c9c667000d06463318006831f1984003418d8c52000a0c5c625000506263108006830f187c00341858c36001a0c1c619000d05b630b800682d7185400341698c22001a0b1c60f000d05762ef800282b71764001414d8baa000a0a5c5d30005052600385d10009051e00385cf0009051600385cd0009050e00385cb0009050600385c9000904fe00385c7000904f600185c5000104ee00185c3000104de00185c1000104d600185bf000104c600185bd000104be00185bb000104b600485b9001504ae00485b30015049e2d08008824b167400441178b020022084c52b0011041629480088203149c00440e98a460022073c40b00110396204800881c30c8400240dd863e0012067c31d0009032e18d8004818f0c6400240c1862e0012058c315000902be1898004815b0c4400240ab861e0012054c2df0001029e16e8000814b0b6c00040a385ae0002050c2d50001027e1698000812f0b34004408f85920022045c2c3001102160cb80048107065400240818326001203fc191000901f60c7800480f7063400240798316001203bc189000901ce0a3800080e3050c000406f82820002036c13f000101ae058800480d302bc0024067815a0012032c0ab0009018e054800480c3029c002405f814a001202ec0a3000901660428000809b020c000404b80fe0002019c07d000100c603c8000805f01cc002402d80e20012015c06f000900a60368004804f019c002402580620002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x158e2b18fd28b4b158c7e845a385b63452145c28b196514d629a8cc28b43010c017834e87173afc1c58ec08b3b37dc40e8df88b372d8c27184cd082613522cbcf0d137e3c3a060c34d01820d3a2c9c7c3043e08e42c5c005046d162671a888d1c6516167028e071bee37e46f58bbd1bc5160e75f89571d8116064048b588aff2d440778b9501d915f64fd89f5064e0d322bdcb1f16322d84182847e8af3222442445778d2a21222bac85d1095142e48489e0899b2b142858b6088f305fc23e43df86aa2e0c1a842eb85e60f2a16ec50905a10b5e0be888316b10b4626a8bcd09990ab64dd89b716dd0a9631e864105132d4407b8b8301e50a0e288819f09b109de1198231045109ce1ef89bf16b909c623c8b608297091c2f240fd96c211f423a80b111c60b4207dcb5715f6032638887e2801709cc2ba827104ee0a446a8828305ba0b5c005814b05120a946988d1f1a66337415680fb19be33746908d1f195e32c406486a116a103ee65b8ccb01fa337c66e8d211a3e32fc66080fb0d8a2d4a07eccd9198e335c6768d0101fa345a16bc2d719ce0bac0838cfc85bb0bac08382dd1a0234640058d328aeb06b46bd42739b1e36342ba8d7d04e635fa2bac2911a9a0c3c18b82fb835a35e2148c2fb0aea0b6c68c829105ba340a2bacd2f05b6344c6848d0b1a5a34845d08d1e85b70a4467f8cfd055a0a561428ce285230a1416b8ce8850b0b6c2ba857705220a542b982848aef0a2c65a45758a6a33122b9cc830c1a3212003ce41000e390a2b6ce7b000a39f22b4ce8912123a2a2b2cf4314363d0227dc4fb1f4a2adc7d344fb96aa3e9427d8fa68ac73f3c2798fcc8abf3fbc1368ff085bf3fdc0048ff885bb0b5c67682df0a6a0a2466442d785ba157c14582d68abf14d4663428b995e2d5c658828b076e2d420d6cd6f035a35bc3ab8d70835b2d546b881ad16c5157673688e31cdd08ee11d8b588ab708d448289e08ab32d5c57d853b8e321f8a29accbf013a3302298cd1f1a421be437b82388a573ae47668ecf1d7e3b047598bd11d5514a611c825b046d149e2f8877483bb07a40ee8a648a4b206440b83848a43256429045238fd22d5a290c95f0471147e0fb81eb14d112260c0809d100a08ea20acb61082a122423c451d96ae2bf43f2448f9f12123c7c5451b8f4a145c0c482388a3329ac60f8a6c8a2f1e840d787a48a1f0e641c782368a1b223c39487a08a0713ec15145019bee37e441a8b5685932d8c28382c889ff2d540d384eb03c513d63b78b5489e72c2c5ab44f196a61b5c0c886e3047113be056823689d313742738b6c89cb217c42e886316a22d5402280f089bf01145aa44db869208dc02080f8899305f411d4485890a121c11b44c7817a02fc11444bb886a10cc11444b596ba23144fa8af9095912ce5ae8997183e26620c8cb530dae064436944b186460d3a256c99316b912ae2ab841b0a990f864d983e1135112a67c48a931f15129e4e889d5047112963de8b6e89472d44001803f047203dc0788b8d03dd12865098a1d16dd127e34d89e0893b2d642a585410475126e6fb82551bf1120e3e787cd16dd12063a9884a88ef08d43a9885088e7240411a447196c2141c269446f939e272411c446b952a2a5c5b744699b5236fa233c9b317fa26b2089c11316a511965b184270a0e1142231c99b16b90f464708ac307a11186284845088bf26cc5ff89b088bb23644d8443793fe10da22dca8118462a1222bc75308ab1c3c38244538e5629f2228c4cd16c5113e7dc82671f7510ee4ff843a87c3064c1f0444d96a6045615e8114889704545a9410f96a62e44087409d813a19645a944479dc23bd2221cf4d04c63d3a210cfd9084110fe5a982b7021d10f64088b58887719f447e89e888731a2442744378d1223f44f2426984d23f8a210c2691fc1105e3a5872b075110465418b60881f1b645f786da881b2d8453f8c311505102e33b862a87fb234c4d843b3964e0ff21cecb19073a0ecc0cb823888131a244f344078f5e1ecc5b744059f1212247c5440396aa1df43c6876e87ff252c5f9894884d33f741348fde87f72d4c30583fa87fb1cbc40443fb96a6222433d86d287ef23f41e043f3942a26c21f8c95112a62dba1f4cb550eda30543b543e796222c5c5b743e391b225021f0c1fb04710f6e6fb824b1bf10f660bf850904010f464a18c2712810f1e4628af914cd0de61bc8b5c85972d841c382ca878328544f543bf9112213204ec09d0cb62d621dec239070a234c4a443b7812619045ae4371865a0dc21dac5090a161e821d9c9a903ce26ba1d8cb59163a20221d4c2590e1a1c121d3c17f08e90e9657e8ae2848b2d640b98244873b26c461289ae872f2c644d4435f8e960d7a1c9caf715722cfa1c3ca3f148208d21c2c955129e08e21c0c6bd16a10dfe5088a1716dd0df62b68b2b16b10dde4dc837686f727dc4f78b6e86f307bc4cb8377937a08e21bac6c116a10cee19c833b06e30cac114436f96b215ac04d823a86bf1cac520870486b71eac60887a4868f109c5b0841b086e2c241a343598c8218f45a880f70693046408d8236868f230c5478a6886872d641228bab04810cfe04d8b1d16b10cf60c08807013615c411d41ef96ba264c0f7899686772d4419c83ed04520b9c1a6433996a20fb404680ee86530e8c1d082288647)) (q (ReplayFast.packedGroup 6 0xc1e16a85891d8d0b56003856d1d61001e2ae82d5060e001c732455d8aba3a7216ac61705aa188471546178b32187c70a45998b2a18746ff45958b26186c6f445938b2618646e945938622185c6e0431185fe0c446d542ff835a0bfc6cb42b384ae004419482b2835b0bc40d68d848ac706d40cf81b90aea2d52294c39912ba259c1c785288abf1eec10b859289f71d6c44486911091115e3ac8a3504b21cac3888704881718c412b86530815100612c8a3b08ad0e7e200839e861b166418642238b32088a150c595054105962ca8164850b0a1431b42a9850a343c154855f1a4d0bc614282f109f63442227c44f0ac515ce2b985628c57113c31546798ae618aa33bcf871f2d19d67c28f968ce73e1c7ca46719f0a3e52337cf631ee919b67b18f728cd73cc418f46699e163c82333cf091e4119967858f1e8cc73c2478f46619dc23bda32fcebb1da1197675e8ed08cb73af47694659862a3a9a15ace1f0569192e71082b48c8f37d470446459be63822321cdf51c1519066e38ddc8c7f37246ef400b801636da31cc00b1b6918de68782f0850b18dc1428ce48c6f338467d42df9fce0b7a18bcfe505bd0c3e7f38fea85f73f947f5414d829a367a169c14d1b39002e0a6800b1b410a461698d86829b18dc17d8317061e05341488d4e8c6f0b4c6c5463385a6362216fcfe905bd09a67ed82688ac73f2c2b1462b9f92158a2d2cfc70b4918a67e285a4889f3e8c22745739f42113a2b2cf9d0ae514d67cd8534863f3cfc18f431d9e7a0c72221cf3b088615947a3444388863d4a313cee70c4b3b5c311cec30b133ab42b6c55d1d310c567358314862739a418943099cce0c222b4ce63060d157600385690ada39842ae8e708adb15b473f45698ad23a3215ace3105690bde71782f685b338b416c43199c520b52003c6210632001c71385891c6d001e0038e448c43384430fcdfb0c3b379430dcdcf0c3336f430bcda70623364c17fc1ad1b010bc669282a8835b157c0d6831105fe351c69182f0835b06b46b9455f9a1a13ee6708cf6851731d4145432198e60a2a16fc32105be157c7fa42df85be3ff2190c32109f6157c7f944fb85be3fea227c44f1f6e13ec7d6444f889e3f022b9c5731f6a13ec7d54573889e3efa29ac5351f6613ec7d44535889e3ef218fc31f0aca3d2a18fc4431ead0c7618e85651e910c762218f5486370c6c2b28f448637110c7a84315862a0c6c2ae8e78863715b474343158ad23a52189c313062a157473b43158ada3a12189c5691d250c2618483130aba39d2189c56d1d050c262b48e90860f0c1c184855d1ce50c262b68e80860f15a474742b5856a0c1c2c48e3e860f001c72642f7863e0bdc2c48e3c85ef001c72542d9863a0b642c48e3a85b3001c72442d586360b542c48e3885ab001c72342d385a60c540a68d4b06110b4e0d68d7685530aa4189830705ee3522154c1ad1ae90a2e16c853505160b5415482d30ae5185638e8b568bef17dc0238b50885b10b45b08a368c273ebc2668fb08c2328ec38885c289df3cdc79a84ef1e6a0fbc79b44ef93f62d72170c00106aa0a8c27782e0894b26ec4db84a506ed053e12c81b102f2053a307c001120a236c4574607911215da20cc259083205540a7452796aa1ec4293408784ae02d404d80868c0b0b9c5ae88c915f2265222ac25908a917f658c8b61163a2c7c1d38b58801300245a142c185822d52197c32f058d17ee57d8a3915c50d7e12c835e85a30b445b145ed8d360aea1bacb510d762fdc1ba45e993c630244f5411396ae1fac5fc87e8821f043c08944179482105a059c25b016511d623a8b608bcf203c5ac45e590162d622f1c7e516ad17864068b588bbf1dd45aa43cb87962d722eec001115d176e53f8b608bb32a1c5b045d795022d822eac00511f1174e53e8b608ba32a145b0459f84da167a079c0f316a1173e35c8b508b9b26545ae45cb80020b822e4c99716b9171e1318a2e8b8b09640a743c987922d721e6c3cd16b90f3e1e78b5c87a70f4c5ae424784ae021a076c0ed16a103de07b8b5081df03bc5a840f181e22d4207ac0f516a100d6123803488ff11fc5b0447d88fa2d8223dc47b16c114b6133852c83c7078c5aa4075800601d20f2c1e516a9135626a8b62899f133c5b144d389a62d8a268c4d116c5170e12c8704847f08fc5ac424184822d6211ec23d16b1090e1218b5889af135c5b145c18ed62d522dfc77316a916f63b68b548b7709b459f45b980122d0a2d4c7e316ad04360868b528217042c5a945a38db22d4a248c2570c55122e3698b5285f31b5c5a942db801216a214ac48b09222db20a6c2f9029a34a46958d211a3e041c16d814d1a52041c68f8d211a561b946858d0f19f20a5466e868b19bd0b6e5a8812116a634246878cf9052a337434c8cde829b168c16d8d0b1a12053416d8d090b76168c2dc829519f6338416c853505160b54154857305a631cc5c28c748b770b6c68485a316a233d467c85b9052905366798cf9029a0a522dcccdd0176337a2dbcf0d08de3c3a2dac84b1832213a0f0c1e116a916ce4fc8689059916c61988333045116be5a8885f0c7a0e021cbc8e1072d16b64f08c2913cd16ae5b1850b09a5169e6d187b51b49163e20f822887b300242c785a8804f00bc01383d8822304445a945738ae6321a16dc2db1a25) (q (ReplayFast.packedGroup 6 0x222437e48a5956e0c9c26848a38b222b8a450c10705e21fe4684480b911a220c121435386962f341a947eb943e1a544f043bf8d2a0efa3e4c25f047119ae35d86d88c672af44a987988c272d743f585cc8b131a242da45738cf6214a188c6131b222d443e48cf50b1211a4401831086430c842b944ef89de19aa18dc80b09de0c6a29ac3210a69110e27784428b33184c31943198eca0c62184c76506110a2e309828b0b323862189c765062519663b2865885a7184c16942918c260a420d6c28b0c2606b20a6c61302990b56309876505160b52003c28b0c261d94003461d8c260a2c30e45958c260a2c2ca455d85161d94309855c860f0a2c3098765060e3b6244fc28b0c26162244ec28b0c261664709489b8c260a2c18842ff8c260a2c17f42f18c260a2c17841078c260a2c08345938c260a2c2c98dec8c83002c320463f801618fa33cc3210cf1113e190844e8c570c84315456586421592337c80b0cdd19b6405866c863b13bc18e431f89de3ccc18f489990163d7a342c80b1ec11a0634086850469225e0be85c4912b1a3c4f0489396c205fc121441388262d82440c1bb037a08a243fc4d31766135a41ac5851b963752293cb550a4e17c43d8883490ef20cc417823890df2d5414981a703c121b607a8b8101e521362e68c1b0b9120de5aa85df106b303427a48319d7e14a476047f593f21fd2416c60b158625021dbc3b716ad20ae58e8ae08dcb34843728d1e88b71b5c518845a905328c436b8a6c8c731aec31c8234904f230c11c482596aa17ac43885bc90473e243fd8f8a90430a2c30982ff0b4e11a240fc4eb034e20562678bdd09a120465b184eb033e134a407ca9309322d82404c85d16ad18e657c88bb14cd002e3098639101e364440688090015203e169800a901b082c6be480b96c63d642168f5a8c27350c30a8d448643184c5b1428b90160a2c2fb832090172d54190804905152026148814c8ca31a3c3288490900b141c26c48038b4e35fa400c50708e91ffe39187bb0f511fee5548aa704711fe669081211a3d015e02b8039807200d23fac63d09591fae5fb84628fd31f9c5fa86da89e32d4c11c860109e11b6e5ab88170db51f9e5ab88170e2e148a1f4cb55156a1c641f447e5860a172a1f7c3ef14162d723f0c03d00691f7e07083e5046d1f662a7854c8faf1eb439182c48fab13344a247d396aa1eb438982c117da177a3e7c08d010d1f363d68238855322cc2ee41df8c06077a142cb5710da20540894107850a041c15447cb95f62d5a3b9c2930ee62d5a3e4c321008e0a2a3e3ce9f1d651f066d187cb1b491ef67c48aa91f15082e6d1820b1b491ee65b08271179211f2326c60b144a077c4de864d135d1ede7b58f7c862f2d5c5ae81950c76147217dc2fb062d1eae6d187c31b491e8e6e68dd4894f046c5a941999e1a129c7874195833206542e4419788c6065c25640b3813202ca3ccc9451842251a3c6cda30f7636923c1cb190ae22d820c9c9b3032626a23bcc34901e11c1e38385c28edb20543b647758c162d4a37fcb59102e1bfa3b9c71916a91dc61db863d01dd04e66908d1f026604e411b476f8b8608d23b6c81b16dd1dae7828f1a8ed3022412347678caa08d23b2ce5d05ea397a3b1c50709ad1d7e1c282390ea3234c4a541838b7a060c2df47499ede3e047c8427384e608da3a3c81904711d166ea8dea8d9f1b3c5b147438c6a1242399cb630a121cca3a0c63b13391cfe0d481128e772d4c512873a8e7b0ddc11c88d313651cee5a986570c16122a39cc63109211b865ac8723102e179a2d1cb530dc219342d1473796ba231458484ac8e631cc45b147358ca61242399cb63036a1142398c1b50a2211420fbc8650df507ae11c81f703d62992393c5a9032a148a38ec96512c22dba384c4eb16aa1c6455b8a6c85eb232417a8b5c8e0b019c03180f48e0713ac022834c8e0308fc5d382408dff1c9c2f346fd90ba1bee3a6885488c3067c23046f99186299237ac75d034e2122379c849182e213a377c75b0eb208d2376c75d099d1ba60d182288a3722d446785dc88b7116c5b041df928225140ef851a8dcf1d543a982348a070a8c28186e3956e2d5236fc75308a91b765ae88c50d5507ce53681f314cd1b6e38b85e28db322e42ee46d194661b4236bca8f152208e236ac42d084e1b4e57d8ae28127024c143c28716a11b4645d860e8d9f133c5d884d68b1f10742c746cd85ce172a365c22f045a08a2364c293053a213a212c2e904520554212822d02f21712103c203040e08da27bc2f309ee0d32363c4250d8b155c2a646c19242249c53342af855e0a4c0cd828e82e72d640b9824f047d1afe01d81b700691af634684908d7728e451d82348d7328e435bc8d90bb91ace4fd83ef16b91ac64fd89f513f22d442758045069d1aae5ae89f509591aa63a6885d10a11a963ad869d10910e4e4fe826d10e60e4a351cb5101ee2e3407846a189c21a5e19384d28d273da47bd431b9eba3ce418d467f9e263c9231bcee91e05189e7748efc8c4b3b1476c4007800e3aba311ce9b1d5d15a674d8eb486330c642b446219bfa384a30fcdfd1c3118762c98de68c3737446f346199ba237b2188c3111b7d06b60d68d9a8c2f360c6cd4589835a36522b6cd831b2915762ae86271dfd15762ae86251dd5157618386231db5) (ReplayFast.packedGroup 6 0x4d4097891280e72d842ec8c110bad010e097869e805700ac5ae81590b2201fc021807311d22d5a0acc5b316a101ce5aa81a30b02142c2da404380e615d403f802b16ba16442a1853f02b20b3435989f913ea2d4402188e916ad010e5aa80450086031c47f404396a2054411b84eb008a12c430a8b5d15f201b400a83b7119229a41678a3105fa0c3402180fc91ff033c1a943b7865e0a8a10ac85f16ad01ce015807315ba0edc2c8802b00fe01cc29f8543042a23fc2c8807f11d22d5a47fcb5509d62d744fa89f916a227dc3598a31121601b40378b5500862d5c2d5847d0b6a2a84552885709410ede52488fe82b305640aa8b570c6a244c5aa4215842a23a45ab421596aa068c10a850b0b6908565ae8b57042a2d54275858103c22d4402483b68a17218c5ab43b790be18f42e7421593f216045a8407380fe00ac5ae85910a8614fc48683b716ba2d5c4878b1916ba2d5c487821515fa0b345aa8b5702ae05440aa806d03461acc4fc89f513ee2d4427580450a1608345508a6708fa232426080728a17010c23a80af046e16d442b88cb0942142c2d043b7922e0b32143c3b7050d16065aa84eb0b01245e5aa81a313f22d4402284eb03c22d5c43185b4922b1fec0018236808701142758b570346130402185a1119616d2489c85d0dce212a487cafd15d5243603f859111d22d5a039c4af059a16cc3598b51054601cc11b490b91d22d5a47fcb5d137e118a46fca69181a29ba45ecb1b15d521a65ab880b91d22d52335c5c505ae1bca2c0c04503c115d603f813b04b21a7a258c327096101fe015807e82b305640aa8b5516ae2174070cafd0b51024e028823680ff1a7434d8b5d137e096411a8b5d16ae2bf45ae88bb08c6277435c4073818e033c1ef404382a2011411b80c7019e0d42015c2590a6e151401580430d121a7434d8b51046a0fb448589050d71010e03984c30b22150c29f854700fe01cc26084c3117a00ac2c88093008601045aa8b5110ca1622049c09307da03841f6857507da006c00c834910d216d22bacb53143216b41a7802d10d21602070cb57101628542d6409396a215d42c4407f96ae2bec07080930b8a054403f866b16a9038611b8093015e038446f827091ef23742ee441988322d543548b5691eb2bec575480b96aa168446585b48d3f0b1c50a8399920e156a039c8bd005616442a1853f0a8e01cc265839887631a2434f84a711f10e661cc8b5711ea2d541d8806d16aa21743a688e90b120efc34f8b5116a6202c11b834911f123d62e2809291df28e447f48c196b2090c5c8823e901702bc460847515f622da335c80b0d510ec65ab83b111de17121ccc073065e2d5c1cc85c501250e6634f86890732129c47c407380e62d540d184d28aeb217c5ab41d987da1c0a039c07310ba2d5a039cb5711e2214444685750d3a096434d868916a2134c03988d1101608ec04e82350e322bec35d88b708ea11f447180af010a08dc001866b1202277c0ec89b1139e1fec47a8a688cd71aec33585dd05ea010447b490b85ea22ec1e548ff92021b6247ccb5100820fb407a48f787da0d3247ac04111e70fb4458457591e215d45ab48f18eae134a474c85d0b6922f601585910a6e150c2a38545097223a42758b5511e209642e28b570d361a7411a868916a21c6c2708ab70d762bec31c8a67117a23ca478c8f116a923ce1f683ca91e32d5c42e85b491df02045ab847d15f6239a434c86910ca03b40208b5091d7223437948e996ae024a2c0c74d077d0ee648085dc876305bc4688b58873323a45ab417d8d121a7c25380f6812701b40c08afb07762bac5188b6105ae05f41d88b590caa1a9435d402b805613ac0498b5510121562069c85f0d3e129c1cc40cd8e9a16fa015c0930b22150c29f85470b02164406683b90a86151c069880916aa068c5ab885f16a200fc465802b073202ec50a85ac81a7024c47581a30ab216d434e869b01a523ae0498b550ab11606475858116ad23ae5aa88090ab116060d188e915f616044758aea91db220c35248eb83460eea2c0c5c50302096456f8a3914622d8416b88970b022d6432a86a504690eee58e8b19077523a60a8806d046e02bc0708afb04e2239e51888e596322baa46fca31116d129e3448695094e2d42468c8830d51034e5ab809316aa034c57d86bb15d622dc58e83bb96c2225c5ac40d396ae055c069439996a221744318b55007e03c2069c5a915f503361dc83bb012616442a1853f0a8e033426084cb01a61a2419740d396a20e6456e8b5701a6230411b8041069600bc46585a90ab223321ccc0cd07720eec049825916a22d5c06988d100820d2c1cc832712120cbc34e869b046a285446c83fe91a308dc05780e108fe2bec45b48cd8c2a0792465c85d10c6078a460c0af01c228c423f40d396ae230442e886301a62d52460cb5715f615642d48b550c2a01142e2807703c9034e022807c819b0ee41dd8093069a23045a8804501a603345aa8b5709ca1562460c689117f16d442f8b568d3305c40d185c4817702ec34c8b52916f2c6457547359d563b2476585831d2e188a347c68f0e6922ce3c18ae680c303bc03080f0843f368c6d28217043e08da458c2f309c20d3203ec1e100fa078a371c4eb0dc522be1768354915b182c17c48ab823a047c5b648a996aa1c6455b85bc914f)))) (q (q (ReplayFast.packedGroup 6 0x2782321c6470c8637dc6fc8def1bc62ef46f0476195f6299a37ccb5715f61c9a337c0bb109519b63d987af0ec21eb41bd823915461be2277c4ef0cdd0c7e18f866e86130c7c33642d985b20c22169c2d31b611a160a68db28cdf1a1433744438d0a3dc218ac4431e263caa189c3130eca0c54754487986263a9243ac3131d45110e2218898863b3cbc18e4571965615c45ac429d90ea2d5c43c829d16a121d65aa887516ad07ae5ab8b550e322adc39385bf0a4606240e181ea8167007c059489396a2046c02180f488b7116c5b0471b8e362d8a40fc56b11651fa627588a88fcb0adc475469982a21a622b9c8890ae51f2658e8b5916321e0c4494057816e015a209cb6315922b0c20984d68ee7207c5b1429785260a5c3b985bc8e131fa45ab446188c22d8a35fc4e10e111a8631a86bc88f31a845b1442f865a1afa159cb610ad611e2006c00d05650cc619887e4833b01540ce4325885e0c92247c95d0a1e259c3e442eb9f123e2c24782ea909b21345ae487f90fe2d8a2e1c70d0ea6170a30bc5990c2d25864fc867d13cd257e57e8ae692a32c74573494f81d22db24a6c429085608a24a4c4bb0b952516344893f910607da49ec4e1099d1f9621487e492773cb418e47a18c161e8227cc4f90b3d24e65a8803b01e924de39489358e22170a499c7b10f4d24c658385ba925f1c7c38346c795fa0b3a362c0f5172e03b2211c6c50d8e108c114492d8c6a1612495c9f913cd1a2e06180c5045102ee05d868b16a12496277866c833b02dc0ce8038924712a45b0492185fe226c234820b1b21244e489859716b9242e485834c82232d4c0888b8b0895247e78b891b91323ca4221491981322d6248bcaa11f1510fe5a9805b087d1c063808b588f9b1ec43e641c7838e08e2489cf0d07ca3c3a091c01f003a348468f813902462d443728b52921b28542d6467f9d7e2f44760431b8cfe0c6a472c74d11062142464cb6309d62322239c90308e523263ae84d2916f287c30589448ea328543a845e596a6287c24545e18bc2303c2f248a18d0618c42c2486d90da2d42067c0cf046d1f7e78687df1e1d21a66f58e008feb2d4467a88a08e93159434287488f970b1c60283c08e9f27ac60289e08cd72bf43fa45eb8fea2d7224dcafb14dd0f6e24d83db16d902ce1a480b28baf11d4058847c86fb3f5c1be8fd487670ecc5ac45858caa1242192c3a105ce0c943f2454380760d32207c2350d36212214ac11d023e0a541a440db8d2a103a06cc0d901b603041a444199c0e16146f08dea881f28642d643b7881e2d4a1ccca270b590c361738356829718243a785eb02950bae24a8b6c842b37dc43b8df882df2d5414981e282af0e644f04153870e2392014c029005a03b2037c6b313f20bac5ae4043816a02dc114402b8a86164410a8869119201bc01583b70b6a175c5aa815109d601145ab88cb0cd6130448682cc805715142a3853f0a8614dc2c8802b02a6085443488c9116e1f2c02187cb163a2baa021c04304b21a7434d815702de08d2021c30d059a1acc12c80430c2a01b40378a5514b60bd42ba89890c72124404e823b111a1bcc5aa84eb0e061304335430d922610641868b5688330cbc16686b316c2223430a806d00de1062489c2cd0d660964021806d047602740b7823509220a1c1e785ed16ad243635986e38182243220cc4190de6213c5338b550dc601140608b57069e232c0178236916f30b43e588b6921b168411b490b8d66279a47fc6851edd23262a2853700560964464869d0d36055c35d816f0469232610a85910b6a218c5ab48c78d6612c2431c85d10c623165aa81a30b0122fe4308ab10b7521a64348a150b5921a601582590a6e151434e869b02ae08d40b7869b04b21a7411a8a38842b164410a480b97860f3a38dc5110d4108565a88689042a16d2355cb610a1211d2285cb610a1211f217ec49715262d820a9c59102a62d4434482150b69055634e869b0469043614386aa8217042c5ca810c80ff1a7403f415382a62b742c8854305fa01bc1db85b502aa18542eb8b5502a213ac022850b03c619ac26082cd0d66202c01785a106ae231c38d480b846e0304490871a85fb096417e812f0d3a1a7a38dc92714c919ae19784d28baf23a45ab415582aa21a21dbc69d0d361aea17ec1530b220bf40d18b550d761a6c4748b5685fb054c2c885430a8e1aec34d82fd16c228c217ec5c505ae19ac427850b0b01054e2a2802b04b2054c34e869b046a14dc0ab816e859f2c74575416f920a23642ee41578d3a096434d82350d122d4417a85751175054e0a98b510b2222fa0a9c157142a054a0acc9050fd5055e01585910a6e15142eb85450a6e00ac2ba82fd02ae0bf4167802b0a6e15140ac8b57076e1c6c42e825902de27820abcb5502aa055c53488c5059a1acc19787028baf175c4748b568baf15d448b82cc8aeb2d741e98b8d07990ede38d885d04b2243c2d48635046a24144f18989134e17720b7c5a90c6a241411a41538b220bf42a1854705ea0edc5ab830d117a2d640b781530b8a068c40543b78b5a0bd44f386b313c2242417e83b70b2223a45ab43b796aa068c02284eb018208dc2d081e5119a0554534415382a2054c46f8b54861b2d84186815112162d52186c69911d22d5217ecb5715f50b3e12c804282b32d741f683d280ff) (q (ReplayFast.packedGroup 6 0x37dc1278df88fa3094c6e58df91baa21a23d6cb5101220fb443647a38562069c14980b90b220a3a3bcc1e703f601ca233cb6111ae01cc0fd846685ff1d245a98d0b0ff20bfa3b1c5dd04690bc63a482f10fe91d2666e8cdf01751cee6eb8deb038d1b9643a8eb68d0724ec3a4466d96c6164433642f185e2041c3728d0a8cdb069c268c4eb09a119ae29483fe8ba3104461285d08c973afc2878ec08c7f3b342958ebf1d82098c74f895d042a187616c8e011c2d176e75f848f1d81167e4fc859e8ba719ac5ae4065879601941e9459f8c7a267216cc68505b10c66342831885ef1a1417b45418d0a192a15ac68505690b5634282d4800f1a1400343078d0a0c1a28bcb5100fa1de2281cb5d15fa12b225ac5070fa912962aa859e893b2d4401f86a2892b1ca430844778eb2181a230cb63084e134a22ac1f3039208e221dc57115d510b650f843a878f2d54022886e873f19ec42f88548737381420c859d0f450bf617e880f046d0e5e2168b62871b180c499437d90ee2d5a17dcb6309d6069c26742cb96b2220c11a872908790a866d187d11b490a7e30588890a2d098e75f89671d81071e7018dcb0c3507165b1874d12ee1bb20e0c80f122906fe0c181c70b7d063e4de818f1361063639d888f16a504e64838609128104b64c1897f14cd04ae5b085d3185a176a092c9f511fa27aa054c60312ce250a053caf911cd028e5b18763175e1192047c5df17da16fa007c3a10146029405380a90002262c04780010152029c05280a30742262c50a8b6316ba003c3a6898713ce27dc4f7898916ae2bf442e86fd10fa222c09289ef13ee13b427087e905821c642df81830f661ddc252866d07ce1bc432489ae824b242c0238719106e1eb43d887b30eee12941f386f1135e192439e408f96ae2d745a88afd0c7a21c404786830d0e08d438687e2811f2d4450a892a81172d5c31a85a8801f000405480a7014a028c1d08ef908c2262c7cc8b631dc62d74007808f01162be4473408b85961a147bc8d910b4e0b4c2a58db91b8a18fc2758d7d052236646d68dc31bb6190c2708af91eca13b405d8cdd0a82151476a837d0b2e3c8c0c0880104e211d4755850502aa04dc51d870f0e521c7c04583c703e614645ac8de31d2e203c17e8def106204e441a864b0cb2197c2238663124a16cc34a8cf516a6342c410861d0132375c11b89151bd6000c7018e1d05ee21d475b8ecd1dbe3bc47828f1b127623fc7c08677024a210439341259c1a385c16c8e9f1d663b2476e8eed1e023c5c48d8f6b1efa3e4c2b2844f04d20bec21085a50a6a3e3c349831b0c4e189431183190c42227410a8dcc811f2be44738b60801f28545b185450742028c05380a90002135c266818d014e151423080a9099e1bb400a800f0176000405280a30742262c047812b025a055434d869516a6049414e8265039a06fc0e082a1053d049608f898707422d742d983eb0a8a02a405386ed00020294051898b0a82152c14480f1050e010457c870f12f2239c37884b503020f7c13888c1071a0214092418d96c20e5c0c681c511c2133450a8609120e240c1b48940838b071411a408b8302138457c84ed0a82152c0988a3b0e1e1ca428c8b59093a08fc5508aa5092a223404584e904c61a545758b53162e0ac423b885910ce2dba165c1550e9618445ab41c58e560b2a092c063046d023e1d08b5d15f2151405480a709ae2d8c27e85050ec6118426786ed0176000405280a31316150429c854b0b66261c0aa869b0d2a239c51d84550e1e25e45a98aeb03022d644608b11162e09c408b8085131a045c05180a7002a003c000829d04ca073404781bf08ee2db40e2887d0eee09b4092839f0bbe16fc153871d17da140c1cd498d931a0fd45c18b6d052a264c07b498d810a045c2cf8b6d052a092c4c680f2932b180c3d887a49327092c4c6c2870bc50e6e06e839a931728545b1854b0a8215145ae8b5509d6133c26b86ed034e16cc5a880450c0e2d4c48580bb02aa26241fb834d07ea0fac2d98b5115f2239c5b0850509fa28ec5758b1d16b2262c0c081a104e223040428117052a2db45ab829904960a942f1498b8c222d5a4c4c6b313ea1c0a485c90d1215261e098812f0d3a1a7a4c0c005047107761bb82390ff6230c0ee85d4922b0bf448a407996b20ac41208079047501ee5b088010a0e01ec23f497d8c760de2245c6530915240e5ae83df13ea240c4f5480190022d824bcc131026e1d2c38787290de125de2758b5488ab28ec22a446196c615042a283a116ba029405380a9000211840548b630a820e845ae80a515f2239c4ba446196b211845ac8a31117a2be2230cb610d5611840c08b55080205544b8cb1d142a0b3434f865512e216124bacb6102fe1aaa4b9c099022125c64bc89ae92df05dc460496d90ae21f4428496b90fa21524b4c0b916a114565b08515074d1a16712829d1c450536342814d12ca36620a6c14d1b6125966d18da5176e36424b1cb5715f616a2378c6bb0edd1bae37586f1047123ae441875d10910c0618085ca874f2d842b583a68ec7109c3b140578356015a459cb5107da01142bf400d80860032348ca69183a29b2346c68d0d2208d2454c209040a2db2105cd7f0c2e2d546d68daf041636442b6489996ba27ec2e447af817627823b2cb550f5a1c542df46479432) (ReplayFast.packedGroup 6 0xa4c0cd82b68c8b041c2b6455d9d9a16ba277cef90c4d0e3e7558e9706e6098c75f8ec10c360e3c50644af830218421b1cb590ad622ac1a4849302ee093413885491181098e1b985cf04c6188c10a846a824f0d8c3fa40e996c613045aa855d13120fdc5b185911c1a35fc148814d16ae16cc67a82f10c2e15745aa84c113122744166869505fe0fbc6ed872d106a27646f18b530ff2342c3a4873b138621e474b800b024e161c25783df01d22d6438183eb07b619141878eab1d6e196c74f852b06ea076477185af1d661a7434d8af91f323c8c2cb83c1014e1994482880f16c23de4388850912f2364423586ef0c461bc42e7871f1dda3c1c6e583171e36277c0ccc93b0c4a13bc31b8f171236110c7c0867714123be40cc4a099eda3df47c98565089e09a416f84210a6a3e347c784051eca1a4a4e8cb630a0e029c5b0455d8b662d420ccc6270aba066418d47ff88ae1ffa4bccb510a121fe41888de31b96186a3d4c69b02aa1bbc24a4125942a0492396c7a916c22d8c26684c116aa16cc5a889890da20b340aa872d00eb2d8459388e10255014e02980748f532d5c3d48a1502491ea65b185b316a22d542608989059a1a6c3d486ef120a28544f547a996c616442d98b5116aa13040ec8989059a011434d8883095e130c42887a911951ffe36881548f53142444184cd0ffe2c2450a89eb101e1ca41da87a90c060ddc1bc84630c76230c3dd492f9e0e3c6a11ec253047a2d623e8c15512591cd65ac82bd06dd071e6f18b590e6a1f440e343fb918208fc04e83fa91b727446d148a79b461eec6d246618d16131c5a9889d16a1003600880130019150609e89788627150418942b5856a0c4a32cc5410cb10c3e15a865884d309a4187437586ea19822d7c3751de10b4e16985ae829b05342d742f79c3a0bda1f7cdaf07dd1e8e51988da8e9708ac3d146998d2a229a059c01d016510be51a842e8ba317445b046838e9624ba215c42b0d31058630a816082bf18540af431994120c6232acf050d050ece5ac865511060eca39fc1b30e7d286e5b08a910e421742508c29d0526212a064c0c916ad223e447831886a30d445a842439106215202ec23b00ba090a4a7c6490e850b664a782d886ab220c424435186aa0d42501ca030e75175677c8f0085b30ddc36b85d504710a2e14582d8941f11a430c4a0d938a11a2505ca15027112ce4fd83ed096528266e5888e876f194c1db45d591ae230c2ea420b84160fba2e7cecb0b9d28165a8804509ca2812503c88d10a12816078829310a1280e4d68e0083331e343d581988fa311a400287d1043d04a669081291a3d27a64f78a1313d50ade15b828e935b16746f14997849e265a46acb61151e23542ec47359bc638040e387350429081610289ac93cb110c7c049e3938a16524efcebf1d82098c4a747358f5611a233fc5cf0cfe1cd24edc0bb050221224ecce1b05ed275e42f884e819f00bc06749d59b5a0fba4e8c55f1b49273631a865086e73b242e7436986d20dcc1ef4029805208da4e5c56d08d117a64fa85e8939311a46eb45a588d2186a210c5a50841176e31185db0c49271e76485cf1dd927166d18da5043e096c3dd49c39c2e0b624e0c4691bae37aa3ebc8830fad26de4ae8750935b0a640f1442f8e5a24d202ac055016e10ba4d5c099064526a63468578934f08d4350c6530d41268631186248217042c5a9499d95fa2b8a29dcb57161214ea467cdf704a637e22aec55d0b2e0c6a154c8cf0551266e75f89998e3a3b024c9cd911325032658480c89327226c4c946b791761ada4cbc253046d264e23488030e91263625089ec91b722ec46d85dc8f771eec3e18238931722ec35c49839bee38024bfc25b0471258657e8b5692b707bc0ca8238809f00dc0274007800e18924a7c95d04710d9e50a89e8807b00f401a836706a1248640c88170eda256c11c40d181a21c0a314c6290841227e1a6835101ca253a2a7c54f0aa62db244eca1912c1208646c83fe8e9336ec3a4892086231d246dd83108d0b36ec3a488208c4b3b54312428b8e9236ec14546619daa1982223ced5088d06b63a481ac800f1d246dd80068b2b1d246dd85948abb3b546dd87490d0a157244dc749113d223e3a48dbb113919063a48dbb1135041e3a4810688d336ec23445939b761d242c945f99b761902005cdbb0016371c6ef4269911e09a2210c88f0841173e76a8edc8b5f36ec6e243ef9b76370a1baced51dbd08f604c823c86ab0dd41f7835486eb281c2fc85ce809318f442f804902da173a024c85f0b5e01241ba493391c21762027c04f00691fd61b3810e87df0fbc3fa474796c21c9454885d08b4708ac2da44f1902e1d1a024c04907de0d32208cb530cf628942d184f0860f06cc0e4841085ab36ec76a874905aa18944818306922b1c443b0461f8c3e0b62485cafb15c522b65a98a1f115900b6034802d019d05c60b881510b89240e33f8eaa911f223c5b08fd516523f5a447cfd50ae23f5a437cdf1083121a6377888910a9094e40e825316b11b3e5b184eb0d9d20d65ac8de31bde20d2341cf1b0d05219e47f8f80901f241448382348ef30dec231454387da150a374c1ab0dd11886311846b8c420c62039c77916c2235c03989b3142211aa024c5f700922d523fac0490b9d1a1e179835482971a1c483814a8fab))) (q (ReplayFast.packedGroup 6 0x1c640458511068e1d5c3aa87530fea18e21a3cb5710ba156431e8b510c762c2438c85110cde06d42c888a50e620e5c2138433086a15241a3851916c2131c0df88bd055e2d623fac4ed114a2f7c47847ef910a21523f6c5910e611f9e19f823a8fa3111c3314713833e1b6e10382008c9b015c114459f8c6a14ea296c7cd0703217438c85be850718ec3f640eb8c7603aa122c303046d070e5ab87130b7e070c08940cb864e032a109cafd0c99032e3a680cb04260e5c4ce8b568427032c2888b57133a21742fd8719147620440aa856310aa134c276824481970c9c06541d1943e203c4f04173836a2142065c0cb084e2d8405340cb8e9a084c06582e905de14b40b9859116ae217430f88510c7e223414181d1070207b40898a5e850716445ab88d116b105ce0658213050605ca296cb510d12285449544258d3624b21c0c6c30e350a165598aad05090a0e2c88b5710ba187c428863f03a21c645a98055111a0bbc174811303da1b0c21282458f0216fa0f6cb53013608bc0888349049e09120e8c8d116ad05ce109859116ae23445ac40d1822616fc0c180d08197084c2c88b5710ba0bd4584828315662ab40e882f504260a0c2888ab709a62d5c2c8871915662ab414286db16a62d6415e8ab71612161c2c6885d0a22187c089853b0e0e0a1c065809f11ce1452065c6c3013608bc10b81110a7a05cc11d824106920c8c0f68255019614b20e8cb510c7a167c4fc8689070226ec429892b03a20dfa3d2c80f058d14b629688aa8db7217431f428596ae217414288510226221c3f8881b0fde0ab41bf89ae85072d5c38c8b0910ba14445328a67185a204436d818306ee075210dca190d2a16b2109c51104262f1426b421396ae217417a8511090e2c2438c8a6514ce30b43a682830db6060c1bb81d58b7e084c0c18b5716121c9c29181bf0ff6086c0ea81e905662d6422f8a1706fe0dec49846c3836e1b0a3d1c4ed09a51dd642e8b568edf2d6415e87228ebf21ec42847479f3215923a0c9171f1113460cf84d08e472d642b5817f04751c8642e884a850713ac14147158c2e169c4ea470796a604644b94487956e135a0bacb6102ea121c3dc46ed8d761cb2370c7210e0d1b6e0a281490e2a06fc53246c3836208a22ddcab30b7519be42e863e8103372c6ea808116ad19365738c3115c518fe4258c0710a1187e140866e8bd7217c344884a8bcb380417b44cd899a2d8a17fcb5119ea0bfa2c1c46b0b3a2d5a294c5831d2d14364ac8920898b220c14e8850897f285c59288910b7112f6484877289171dd42f242df90c22142134c26905bd09de13b82b6887b217c34487f4876b054c34d89e683df2d6444181ee86d32d4c3058a25063a0634286868c86cf2384512882c8517187c4d6828a86a30bdc189431d91121d64377868d09150c1e37484ce85b33c5c18e42b781720ada12dc8791d6d085e117808683df2d6439188170dc107964de874083bf0e143af86030f31058e377876e81bf2ffc21e403d824a2d8c5ab803d0a122d8458488e68103186450140598fce1b6c14e82870afd00f65aa80df008a2d8c275803d02c60c9c50a89eb0d660d2c26284bd16ae133402c86a1116e182c444894111c6238446c8b610dde0ed414f87a50c9a0604294857104e2085c0404059807a2d545b180df02c62d5c0228a1513d61acc275834b16a6016412c81688333180c4b38798810302040f24169942a261c24f86bb0d6e08d202cc327142a0cac266837104ae05a40228a1513d61acc4fc804304ae2c240cc803300b203bc14e8293130e278435d86b70e5a2bac377815516b2214449a888d0679066650a8257099a26dc584898713c21aec35b872d15d610ec377815516b20cfc3888935045e060419e824711822234143851d1066077c43b416996c21e8c22b88e1027208d20b1cb5516c6037c01e8989142a27aa093c07d046d03ae27887ec81bf2d4434489f9007a0d9a068c1c306ed01d65b08b19126501265b0872f00e900f65b1819916ae24245aa84eb007a2d441ef836917ba0e5c2668b6111c230ac3ff80a90dd900f631f8b6303322f7425f839716ae2c244848b5509d6133431e885f0d1227e402480450e0607641ef80d101be03ac2f581ef0b02078c03e88bb0c2a058c5ee8b61097e242427584cd0a2200f409383230976222412d845704ae1eec11a86ef0e8d058e61587ed032a058a024c9f90d122d5c42f863d16c606645ee839712122d5427584cd00920d4434486ec82c72d84470830705b214a44a1816902c61b0a3a3c15d0f491bb65b084570e8e203c4a782d88c7f2d8c0cc8bdd16ae13345ac8b610fa201d40d2842e8333165c0748b5516c6242417d8b571afe0a443678d911b3213ac3768e0d16123e6474b814d0016029c3038b611ef22d4c685850709fa14140838eab0ada24141f78ddb0c860c3c46b8b591bc620d44ec88751d6e196c4ae8b5119ea1c0c0ec83df13120fd43fc8f2307d63b8c166899307b6111c0aa8dd70e761c44308871f1bd6270c31f8e9f0b5e3acc6e583170cca0e3c30d89df1dda11ac78386231e3606624aec85f0b11235e3d483548feb220c429412b91ae04aa3e8c9050fa2203a396caf9059d071e0e389828dc310f45ff86e08dd734843758d1e8ae7041c1788d0b19ea217c2b9438f86e60e3c4ae8ec0856f) (q (ReplayFast.packedGroup 6 0x15140048b5701660cac50a8b5d12ba2d440ec83ed07960a1c2d6815501f507862ba8b50832f097c237416796ae04b20b0c8cb0b521564466412d95f6239a080c235070e054c3ee8382816700241738b5c815302cc124825116d901a611a86bb0e22058a00ac069058e1f2c05d886c80271bbc303400996ae004c1748af905c60b9c05082f50002151c2c88f2317be174c5a880451df2029c5b080a914762b7c0aa8f99073616d414e886110ae0b344fd800904ce174c67a82f100020554474820b1afe16d442b8861053a36440538f7916c2165c5a8804515f23d9477184eb002a27ec4fa86b11d2e10fc2e689bd13722714080875b0dde1d744d382bb125a0de446581e116a602745ac86e30b421eec2bf806306860584155822102cd040670682f10b3205346ed856d08d2375c6f8841913b221d40058643061e1d0411382250c0e235c5a98d0b1bc61fe439d831913863a842b4852b1d7216bc32d8f05088e19a478d8925127619c447f8f811f2215942278269084214d47c68f7d1ed6246c78b8f01089a3bb2004c43f0b9a26ec156837f1116002411188488153004c1748591014e0bd417385d316a2011457c82e309d6028404f80010a7e151c5ef8aeb0e5a2c5c5888197053a218442b83cd025a27ec35884c704ce164442e829d014e14fc5ef872d16b225d457c8aeb16c2161c2c6899f134626942f686ef0c0e2d4c1b184e5017627840fe8101153e07fc05441fd94d2126c30a871103fa083c0f082350986057420d8474898f10fc302419796b22be42da869d0d2a055434d838f16a61c443ac816314ce03a44288181041a223443e823b06f602640cb447990fa222c1564223899a2322110c223044111364cc8372887f0a1c31a857f0dde181c5a9441b83021e9a054c0a906ed04b625684630fb604b41068a68879b0ab43bc4197832e07021c7c69d02aa1a6c35d871114d10de62da88e9053a01f2080ca8b15422d84283847e81d309c40c081628027004c4b088e680270054009854517be2d8419885b3024a28545a884eb06e225842e581d913120f7c471810f0202133407480a914761a0c1bb837908c6063c41341018a8a2d841988a150b2216cc5a88015002604941b88989021e2f7c1cd8cf5059a1a546858b530ff2264c6c88f991df214fc7068f230b0e163408085b316a20054009837113120b3434d89870dd904065ab8de316b233d45a8869503ae1d645a987f91a1600540098371008a13ac1a683eb07be26240ec89610b2e3b8c74b82f10b3205340d683ef1bb6375c6f8841913b221d439d89c31d3e14ac2d78f051e36002c321830f1d563adc32d84470cc624ec18f8eb31ef22d846e5861b071e3bb47808f171236110c7c0867714120c6c3138a3b0e2224d418b81810e3e11f44ef81010c4a0f6c310439b8a1220421c1c72b02c50d7647686ec868f2d5c584808b0d750b064f3897b13650ae614e885d10be22cc5aa428b96c6164417d428596a20fb4030421396ba202c1e6406b96ba01ac4058212843f375441a8df1073501265b08ac30091084e03580630799081617885991b3227546eb859314062d5a0fdc20516a907b65aa874d0fa507ae2ca828a83bb378c44741d796a6342c3fc889a83ab192424841c3843e169c5aa41b796322b820bacb5715f6178a087c2cd13d60346482815481971ba427584d8816f0c9c05b8b5701960e5c4ce40cb816e2d5c1098b57036e1444065856308f1032e065868916a1032e05d8b61016e2d5c42e81b70196144406880bb16c22d5c42e80b7036e14440e18b5902fe257c3c185fd02ea175c28588e3060a036c5a9805b057a0d24383810f089a12143898a27013a026c00189b10d860ddc3d1874d0581034627088f107be0e0c34a8b5312be15c40ba834901a20d742fe41c3816e2d5c57e8950835f2be435d8ae281a32d4c02d843f140e0ae205bc0b7036e106c3ab871a816f02dc0db841b0e3502de05b859116ae17ac5a8885d16121c640db80cb033e12e40d78a4f14a216f42fb857d024a0d341f680d108c506be05b84b9033e2d5c42e85910c7e17ac5a88851111a212c30f8719019604941ef8383022606bc1428b5903da1b0c00081550f2e170a0d7cb090e3221740c185bd0b7e17dc2be834d07da070c45d88c302aa170c0d7897d0471070e5848a7103ca118c4dc81be816f06dc20d851109c2135a01ac0b7006906de5ab885d0e322c240db808b074a0e5c51c86e716ae06dc28881c309da134c2b183a5147228ec0aa41c396ae06dc42e8b090e32022c0ee8b5300b614445718a310d762d840e181d70f0216fa0e1c69d10a906de3a681b7084e029c5b041b796ae21742ac863d16a21c640898b09011607740658511038613b455a848709a60f7c3f685470c3e21440db81b1070601fc44686bb121e1fc45ac81ed0e0e08a4191857b010a1f220e1c1eb16ae2c2438c885d0a221c9c0e185111021070e0c181c30472230c5328c2d16ae2c2439381bf03f607520ebc88d033e134c0eb8201110605fc5ac41eb96ae2c2438c81f30a3221742888727102206fa0eecb5716121c6442e808b068e07742fd86e683bb0d1c5ab899d072e2d5c1a3885d0ab219bc1098b610bf6267451d868d0fde2d640bf895f0ae22c2438c863b0a2221fc27688110306070c0f581dd08f90d1e5ab885d1612) (ReplayFast.packedGroup 6 0xe1c3078234802302444364009942a164401c8a150b2200d4087895d002202543548015012e28542c88035021e1acc4ae8b51008a025435480090a7e151c05d8b9500861b240ab80ed00562314143806300da161446040978d662d4402284eb012e0bd40aa89dd0d71025e364832f0dea030428b403996a6181c0ac860b063900d600880950b2225745a88987002a0bd400485450a7e151c2c3858d17be04dc09e84770eb22d4c42489db10a20a7408080390d662f0c5ae8503054a1aec17a86b31786140c1438b5d066e0964022890f0d8e025c06b86e90452040c01a403996c21d644ed813d026e2d4402284eb140a15fc055828700d21c443d48175030200e2008c0950b2200444c38a15002a0bd429f83f711fa16b44fe89f1093e02cc09e875910a2215c0808afb005e1aec0348711162e2c441f3818107e22aac1ff8a710ec2238c20a40b391fa0bd40aa86b8812b00444c38a15002a025409283f711fa2d7424f891d05e60ffc46c8afb0d7601a411a81a10d8102562c8895d111a3064441888916a602545a88011130e005400485450a7e151c2c3858d17be3a5c07b81370166035c06c828701aa04345b08b1911c22b0c1c3845281b32d4402284eb00862d6410b80ef15f61ba4114837101b2054c01a8b6101fe0582059c13712ba2d4402284eb11122d4c0218cf505e2166468587f9035a220c6f18b59029a002c4c38eab05ea383479180fb0d662f0c1f58341066e2d7477185031d7e3e6457e8597050e0a940a980b308c6085c14c8b611ef2364418889b90dd2372c17581d70c3611846ec83ef09fa190c41a873b07b60c3c4ec89c308d6197c43a8e9f0ad2188c223852b04c618942d78eed0c6e19947838f1d1e2e24ec48d831f088619c47c08a0906363be431340fb92ba139407a828701f503de2c8895d16a200244448b53111a306444180950086285400a82f5021e1acc0b385910012005417a895d183222245a98883111a025450a810f01ee0a1c3598b5101aa04345b0812c82cf1394425815513ba1ae20b0c1770475035e0228b5901ae0cdc10b86e9045200d407f84af0475043602284eb002a002429f85470b0e16345ef810d025a02aa086cb5902ee038c1b786e900f902ae1a4829501560304260847e81ef1acc5a88045008603bc508815513ba1ae204acb5916a2285429f854704b200ac087811901321acc120823b00c601b443688630c3d00460088b5d17be164407b8b53012a00242a28547021a0394015809102c202ec15c85b482c32f7c2c880090a8e151404a80f716a600445ae810d01ca00ac08c895d0f59043612b808d001a085c5ac88ed005d00465ef8591002a03dc5a9895d012a00242a2853f0a8e04b45b0850702c200442c881610d361a742a38009002a02545ef80f7025a2d845a982f50a8a043434d80bb15fa01dc0cb8177042e0a1c04684ad064e059a0cbcb5906b9043637480e500da0eec017401188fa11d447180bb05ea141c34e869b032e01dc0088afd008a07844fa81e503820d1417a848505e6043444941e1808a13ac03b8afd005e1bb4006809711820a1c04288c70959070647781c1071d065e37484eb0d2d059e19186b082c316442a3809517be03dc0968b610a0e2d4c2a285b511d20c9c14e812509d60114464884906aa22345ac8161016a01dc10b836f013605dc08880d7096105865ac80090a7e151c37480e50b0200ac0368109813208ea07bc6950c0e191c48488c90a0e2d8409640e58b62193204ac59112ba2d42044c511064e2042041c75d09a501de04a8768807323041278b58805f2bec35d8aea802b00e44848591002a2d7426584c1096e151429f8bdf005e09640b4402f92121fac5a98371005e1acc1e0402f92ba2d440228b5d15fa020c143808902c21b741a9802f00ee08dc06e80ad014e11fa041c25716a2085c5ac88ed0dd901de1bc808300ee1ffc23e40e390ba156200ac039121216444ae8b510a8a14dc1f680e3012200541ea40e380560dc412b808d07961fac5a9821716b203264c386ec801b0cfc00640398b2225745a8803902ce076201cc0390b222d744ae8b5113120b3434a8b530d3602ec34e8afd0012151429f854717be1aec3ff8aeb01ca08a419f80970ed20a1c39b84ad0e0622ec06b80e302aa01a43d487110192060438f8b59062e178c42e88c10946093c01e85d7046d0396166869b04b2203c1e04097867e091a01cc59116ba25745a88989059a1a545a9869b01761a7457e804509d614fc2a385870b1a2f7c0d58039032e0f7c38180e5012e16444ae8b5116ba262448283c0812f055437780690f521c443ff818116b2230407b828702c2178c084809704aa2db207bc1e116a20a7442e80f7007a01f42eb834883c32144446823b01fe03dc269811304aa0a6444f4197824a2d720b3c16711fa04d409d86bb11b21b620b3c8fd0b221fac5a9895d16a200242a28537024a28544c382c70782127c1f680bb02aa27f44f883cb04b20a1c04682290dd2015c01c860d0c662bec35d80fb15d6215c1f340b3942a0ed41cd8b60801302cc5ab80090a8a14dc2c8895d03c22f7c2c885370a8a00245ab80b302ce2d841958a150b96238c180833116ba25745a881d907da23f41fb85ad00ca0ffc4fe89f112a625540fe885701a60f9c11b8197136507f62c880010a6e))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c07740f396a203cc07a8047052d073e0e78830849f2d5c096424d923613bc78c424993c21d3c4f580bb0d660042123cb550dce16f2120cb630a12109c26a423b857a016c10041638ad6058a008cb510692004411b416785e2059a113c6850e922d52112c57116522d82111c89905ea0d32110c147028a1fe43758b52843b010c34585eb16a1084e1698da3029a0a446bf8d7d176a3692107c3cd16b907ae0f58b5680b31c2402c42058c8208120ffcb6116b205dc46080850f71017e320805e83fb0c745a940b3901202ca0fac39b16c50036519800c83e713445b141e7910a0e7a0f2c431045a225a0f0c5e116b103561d180d4811302245b140df96b2037c2f340578666015a084c1091e19075638a820a8037006c00b81c2839f008400e81c28383011c0774197947e2d820c9cac30b362d820c7c62d03a905d65b18451175e135a07bc86501ed05a612f85b682cf264c01641638f06207c6178ae082c32424027415792121b3a0a9c71f0e16058a086cb6108fe2eac23d41099e1e244c139403596a22d54022803482070b94180410185ce0cc2055c0ab16c103fe1a4824d1155033e34a8a1f13c1019603280cf07a503ee5aa88650e9a149a07bcb550e9a1d92078c71915f607ca071c951185e20aa070cafb15c903665ab871910ba1be206bc949045103560468216818f285458c88e1032502ce14385588163138434340af83ce07d44a140ab8606145204bc59f16ad01de387835e809f2d8c27684ce806f27542d3820a805b36445aa8d7d0b4e272a015c4fd0a0a22aa00ac509084e067c00482d0801b22e447b400980122d542c8800d16a61a544748b56801b16440048b55001a23a45ab400d805600dc0068ac30d3a1a6c1c3800916aa1d3400a86e10e560e3450a88e116320ddc4d9401582aa22ec00a402b8d3a1a6c0068387005a2d72006c02b16ae00245aa8b5d0d361a7435d8719001900ae2c8800916aa14fc2a3802b0d361a7437680b116b2100404c818104762234059402b96c201dc50a859100122d5434d80bb0d3a151429f854717be00ac05580af16b22be435d802d012e08a405884010e1e1a0c57581811182031c001804f06ee130c23a88e307e6122444686a916ad031e5ab8af916aa217435487e30c76044c588888b10fa2d5438c885d0e9a20bc1278237000a08e43e68183106e2ab4559818502da0f9c1bd84790b8d02ce3548b568163203c0b440978d361a7435d8b5900020554200870f0d06060446080b115f21a245a880bb0006010408d8377012e1acc259846305ea230c2e5823911c6063a04bc0f5050e025a058c0b1046e2d5c127885d022502c61718300815f23445ab40ab8d122d440558b5911a22d5a055c21716ae0a1c07140778b221a245a880bb00122d542a2853f0a8e2d5c46886a916b202ac4468b5900ee02641b882d7047502ae0158371042e0a1c071406b96a2010408d80f080bf08144e140378b22017c5ae800916aa16cc5a8854500aa02ac143803701622d64057821700d608a2058c05f16ba00245aa8591006e25c43a9872116ad00de01b869b0d3a017c5ae86ec806f1a6c34e80ab050e017c5ae8bdf00122d542d98b5100aa151429f854716b2085c15e80af045200040aa877515f21aec2008aeb0302122401b8b190476142c35580850132238c058823707e6000c39f8376815f2d6415e853f0a8e00ac0bc8108815700245aa8062812f00045ab806b10ba0554386808280d700045ab885d00fe120411a86350a75017e016805f0d3a1a6c35d405f80122d54035805f005602ac1f68055005a2b7c2a2853717be025c12b822906e20b9c2e583cb11c628541604097805a1aec0048b550b2201fc5ab406b850e20242ac405f805a00245aa859100be1aec03f8b5680bf02ac04883ed00aa00245aa802d0fca151c09b805f059a263c248809d14622d844b8872280bf095c2a285370a7e151c032821300d60b9c02f8701012e08a2055cb510b2200245aa88650b11025650a83e281173c6448d402d80122d54016871916ad00ee40787ea805b00245aa8591001a2d4c34a88890de500360048b550a7e151c2c880d515b600b40068b57015600245aa80b301aa2b6c0168547001a2d5c29f802b163a2d64460803b01ae05dc0968b60807716440048b5501662d4406a8adb005a151c29b800d16ae14fc58e88c10302170c071885d00fe0fb42a283cb0116025411a403796b20af43e4402d850e20242d4400d8a8e02cc5a880d5001a2b6c1f6800916aa151429b85910b1a2f7c5ab885d0a46094c40e802b16b20dc41278255049600dc04580d707aa00b400085cb0dce02bc063884a805b2d441f68043045200ec016893881af2d4417382ed008608dc1a488f880770dc45a883ed008608a449c803b023e0d2427482ed06ad035647a8b56806f2d441f683cb05ce00da063c3b1046d02ce2c8800916aa219421c85b30a8a14dc0598a0113e61acc5ab855915f60a1c575852300de0f2c10e8219039e0bd45b78aad14cd02ce34482cc806f085c1e783cb0452031c11b8037112502ae42e88e51232217447286a9111a090204bcb1d130e285412c802b07ca117c4d788d90ecd0256482898f0781020e0708b5680c7038c5ab400980122d5a01cc0830c0d00d65a8807d0069005634e869b002900d61a486a2802b) (ReplayFast.packedGroup 6 0x1452070cb1901c1091e1ee83d7115109061db8b5284372654607838c825f2d5409a812f156a17bc12341f78176008c42441f382920df20f5c2b10a0e0fe42b783d881472d8c19380a283a72d642b584c8838f2d740e3803c835306a46bf887116ad071e17a84ac837f089458e87e6836f074c11d41a983aa0bc467986b50d4e28644f341a59b22169c09b419188aa1462044c977007100965b1802517be02220c7ca1f1129059e0b3861a82d3216c4358b6e821305a4084418b9a162d4c5a887f9062104e64708ac30271062632d865d12063ada095cb61164e04ac05e418785e215b20c2cb6309d609020b0c68913ad054e5b184eb09a504f60e389c2826f36644ea4131826204dc09e815282bb2d4402283ed050a1b8a0abc8830df50516196854281f72d7423189fb04a1034634d869d01a20a6207bcafb103e04b45b040c7820e0bc4685842d19e9030e42289e0817f055416340af9bde381203bcda31b4a1efc3e28b6e80eb0a8415540738c621942027c6b313cd00965b18511064e07ca011ca15050200940278023017609f405c8b5100e62d8c20489e1065e02fc50089f305a205840ab8733099a2d545b088e716322bb40a28a5901861b5c0df85f1108617042dc848280e709f41408025009e2d8c1688509018e2d82011c0bb00462d4c50c827d0502009416884cd16c6013c288807316c2238403b8157015e28c458c83e100e902be5a98601015e250c421883b030a062441b40af96a6050c3008187128501de5a980bb0c8d01ce5b1850905a1013e140802516c602ec19782fb16aa01dc5a88073050200945b180bb065e0bec5aa80f700ee008c5a880fb10ca09f40e2804f05a213345ac827904de141c1638a1513ce27cc500816303ee21f40578b5509121ddc14688370e1e1ab4248880e815f1004407818f047202bc0c58062815f234c5aa84910d5a100c41b80af0f660572039c1f716c22c645188023050200945b180bb065e0bec07d887d1116239c5798073018e08e20aec3e7136901de140802516c602ec19782fb16aa071413e82d1099a03dc5ac802304f209bc05c8b53111201dc24587a102c6122203bcb531432222419781c516c228c458c82af00ee2d8458c8a3116a62864323888902ba0644233823880ef01dc46e83e10bb101de50c8077056e08d207bc049004a0a0413e81a501ed05ae0b5894a81ef009414080bb058e242448284bd0e662d541b4893f12d1030e5b08a3111a902f611c84f10c9e204a011c0bd16a202e40128023050209f45b182d1099a03dc2848b6101862a440a241a5899a0b4207bcb5314320a7c305815903f902f607b80bb017a0cbc5b140bd804a0a0413e80bc828b30bc03a40f796c2238454887251586103205ec04f0ee602f2062ca15086d030e5b08a91028a050458c8a3108b601d40d48b6304ce20a205fc86516aa055c4f040bd81ee2d52012c02516ad00ee11a8473001900960128b51017e02f45b184bb00dd00961cb802516c601bc213843508661a2c061884316a60c8c5b0803b034a1b7c5aa866d099a286c2e88a8f082100ee01d8b5281872d8c0378b63086a10cc3458b53073e10d4219868b11122d4a037c397036e0c0a018cdcb03d500965b186d516c600941cb8b610062030c25d81b680632d845b1890916a60c9c1b34023863a0e5c05d8023017a013401880c316a22d4c50c889d13ce2d7419f806e80470c74062831d01762864323821b13ce2424359802316c503165a980c50b1e2d8a011c41d083e163c330802311622d7210ac7d50b16085218ec31d121202ec16343418a1e0d4a19fc4f30aae2b8a199c133012203b2198c3ed008a13da18ec28104fa0c72191c6310d1d0c7649e8b62862f0c9c0e2409796ae217404b4295852a123424988aa85f32d4c4448695091506ce0d481b2840f36946d18df71bf2233c419855e807f08dc103803f02dd06ce0d98522830f064417c8187047103be5a8829d10ba137c07742bb857611aa181c6d516c10aee46782ba860324243f542eb838a181a172c6b3021d0b8e1cb8a3108e1004600f801085af02ec4f042d3920a0252160c1ab065a1f820c9cb63034e064a15dc59d042a2d6400187d5046d0ade329839d0d790abe2ff87b106b50ab65b185b108a10aae3e0897f03850a6611a88d90ec50a5e5ac8729110613c406f427796a204643d642738b6e000c084426789da133426a425f8d3a097c34d825516ad098e35d890a84bf1a2412f8b510e961a545a9425f8d3a1a6c3448b5904e6098c5b0859104be02ec4238b51052609dc14b826316c2109c2c881a704cd0a5e11a88d9052e236445c83b8852f0fb40228b5706720a140f7829712120dc4118842b046e2854176866b06a50a5e0ec84bd05ea1d8a133c4eb04cd09de49b8b5684e71a6c34e86ba84cf0c9c4024263825a2d5a12fc68901762d4414984a70939095635d8afb15c506761c283fe802b09540ce801516c1095612a80e316b1095612a822b0d3a1a6c5ab86bb15f62b8a12ac2550d361a7435d890b16ad095605d8591055e1a245a8419d817609542c8819d04560abc3448b50833b1a543448b5116b2211c12a859116a62d5c217825f046608c41b8819d04ee00040aa425f84aa16445a982b70d122d4212ac69b0d3a0e1c0db4253921223f4060c4eb008a0302128c5cd0c26)) (q (ReplayFast.packedGroup 6 0x1f0406042a185e60512102c9431856251a005c00b0c86372c1024151850e0ae20a7c229097605440a741c38f820a840e142998e820a645b7425b9d56096c1da429b9d423acc14d40078a52001a1ddc8570ebd00fe6fc803f1bed0086010801f0c95050609f814113bd0ee60a3814913bd006600b80190c950ede5b18afb0ac62b8c2fd8a3b02a9038651880e0844b2d8457386d5044a175a1dac55d0a5204521cfc32b090d070e4c081c2864b127c1928068826327f4098439d8c9218bc248433386662d421cdc8d905ea0d044a542db8d360b6a1c9c05d0db50e3e507820a850b0a14776430f9b320c3a1c6cb59164e1bfa0dbc76d01bd05e60bc81b70b890e2e06a80e4836706cc3938238819b2d543c280cc870f272410943838176008c42542139bc637ac1c18212870b2d741f6808d039d0dd612d83748703378c1c08b58822b3a7c08a42279392283a08ac22702290e066e5874507010e0e6e585a48703082c00d861c85bb2d8c21382dc86ff1424230428388423e6429a41cf96ba0bcc2ab83ca82332d4c04c8119089506565ae8195050506e647d8324818306e42358e971342073c16a402996a2011427580c100520d3a18ecd9104de226c18e437d93421f54467864a86f320d410f88d11b990dd61c5855c86df169c4e485a71c1a2d5c4688de31bd6082a1b4c5670ac22db21b3c8e307fd0d8e34a8578842b3a7c10a435f96a22d4c3fc8cf51a1638345aa85a71afa2d5c18c88d11bc50d76266847486af138c1ab435b861219c21abc1ab10290d361a68b5486a31d343eb434d90ba07b21a2cea10ad10cfe0dc85a50246236a192c8b90d710a667c48aa51f1506960cd81a51afd09be6c88298822b157413789031d6502d65a9809b00b60d2405a811486471a54323431d9392200c0d443138eb212520cdc19b13aa0fbc4b281868417372c5ab861d041616746f185a4861f27544068106860b10a41828800821b2d84283810c860f2d64365876e8607054c19286e883a708b40e942ff87022d5217bc75b0af10bc628684f085b728544f041df942a077a161cb6309d60c1a15bc5090e250ad60048254820f041c4ea83ef12ca191214cc3111b320fbc0d28d7f0c890a3e0d489c90b4e35fa0d6c311035909be76785ae84a73b3c1ba422790f23ae20c4c8750311085643a8eb88427380c17b420b9c06270a102c2131bb107ce1098dda8017084c005414d829a376a0f3c14d0015075611386188373089c30d41a9844e375a0cdc2f10c2d065e1788598820f041c30b418f89da133426b4031840a00c20b9c1b902e5062e407829882d31d3443e885910a903be42f80ee82632c1445f40c7827606ba040c6c516a101ce51d8130807f05040f940379252249c2de400d92020032016c02d12ba00b4039874d0ae616640a68e0d19ea19bc46882b7060600dc01f4073805a38346bf8291029a002c6e58dd90c860ad44ec821f04160bc44ae8cf4807f0ad40c789d8805b00b45a9803f1d2e036a016cb63005a01cc197869d0d361aea039c081005a01cc01f8e97018e0e5c0fa819703ea2d8420b88fd017d031e063869d0d361aea063c03f1d2e01cc0638599029a35f40ea82db0d3221742d381571bc6063c18982f70e7611a40b482fe810336441098073007e3a5c34c8d0b020e16640d282db02d2062c10a83510d32342c0838599034a02020b4c9ff0d120b32016cafb059e01cc34c8d0b020e16640a68b6316b2378c1818169034e06d40d2802c82d30ac4039819b15f602e40d4803f1d2e0a4c0b441a9851e08ac571402d805a376c41a873b06a1066e5b18afb114505a66e585f90d32342c0838599029a3764321885d0e9a0e4c2d38d7d03aa375410f831305ee0204234802d05fe17d44a2868913fe378c37e8deb0f02380427a850112222abc34489ed143a284c0b4896b1319063e6ed883480e700fc74b80db1a161fe401f8e97018a35fc148814d020e082c16d8b5519ea1d24040821506a100fe18e8b551afe0a440a6803f16ae0c8c32c831d1afe0a440a68dcb1bb2087c10581071a160bc467a867b1106079c137875b00e500fe5ac8de306060c3c32c8e0d16ae00fc6bf8291029a372c6ec403f906a37bc1058e05020e0bc43ea88cf040e342c67a89d5111206a433d8d991b22066c5b184eb007e0b0c3ad8759031e19f450f804e831f287c129818f0ab50c8e18e8d7f0522053400586431b963762039ca1f00e6156a18ec31d16ae0c8a039c2f119ea041c0398d0a864705342cc81070d32342a18ec00b1b963764321830f0cb2087c5ab80af1c1a0c745ab86991a150c76083859903aa00dc6be869905262d4c15b80b919ea25146f18def1c0a1f544678a150b662d741f68323063a2d8a191c68913c10c7612984db01650c460838598842b376c6eb886e815f2d646f0859d015d03e608c809101f1006e467801b05420852181c00b0c86372c6ec42db8016376c32142b796a6342c3fc81ac855f1d642bc41dd8b2a0772047c08f16a909060968b5683bb160c0ee4129824604a42c58530826704cc08c824085572d4c05c82b10e0d049e5aa82ed09d6049a14fc047008a16f20b5c16b1281077e47e81de853719fc1b9428d8012109c2a6428586e6173c481862285030fd414d84f884fb0fe428982da84f30cc45aa426f8eb20e7a128cb61060a) (q (ReplayFast.packedGroup 6 0x3e2c094803101d501be0f88b5110be162413f8b630d120cbc0378b610a0e054c2698b55156e1d3438c882503a5019e5a98b5901320444033834283f72d4442f86891142090c3ac869e83eb2d445b08afb16c62b8c2848397147228ec340832f0ac607d42698b5509da1c640fd875503a507ee41281d283f32d8c27586e9014907c65a8895d16c62d44344832f00de0bec5aa814b03a507b6484832283cf18c43f140079d560c641be800683c30f2c003414f95fa053a095c2230b9903ae09580ea83ab24144c541d390e20954318855883872c740bf405180a2057a0dbc7d50c3905fe0bf8ae0821304243b5419b9bc637ac2f28207042505fe6178ae680bf065c0cd814d00ba21bc4ec81150aba05fc02f41b580ba37aa04dc38f0b4e081c6bf809a8363217c33d840b10d106b65ac864f103207820d4c5510ac20a32091ccf302be2d4418e89c91a42347c09186f711b50696082893a82c3220c0b0416582ca3d920cfc637049904162ea8104830b2d6411a872901bd05fe01083b9138900fe75589d90dca0ed42ae861d007e20c20bdc29b1dd905e60a08822800f3aac00382d482e7045c33a84a91ef1059620289228117247c04589130bb6189a0afc1970349053e58e8ae6828f07cc41a40eb888e03aa097c0c704d103ae7558ef91d3e096c75980fd01d62494776867106e6038c00c814104d20424097409b81361872083c107033504fe1788750826b26e41fe401d9622257a008c01d0021007e00e801f0491041e406813680a3041c4068050825f1954063412b9d56197c294818881d703f4780892501d619c449d80e310ce09a47c88565018d047e78b831482331a4c7c7411791fe19ca082cf071e3903f6782866681d73c1478e40e583ce190a071cfc30cf103367e1862a818f3f0c3144025827e009205bc38116ad02d61ab8b6281570c145b040a5902a2d8a050c1d316b1026e02e81d4812704d4063408586ea096a02ec19b0351016e0e1805e80a306b44ea4035888e1992013cb1d12bd00960a380ea801b2d8c096800c802b06dc5ac400d804e036c0068015004a00d40128b53057a005402d8027001a2d840bf850915f62b8c11285fb14760adc0aa80990732042a01acb610a1205fc0cf8b530476080c15e805b00ae109c28a80ab04a20adc05a86cb01320394085817906da1182012cb59002a003401280e2802b2d84284800d004e285447e80930d2a02ec34e869b16a60954213801502fe15ac1d382bd0bae238c01a88fd142a1e6c1924035928218340424015804e04940498695001a00543448b530d3a1a6c47e805d04aa02ec5ac84c511a22d842138b5d0a12067c16e804509d600d42c6858703c607c40284093804e23f4163408582320ada021c69d142100360138b5510ba1c64097804307d207b43a685f3011e1ed43bd87870f0202145aa8457001a024a042c09b16c602dc5ae80270142021406d8b5281432d8c42e8b5911a204ac0b9859105b9026e12a869b0df9024e0aa86fc810b2d84213825102fe144406a86c30475015658e802e80872d8c0138b5510ba1c640978ab5142a23f416d825507d207b43a680cd07a217cc04783bd16c21e1c0a38509084e250404a88e3046a0e9c14b402796c604b45b0850900aa009c012804280ab2bec0378ae30bf60edc51d8155065e07d42698b5509da1bf43a683d4808704b45b08027084e0efc02a8509010a04b45b08027084e0f3416d805d008502165ac817f0ad6175c042832b03e902165ac82bd0ad605fc0cf8509060e1b2c04c809b0726053c049405d8dde1e3c3c8809480a32d742eb82ed048e14bc29e8574808704b45b08027033e13ac02885910bd6161c50a8045084e0efc284804304b205ec4688355110613140fd80bb03c60b94104805d1409010e013812d16c2142421388110656067c27580510b2217ac2c383cd142a01141df804311a2220c26281fb10a2078c10481f113d61acc272805d8a2e047c1b485d680a304b45b08027033e0612013c0510b22009c5ac88d116a90146028812d05ba2d82028c02716b22d540da88d0804f2d540968b61084e0efc284817f004e0c9c05b82510e9a2d7406a86c304761ed402882fe804f04b45b083bf16aa009c5aa871910ba01741e7817280bb06d45aa8757142a04b45b08509084e15ac0bf85d7074e238c15983bf057a1c6442e805507a602842c685870972132c0fc805d0b461b2c0b9861f00fe1a6c000809f0f021e743cb879f023208d41ef82ff0b86250c5268727091d017615e856b02fe109c39a88c100ba1b0c0428117014a027c11b82e107be0e541c883ed16da2d74125811281432d543ab8b61084e142442e80a10d9605cc1cf83d4814306c40da8b550eae05fc21385090e6a0dc4354848707a9009e16e859111a22d8416e85910b0e16345aa8027045e08b41b8874d0d521e0417f8051956e0dfa013cb610a12109c2b5817f0bae0acc15e8b551182017439a8085022e1d3411b80510082009c10087b5020a084417f8b6d156e0fac1a5837f014211141b880fd03ca0c2c0b2815e87ab1e0417f43d3836a2d543ab866e877f2d4c1e98b530d2a04b45b08427077e0f3432343d3930e095432982f8877f04b45aa874d16aa21745a98b61077e2d545a981b50cdd0efe16e8591077d0f3e3f98afb0a450f3648481f48797) (ReplayFast.packedGroup 6 0x69c275803100fa13fc2d9806701721d2c1d285fb1476055416686b300c20102033c5b316c613ac0228b5305f21a5409c8a1f0046033c180809d009e12f40f086e2806f2d7400c8293008a2d8c0d384eb006201f427f806716a6056401b406796c6097c1f68045052602e407c804189d6285419785ad0dc500de00c825f008a069c2758b530046036c0d8832f02b900c65ac801916c61a645a9874b006e261c018403796c600645ae8b590d322d4c3a58293016622cc0a581d280332d543a68b6116c600642c88427006e0c9c28382c908ca0334243826b15f60bfc020817714720b3a020c69916a61ed40208afb16c2109c05c8b5900ce15ac08681ff05fa08dc35f8987000a28ec51c86bb0f9a05541ce4037806e2bf45b08b630032109c5aa885d001a1d3438c808116aa1c6457e885d001a1d34046888302ae05dc012869d0d3628e448282a9005e1f3440382c4811b2d5438c8afd16c621743a6898701b20d1c089808d09c213b40c18190811b28542b58b550e322bf45b18427001a1a645a9885d0e9a0234359804f0782043c4228909080221fc0b781b3099a2652046cb5501b2018c04b8a150d322d4c158856b04562d8c2c880b910ba1d340468909101e029409a82650f9a026c41b408d930e2d5404b802f162e1c6442e834701d6036450a869916a60ac41158afd0e9a030c1e089e90d6e27dc20380530de220dc17f8135030206cc0b68aad11820afc1bd408196b2220c1a88177004a28e448288bb055210ec2ee87cd0472238c1628165043500de5b0801916aa2d7401b8b5910ba055c34e81a4806f2d5438c885d15f6148c01b81570ffa1a7434d802e806f2d8c5aa871915f6217429180d900c602cc2b5822b07da1d340408037001a2d5434c885d16c61c6457d8a1516a6148c05980d50ad608ac1f684270b2202e40468909014a21fc0de81bb04ca220419484a505ce172c0d4810300560a8c236899707f60a22046ca1513c20ec44c382db0d7628540618afb16c62d5434c8b5310ba1d3406c8523011a2d5428d86b911b21f3417a83ff031e0b12046c6f1017e060412c88c106e2265c43f8005115e13340cc81b2806f00dc1fb408196aa1a645a9885d0e9a13b43f482ff053e1abc3e68081000a046c1a4899712dd00665aa8019130e00c61d2885d0e320d1a00ccb6316aa1a645a980b910ba1d345b08b5d07da045c48480190a0e02cc2fd817716b20aac0f580f70daa21fc27684e70fd20bfc0ad87b503a601040f380f280333aac08b88fd1d2e00346c88d7d16aa1a6468586450522169c09b81f3011a24140f48177070e00b403a8f6516a6241c77287f91e4609540e9869b073a33d4018825b1df21b943e3805b124a3b947bc8b61003205e407141e996aa045c47e890916ba2d8c3a688f310ba1c644858a4f053d079e14a810c82ef21743d48156822f261c16d8254821b2d843dc810d02ee0912071c0e5138e045c7c48f8b0f7a3c0449d849904e6038a0f0c0610e0a098412e834281370a1c357809a827f04fc278418f854e259c0d940f18e322bf4461851f01e2237c0c7814983d208120a1ca3b074904d60a18149026a1cf42448adf075105be11582b1091204d209cc8fd0bd1007e6e58b5d15fa007c09c8cf50f1a1eac4fc863d12b614720aecb55052601f40ae816e80a7025c11a4041823601041c48052838305b42e341b78c1a12d20d2c85d163a055c34d802e832f057c6c8889b032d066e685826f1b22075c0cbc1b5100627020b3cd910c8a059c110833e82f717ec3d4416583020d7207ec68304690336119823104ea0ab2042c267043501e64e380fd02f5006637280850f8e04a408b89250032050403c80cc825f0fb475f864b066a03e2005c00b049d045e02d8925138e069406640758cbe062401083b900ea0e1a066c867022e0332071c91f018d03360b180cd025d006e74b801a818f279433a80e3018e09a201fc9d9007d031e063816302d205943db403f84b606dc01f4107820e07ca0c3c18703e504e6113820a81cb1dac082859701c901be50a81388037001c00d806e82f70d1414241098b2e04220a9c07713a6229a0a6ceab02f5022e755808a822b0c9c0a940fd80420ee415d40e59dca271a02dcef901f901460cb8051029a039402e865913b206243e881291e1a3c3c4898115139e016a083c197020e057a0c3c26f06220c3a0b4cf930e8d03367c880cc82c73e443a340e39f32038a095cf99064103f612980fc8253111c07e410984a6199202ec05d10dd02364e4886e81070a1c046808316b9026e0e08b50803f042404d4017802e007a091c84d0255004600b801082130144147400b96a22d5c57d868910be048c5ab800b16c62d44344895d16c2109c084832f05f5048e5aa871902961bf40b481e70d76222c50a80eb08122d543a68a0113e62dbc2038aad05fd04461e1803c8213002c0048b6281d72bb45888aea818b1ba40a94099942a203c4f04079821224ea005c00b16ad01be75581e080172d4442f898700162bec36986bb14a6079a005cb5103e201bc3e589050362342c5a980c51d2e1a241668a0113e616cc772898710be162413d8f231f3207ec5ac8f7916c233cc7b28afb03ea05fc0b186d30d76074c6c8815f162e2c4439c81e716aa35fc0a3800b030e01dc04e871714961964091819b00f2)))) (q (q (ReplayFast.packedGroup 6 0x207c2da815504b21c440418175014a00f40d58063003200440028b610daa0024018804716a607542da81550e2209640418175007a0bd428280230d361bbc428869d00d21e4c3ca896d005e2c5c35d80eb00e62854275804515fa207c000891514d208341bd820f038e118c1368287137e268c1bb82171286000c4b382c3069e027c1f580e901520bf2031c2e908921b2c146401980220754002800d1b22257467a8b610daa002402381d716a600c42758045020e057c57e881f1d560004771802d1d2e38343a6885d11a21aa4474837900fe1c641b780750706223434d815513b201a410a87c704b609640c08109010605d405280230a0a072c0e68ef90032018c29182870ee20a9411e821702fa039c08e84850586153c17484588033165c77180051c1a00344ae8cf502be3644083837913b22d8436a8009008e075c1b7825b0ed63d9418485971dc60014706800d12ba33d40af8d91020e0de44ec8b610daa002402381d706de096c3b58f6500fe23a434d86bb01d60754354808100d21d3442e838312da1c645a984eb008a2bf47bc80a501e20734043888b1f123e2c3a0849709320dec1ac801908f21722043c087028206ca043c671138e3c0416c886702c604ac13482831f1a1edc791891e81070cac19683710d96020c043404385b2219c0b1812b04d20a0c7c687b7023e3be43134031802200145aa800111d21a6c354874d12da01fc014c02f16aa1c6435d888b10ba1d3457e81d5142a03ac07e80690eee0bfc2ef8aad1566083c1f3847906f6230c0ca82390a420702000cb63048200045b0850702020c9c00880050daa00a4275803916a6023434d869d056a06bc06a80ca805300045aa808b010900061208b6316c20044002895d000213ac02283ed008600a400286d50012011c5a9804300221b5457e881f0002035401840298126050c0aa85b5053a02345a98889060222b437a81d9066601f41e28028811b00142da801105720f1419781d8808f0c041754031801213ac018832b065a1b2c374828d02221352021c011000a2574000869911d201fc0598b530d3606bc4598217001207340ed803103ca0dc2000cb550e320044584800510ba1d341f6895d0d3223a407b8b63016625b403f885116a602ec34d8263005e1aec445800901aa14ec08980d9131e26144c882190032010c17984e10956051411686cb06e2035c00084130162238c040871d0409010e5aa8a6711be2ab40e484a116de14842e3812101ea011c41b877d0efe05243e6401196c604b40088b610a0e2d740808327000a1b54046800901162d5427588c900721b4c5a982e309d60114002895d034606ac374821d0676095c02186ba811b00440428b5c81170014474807f0d360ad2042c005064e2d8436a82eb16a60c5c4ae850707da0b240ba84ed09ce2d5407b871910ba1aa447480b307060a7c44683b101ea1c1c13e81e6802300441274051919601f4028403f86c61d6434a8a1f1112182c04c813b0d1e07f40a8884e80232d8c0088005130e2d7407b808504c60b6c01f890904f102165ae84e105420fb40e78009070a108c05986cb16aa0cac19840818c121e4c034405181221b8a01fc8e900fe1a6c12a401196c22d740088b61000a2d8c4c386d516ba0fb450a8ef91e463de41b18b53007e002406a805100362424195832d06e20cbc02282db002e1ba4365825902e21aec168815501a213341cd405196a62d8c7918b6116ba002406a8031003500fe002800d06c62d4c3fc8d9112ba33d40eb8d0b12da3d940af8eab1dca2d740168e971c1a098c0bf81c30d360e745888b171bc6051c42588e9032e276443082b916aa35fc01f813d0312266c04881290f8e271c07288db1b962494780893b03ba022c063401187da00145b18a15130e25743ae8c190e9a2d5402284eb00a200143a68b55008a1d643ae8b63130e1b541f68a1512ba00240e2890906560cb40f682db017e1ebc3658b530d76062c46c80110f9e0bd41ff837106a605c4287405184c61a6c42786c9119601f40208091026603b2018c03103b1006e0028e0d001a36444ae8cf5020e057c6e5821f13b22d4c3fc81d71a163be47b28f7916c23b945ae8e9716aa35f41af88d111d202cc05b80d900a205346f183b104b624940828f01003624ec045862710ce1edc0b98169025609a41418f8d02323e247c5831b09321f7a033cae3147207f201bcafb059d00c617381f8804b1aec48a823480472d8c26e84fd09ad006643985ba800b0904018801916c6069c275804505262d8401b86d500462d4c05c8025078e13fc30a8313000a0a2c2c882d1007a0cdc3b88963108210943d240058c2a02e42d9800d11060114149895f0bf61ea416686b30ee2145c002851d12c613c43fb883f0f860b12012cb6316c200dc36a8afd001a00c44418019034e1d3442e86fd06a21a7434d80670e3205dc2a082630d76009431c89050a361644042823880cf003400c8b63006200dc44186fd0d361a741a8885d0e9a2bf438c817704c61aec01289050a36164411c81930435008e5b180370b6600640d384eb008a0a4c34a86990272287c011830109fe01f402780610dc500de00c8293008a2d8c27581a700622d7412f80370172220c37e84ff00fa0fb407c8040806f2d8c00c825f031a00c65b18b61006e2d6400c8293008a) (q (ReplayFast.packedGroup 6 0xcbc2da81d9075a0ae2008c003000a2d54006c07f04c61a6c4744003800215140018011001a028c0244011800a00344688b54801f0ebc0ec400d800215140068003014604b45b0400d96b200145aa874d001a19bc5a9400d800215140018b63025a021400f8b5c8007000c00884250191000e0968005002200745a98a1516b22d842b58b63084e3de4006800300220004002895d0a8a003c29c854b03aa0a040098b6311d21aa403f869b02aa2234017806904b20cf400a4013930e006414e801b0002242400980bf05ae27ec12c80ef00660dc200dc1f902ea008c0128257009a012c019803d0a0a01a414482ef030203fc11f401996c616d434d8155005e1bbc034825910a2060444681bf002b0dc40fc400d800600140088b550e9a23a4354807f12da1a6c0144003800228541d083a300220ebc5b1800d0ffe000c5aa803d09d61ba40a284bb0b5500360008011000a00540228b610756003200acb63002200041d083a3000a2d543a68001075e261c47486a903aa1a6c0aa806904b21ddc11482ff156e0512008c011000a00045ae83ed11a22d540248045001900460968b6100022d741f68005002201140064011800a2d543a6885d10961a6c354888d00fe00045ae803f16c228547918bd307420fb41d18b6301661aec00884e105e60a841e4822904b202840688155013a22d422e8a5d139e14b2008c01b16b1003601f8b53142a0e841d18b630a8a152c0fc890906e20cbc00b82590856055435c88d905ea0d041ff4001848200345b18327000a2d842838015002200045ac8019002200345b1832700022d64018817a8033009c5ae401596a61b54010401196c600345b0800500022d644688b550012028a006c00d00022d6422b8ac30e5e220c1c6806f142a0ecc4708b27146208d4407816b0a3602f2006c00116b200345a9865705f10036006801112121acc009ca1513d5003600889090fd600040088019001a24241638759121205544f48b591106285400989eb158e2af43c589f70029004e5ac8883142a0b4c25f89eb0c061e244fb813f01bd003600280190eba00045ac801116c605844688b55008a2f344418b5d001a02ec5ca86c901da078c03e8091008100365ae8005001a00045ac801116c623445aa816104ee3aac74b8e0d1b2233d408380af13b21b942ce8de10ff2066c30e87c7005a06246bf8d0b1dca017c02d8dcb00260414791893b063e059c23580190eba01145e6832d1ef22d84441803500021a6c01540358d9201ac28b81e300fa160419c8127067604bc4a6835300da268405680dd00ca067c1388533018d00ae0028b5911da015200cc00116b200140088b6302c223b44688b55179a0cb4195888310a2131442480bb140a006434d86ed16b10066002800116b223445aa8045017601840698b6116ba0ce419d86e9129a0964431806d1196145c03e812702aa01c41a980650bf606a406e80ad0aaa00ac23d4011802200045ac8695003200c40c6401980022d745ac89cd000a1a5415781d0802300040088b5916c22d4c0188ee316ba2d8c002800d11a22d5427580451afe3aac74b8e0d1b22342c0c380af13b21b9401681890ff23de4441859d1bc20584364884f11d633d4052807d1196065c02f80190c3a1b8c3e389130212372c7918013125e24ec18f8dcb1afe2d8c755859d161201640608637123e0024063403196c600144688b5509d60fb400288d116aa011444181610d92213c4758051116500460008b590d3a1a6c35d803680071b4422b806f00a500060008011014d00065b18b610006141c19380050daa00845a980110006000400f40218d32022200fc00516c21b5457e881f0a0e0c9c010804509d605d44648039001217ec0a181551092223400f4021800a2d543a686a911d201fc4b6869b0051007e1938019069e0d941b58361021601ec4d5400380062d8a009c9c700f20084009401d8d2a0d8c17b81590eb2269a009c3b913c5000e00280030bf6004c008800300620004003401396a60be43298012803327ec1664007800a17ec0a181550b6a218442b829d15fa2b9c275804512ba285400e8b17065e013c381857f05ea0a1c1078123157a268c4d28a0b0e8606ba001c00500222d8436a8009008e2d4c0188afd103e25740ea8a150032000c003806312120cac196832f05ae1b2c05f83c1107220f414687d90c2227ec2a9844103022814015847c800f0014001886110ae00047718e97005a3834006801116c21b54004804716a61fe4685895d19ea364408380191afe01744ec81890b2e00c475586e500be00d450a81d503ae057c7bc8f65004a2424197849f13d23c8c05f89870f521aec01783e7124a1c446f180eb162e1d0433880771b96007c18c8007029a18dc497804280c705d405a8063007900967b2800510c2215c14e8d7f03aa00346c8895d19ea002402381d71a162d4c0228afd02ea071401e82f5004a00144308857053a3b8c74b802d1c1a1fe4006895d19ea3644083805d13b206242cb8eab0dca017c01a8a15008a057c57e8883111620e46f1804f036a15fc09e82870f8e140c2e689ef137626e40a9829913360c644e389a1125e18dc1ad8042804b212435280bb0d36055401280fb0d7600bc38889bb162e29a4106820e8007006400881d5000a2d8436a8009008e2d4c01884eb15fa) (ReplayFast.packedGroup 4 0xfb400b80d3002212140dc86bb005e0034207401192da0b7c424869d142a23f40dc8afb0d7600bc20780eb162e1c441f8869107fe0bf447180e8801f115c01d400d8e2203ac0748b1707e20d9a004c003000a2d543a6885d10a1001e28383270605000e1208001024a2d7447e8a1500062d842b58c1903720b1c4c3849f00d202fc41c81810eee068412c80ab0716023a001c001024a2d7406a800116c2000c47e8a15000e243416b800d13d5001e000800311fa0b1c0008b5d01aa23f450a800706e209640dc8154800f00045ae83ed09d6011406a8b61084e001c00481f8801b0e8447e8a15084e24741ff88d902aa09641b88329018a06dc1604007861a1b344ab8366800704c447e888b10fa30645aa834d156a217438c82ff0efe1df40ef879907e22c0c393400180222d8c0038327000600140708b610a0e053c0a185fb0daa2d640098005000600440008b63000e0c9c007800d16a9004e00988c91352007c5a94013800a00345aa401196ba00445b18007064e000c00280e116c2141c2fd86d30daa28ec46489a900262d4a008c003000a00345aa40078022000c00280070c16289400a80051112000c57d85770026019a00acb5d0d4213ec0d7400796a62d8c00880030026001c5ae401380062bec000800516c617ec5718a3b02aa))) (q (ReplayFast.packedGroup 3 0xce40034009800a000c00088fd00120b6c006400980120d545ac4009942a23f45ac88830d361a7400683bb10a221840048ac7157a003c4f889ea801f07bc5ac88830eda2dbc0c28b1311b206b40ce400d942a23f45ac88830dde23641ff852501be1e2c3c4809480131a7434d8a1511fa07bc5ac81df097e06b4327881916260b2c1f8882080072d8c002800316a60be4329869508ee0262001c00316ba049400040038002000c3ac88fd037202fa001c0050002000c424869b0d3a003c004800d00ae2d8406a84bb000d0036120800300122d842b5800111fa0b6c00288490d3a2d842138a15000223f416f885112da) (q (ReplayFast.packedGroup 1 0x2c1208b63000a000c5ac88d116aa00240038b610a0e109c3ae8114800f000c5ac80051106234421e800903ee2d542628b61000204945ae8427008a) (ReplayFast.packedGroup 0 0x2d5c000800516ae1a7434d825500062d5a002c8fd058d0006000800a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408042008848000080480000000000000000000044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408042008848000080480000000000000000000044020000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408042008848000080480000000000000000000044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 175, 178, 187, 207, 210, 215, 219, 229, 234, 243, 250] 0x408042008848000080480000000000000000000044020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
