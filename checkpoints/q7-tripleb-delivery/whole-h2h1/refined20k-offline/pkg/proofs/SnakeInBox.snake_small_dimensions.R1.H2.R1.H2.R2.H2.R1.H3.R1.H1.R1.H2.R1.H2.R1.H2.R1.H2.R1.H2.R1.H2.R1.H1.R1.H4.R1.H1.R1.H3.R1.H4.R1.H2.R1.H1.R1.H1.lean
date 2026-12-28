import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21a433849) (leaf 0x1398c2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb4d62234)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xeedd63aa)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e61d439853) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xe21b43282d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x11f80e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x79072)) (.fork (leaf 0x1a22c448889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12f82e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3bc758af)) (.fork (leaf 0xfa1d432855) (leaf 0x146685508))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12789e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722a453889) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x113e2043e)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13b846))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1922a444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12d8aa)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb024a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10e615266)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x121892)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xda1341680d)) (.fork (leaf 0x115195) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1035ff260)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021e434839) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe7dc8250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac668cb)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x118e2a452)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 29 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21a432829) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb8d6a236)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14624c41803) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12c828)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61cc29833) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd7da8248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1338b6)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee39c53867)) (.fork (leaf 0xe21bc3384f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x120810)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12620c09803)) (.fork (leaf 0x16a2644a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1005f93f0)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e638c59873)) (.fork (leaf 0xee1cc33837) (leaf 0x14968b514))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe45c124e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x116e2626c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 14 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11e80c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x87)) (.fork (leaf 0x19a2b44688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfadee25c)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfa1d439855) (leaf 0x144681286))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdedb624c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x110e1a432)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021c428831) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10a13f) (leaf 0xd0d9a244)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13225c4a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105e04406)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf61cc3583b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xeb5cf252)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb0d5a2b2)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x138840)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21a433829) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb6d66234)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x20220430841) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xf0dda256)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61dc39863) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd5da4346)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xea1cc1a833)) (.fork (leaf 0x1662ac51883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10a60d418)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1b42682d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc758723e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x640a813024043084)) (.fork (leaf 0x13625c49883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xff5f725e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3bc678af)) (.fork (leaf 0xf21dc39867) (leaf 0x148689510))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe35bf24e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x17a2ec568ab)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x114e22442)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19623c45883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf8dea25a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdcdb2362)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10fe18268)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c72869)) (.fork (leaf 0x10616f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xced96242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xba1540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x150870))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x131832)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe95cb252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11ae2e26e)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbbd702de)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023e4748b9)) (.fork (leaf 0x15224444809) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf4de2258)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x142854))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd9dac248)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xda19426845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xde1ac3382f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcad8e240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44c895) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1025fd260)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xe65c5250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3946a8c5)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x117e2844e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 29 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da39462865)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x104139) (leaf 0xc357f2fc)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x5b036)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14c868))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfbdf03de)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de3ac738cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x145683504))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe05b924c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b9))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x111e1c436)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239454869)) (.fork (leaf 0xf61d439853) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xde19c17827)) (.fork (leaf 0x1722644a889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10760740c)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11ee36270)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d21c434867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb5d64234)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12b8a6)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61dc39853) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x109e0c416)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1b43284d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc658523e)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x610a212422843084)) (.fork (leaf 0x13625449883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfedf625e)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1d42a835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c578a7)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x114621440)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 28 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca38c62865)) (.fork (leaf 0x1d61bc3582b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13623445883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf7de825a)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdc5b124a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x20238440861)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619431823) (leaf 0x134838)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcdd94242)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae2644b893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x103e00260)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x129822)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac678cb)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1378be)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1d61b435863) (leaf 0x125643484))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb9d6c236)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x18628c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf3de0258)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e61ec39833) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd8daa248)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10ce12266)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1bc35867) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc9d8c240)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1308b0)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1288a0)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11762744c)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3b472865)) (.fork (leaf 0xda1ac3284d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc2d7e23c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x4f01e)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfb5ef3dc)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23bc678af)) (.fork (leaf 0xea1cc32855) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11161b434)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x140850))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xd1d9c244)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xea1941a825)) (.fork (leaf 0x1b22644b889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x106e06262)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x104a07) (leaf 0x1478de))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12a8a4)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb1d5c2b6)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11de34270)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1d21a433849) (leaf 0x13a844))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb7d68236)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14622c41803) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xf1ddc256)) (leaf 0x1181c7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf61cc31853) (leaf 0x13d673282))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x124818)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee1cc1b833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10ae0e41a)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3a473867)) (.fork (leaf 0xe21bc35867) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc7d8830e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16626c49883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x101153) (leaf 0xffdf825e)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x2023c4778e9)) (.fork (leaf 0xfe1dc39867) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de3ac578ab)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x115623444)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x85)) (.fork (leaf 0x19626c45883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12e82c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21d439835) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdd5b3364)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x110619430)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021c437851) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x122814)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x105603262)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xea5cd252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac738e3)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11be3026e)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61bc35863) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xbcd722e2)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x10ea1b)) (.fork (leaf 0x15226444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf5de4258)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x12589a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10de14266)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde1ac2782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xcbd9031e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19222424809)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10c177) (leaf 0x14c691520))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe6dc6250)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c6b8c7)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x118629450)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 29 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1da1b43584d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc4581300)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x6a054)) (.fork (leaf 0x1a224447889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfcdf225c)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3ac7386f)) (.fork (leaf 0xf21d432835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe0dba24c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1171a7) (leaf 0x2bd))) (.fork (.fork (leaf 0xda19431825) (leaf 0x11361f26a)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1e61d439863) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x123816)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x620bc1682b)) (.fork (leaf 0x1b22e44c889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x108e0a264)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xee5d5254)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x11a804)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11fe38270)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d6394718c3)) (.fork (leaf 0xe21a433829) (leaf 0x12163b272))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb5563234)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12b826)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61dc39863) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd4da2246)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1622b41882d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x109e0c264)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xe21b42682d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11f88e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2102202402803004)) (.fork (leaf 0x12e25449883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfe5f525e)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de3ac678af)) (.fork (leaf 0xfa1d432835) (leaf 0x144858))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe25bd24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x17e2dc578a7)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11462126a)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea39471865)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11d80a)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023f46e8bd)) (.fork (leaf 0x11e23445883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf75e725a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdbdb035e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1161a5) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10e615428)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23a4738e5)) (.fork (leaf 0xde19c2782f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcd593242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2644b893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1035ff3fc)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e42c839) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe7dc838e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1be36c678cb)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13783e)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d639c71863)) (.fork (leaf 0x1d61bc3686b) (leaf 0x125643274))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xb956b236)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x18624c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12c8a8)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61ec39853) (leaf 0x13e675282))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd85a9248)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21bc3382f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x120890)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2644a893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215429845) (leaf 0x130830)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ee1dc39837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x128820)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11762726c)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xe21b43584d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11e88c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4e01c)) (.fork (leaf 0x19a2b44888d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfb5ef25c)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23bc758af)) (.fork (leaf 0xfa1d439835) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdf5b724c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b3))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11161b268)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd159b244)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x15a29416825)) (.fork (leaf 0x1722644b889) (leaf 0x151872))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x106605262)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x102a03) (leaf 0x14785e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12a824)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb155b2b4)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1388c0)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d21e434867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11b806)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x12622c41803) (leaf 0x149862))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xf15db256)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e61dc39853) (leaf 0x1418d2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c62cc51883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10ae0e264)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1da1b42682d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc758730c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16625c49883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c5786f)) (.fork (leaf 0xf21dc39837) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3ac568ab)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 18 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc05792f0)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5)) (.fork (leaf 0x15626c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf95eb25a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3945686d)) (.fork (leaf 0xf21d439865) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xdd5b324a)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xf61cc35863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x110619268)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021c43786d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcf597242)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xea1541a815)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1318b2)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23d4728d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe9dcc252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc728e3)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11b62f26e)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61b43582b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbc5712e0)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19224444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf55e3258)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61cc29833) (leaf 0x1428d4))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12581a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10d613424)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1bc3584f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xcb58f240)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44a815) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1025fd3f8)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x106a0b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe65c5388)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be35c678c7)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11862926c)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea39452865)) (.fork (leaf 0xda1ac2682d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xc3d802fe)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x6704e)) (.fork (leaf 0x16224447889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfc5f13e0)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ea1d439835) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe05b9370)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1358ba)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd2d9e33a)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xee19c1b827)) (.fork (leaf 0x1b22644a889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1021fc3d877) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeddd4254)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11f637270)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d639471863)) (.fork (leaf 0xf21a433849) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb6565234)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x2022043c861) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xf05d9256)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x720dc1a833)) (.fork (leaf 0x16629451883) (leaf 0x153876))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10a60d264)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xda1942682d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc6d8623e)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2402803004003004)) (.fork (leaf 0x16625449883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfedf63ea)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de39c678af)) (.fork (leaf 0xea1942a835) (leaf 0x148689288))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1622bc568ab)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x114e2226a)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 28 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca38c52865)) (.fork (leaf 0x1d61ec35863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbf57723a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13623c45883) (leaf 0x14b866))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf85e925a)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14267d284))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdc5b1360)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1ac32863)) (.fork (leaf 0x16e2a4538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1348b8)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239c728a9)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xce595242)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x420740c815)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x103e003fe)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1298a2)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d239c728e3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11a62d26e)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba56d236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13224444809) (leaf 0x14a864))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf45e1258)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1e61cc31853) (leaf 0x13f677282))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd95ab248)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xde1ac3384f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xca58d240)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12222408809)) (.fork (leaf 0x1aa25449815) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14585a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xe5dc4250)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba354668c5)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x117e2826c)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1b43584d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xc357f23c)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x5602c)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfbdf025c)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xea1cc32835) (leaf 0x145683286))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdfdb824c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc53827) (leaf 0x2b7))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x111e1c268)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239464869)) (.fork (leaf 0xf61d439863) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xd1d9c336)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1422644a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3545a875)) (.fork (leaf 0x1021f43d86d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xecdd2254)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11e635270)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x1d21a433829) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb8569236)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x18622c41803) (leaf 0x159eac292))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf25dd256)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61ec39863) (leaf 0x13de74282))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x124898)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x15a2a4528a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x133836)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21bc3584f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc8589310)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11620c05803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x168eca592))) (.fork (.fork (leaf 0x103153) (leaf 0xffdf83ee)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2023c4768e9)) (.fork (leaf 0xfe1dc39837) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1722dc5a8b3)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x13683c)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da3a472865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc157b2f4)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12e8ac)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1d439865) (leaf 0x143856))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12689c)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023e440879)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x110e1a268)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021c437831) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x122894)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x4207c0e81b)) (.fork (leaf 0x10d197) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x105e04262)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xeadce252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc738e3)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11c63126e)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xf61bc3582b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023f47a8ed)) (.fork (leaf 0x19226444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12d82a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14167b284))) (.fork (.fork (leaf 0x102145) (leaf 0xdb5af24a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2b452825) (leaf 0x185703604))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10de14426)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x121812)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xba1340e80d)) (.fork (leaf 0x10e195) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021e43b839) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe75c738c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c668cb)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x118e2a26c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe21b43284d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc4d82302)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x73066)) (.fork (leaf 0x16224446889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfcdf23e2)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xf21d42a835) (leaf 0x146685286))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12781e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da394568a5)) (.fork (leaf 0x1622a453889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x113e2026a)) (leaf 0x1be3746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3ac658ab)) (.fork (leaf 0xea1cc29833) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa611421803) (leaf 0x123896)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x152874))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x148860))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xee5d53a8)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x139842)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13961ab84e48117022c2b589388a4b099412844a189422502291c2c705860c22041c0830ab624f2280c2cb0a01148649c89050cfd147e09883e88a3b250432f851b91d2235228cc1cb0499145e0df82508a2b1c043c7424b84a2263c12545138f2a27743c94511902a205c189450f92022502286c4d10939142e3f087e71299134e26989151271140e3ce85028a131f5c3e8894c8a0f0b5c3bd85038f420cba280c2c9061113fe49c84d109fb022410244fb8b62205c2c644f7898224f227ac55b1266031c271c0eb01da0cb2270c6ef10ca210226fc939041e25ec10544dd826619f404484d7040913663ac893a85af24f43bb82d70ef51356499837d00ea02fa260c93306fa020c05f44b586920d1c18444ab87161f2a254c32306520cb224acdb11b810e061c08c0a891b0e0460444898702301a239c381180911c61c08c0281af035c58e446f81ae2c6a236c0d7163111ae06b8b1688bf035c58a41f583ea2c3a229c1f5161911060fa8b0a886707d4584442f83ea2c1a1b3c36715e110b61b38aee88530d9c576442786ce2baa20bc36715d110561d18a9688230e8c54a43f987462a4a1fbc3a315210f9e0f68a7487230e4453243cf8722298a1c9c39314ad0e961c98a5486ef291c1d2837714710f261d28a34878f24b42d043c3926215b21dfc92d0ab90a76495829c826b24bc09a43bd8f8e278c3e543a98e0a214a1d3c7e50f890e5619a85550a9d0e3e0718934871b30843848c2287032ffc0008c0086df24e413485b50d010dae03a806c86d3206440d831286cf2b941a08ae683eb2c0c58281338b6e16e449c8133127d057e58f8b2102be24da06bcb1106a22c4a005c00b15822b42005c3a701ae0e8c54c838515160e5453d839114d607d41b4836b06de0e041b3800b1b7e36f44fd400b801628221b3c367142d0e061c68a2086df0e04517436b86de28fa1b4c369149d07d61c78a5c81af0e8c1c281ed07220e4c5558aad15362a7454b8a87151229f453b8a6514ae035c1bb836b146e28e45198a2703ea289206bca471482035c49a43a7955e2af21d2c3a514460ccc51243a586d6289a1d1ca8d069e2a3a1c2c1ed072a29e20f6c3a3074a0e141bb836b1492292c5218a37147228cc51381ed14490e961c98a5887470e445334395872a0e4c1c78a5a872b0e44534439394a2000c529439194be0cd4530438f86d20e14526436986de0da451e436f87020dbc5164381871a0e0450f438d871a0e3c6de8dbb13f10e3e0058a06871b0d9c50a438586d20ddc51d436986de0da4515436f87020dbc50e438187020e146dd8db913ed0e160058a0487030d9c509437786d20dac514436986de0da450d436f86de0ddc6dc8db713e90dde0058a0286df0d9c508436b86d228641b5836f1b6a36cc4f8436f801627fa1b5c36714190da61b4836b1b6e36d44f9436b801628021b4ca0f06cf24bc505400b925627f2004c0091366002a1b1c0091362002a1abc009135e002a1aac009135a002a1a9c009134a002a003c009132a002a002c00512ba001a1a8c00512b6001a1a7c00512b2001a001c00512ae001a000c00112aa000a1a0c00112a6000a19ac00112a2000a199c001129e000a197c931125a2522196c92f1256251a189c92d12622512184c92b125e250a17fc92700150bb648f800a85d7246400542e9919e002a173c8cd00150b863f8800a85bf1c6400342dd8e2e001a16bc713000d0b463888006857f1c3c00342bd8dbe000a15dc6dd00050ae636d8002856f1b5c00542b58b96001a159c5c9000d0ac62e38006855f171400342ad8b86001a154c5c1000d0a4e2df8006850f162c00142858b12000a141c58700050a062be800684ff15ec003427d8af2001a13cc575000d09de2b9800684eb15c400342738a9a000a138c54b000509be2a4800284bb151c00142478a8a000a11cc543000508de2a08006840714f400342018a76001a0ffc52d000507ee295800283f314a400141f78a4e000a0fac525000507b6291800283cf001c29080048363001c28f80048357001c28e80048327001c28d80048323001c28c8004830b001c28b80048307000c28a80008303000c289800082fb000c288800082f7000c287800082f3000c286800082df000c285800082cb0024284800a82970024283800a8293140c004414789fa00220a2c4e30011050e2708008828311c4004413f88de002209ec46d001104ee235800882730e4c004412b87220022090c2bb0009047e15c800482270adc0024107856a0012082c2b30009040e156800481eb0a1c00040c5850a000205cc2830001028613f8000813f09f4000409d84f2002204dc277001102660a58004812f05240024095828e0012049c145000902460a18004811f0504002408d827e0012042c13d000901de09d800480e304e4002406f82060002035c0a1000901a604e800480cf026c002406581320012031c0970009017e04a800480bb024c002405b8122001202cc0690001015e033800080ab0194000405380be0012015c05d000900a602d8004804f0164002402580aa0012011c053000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x9841b7474b9282239440488d489f70d0427d47498b02196c1ca46d9849225fc126418b831624da071c0e301cd028e1a780a2894b12944a0449d893a25021f4c3e9127d1a1e34389388d071a0c49c46858d0a24e2340c6811271001e00386d886cb0d9449e474580021b823a0c855127d1cf642e893e8e6b215c49f472386ae246a38dc0050e351c86429893e8e33216c49f44f98eaa24ea1b1c36309f1030e06189328e2f1df449e47158ef224f21e1c08b07850a2600082888e271dec49e47118eba24ea387c75712750e5e1a0810886a70d4c1cb40bd817a24ca063c0c712651c3605f89328e1703044994709866600b2160c00505810fae1f5893e87e70fcc49f43f187e224fa1f7c3ef127d05361a8814c831f063c49b46f7831624da030c00300c11bb60c38936831b063449b458d86821632104c2091271082e1058938840f081c49c427b800e09ea106c20d12710c5e18b893a8dbf0d8c492431f863e24ea18ac31512751b7600489288db7234c4a046d791b62502353c8d71281141646a894081c3038449a40df81be24d224fc49f128110a619a854e8803002428243f98802101c4a5439388520e4c56e8ad515a624cc079893487270fe455f86a712662abc5598393153602ac54e46d5837e1b4e13082528313062449b46d1859a0b3c18446c38f8a277c3e540e581ca24d2360c02b06591afe45d86bb911e278444346318c6229121fcc3f91591187e30f8d848d73187c6c146a787f22b2a306c60d14e117ee2fd8a8080a700ec02982f28d4324f437887df0eed1a266af8d610d12119449f469b83de25d40f9469788c211444a546899abe22f46b0467f98ea0cac63b467d974a1a545d3467999861e8c6624677811224d233ac2f1020e0bca339c64103760cbc002832c8ce32f941348be28cd32ecc5da8ba5174e2e644c98b908c9f31d43b48c768c9b19fc49c464b926602fc4b780bc8c930be44af82f48c8f14243e5464591861724443463b8f3e1e6c4a6450d8a1a25022adc55b0c6724cc063895f018517c649c8213041914be22e8155086109a6134893483c307840ef8308894f129c4a044118b6a18721f6c15d04910f9e08e81f0874724dc08e818886e70dcc3d1893c86370c6c49d43858bde17c4189436787da24fa19bc3330a5d07d62f585e50625047608e893683db227440385dc81af31d419b8c7681971f543ec80b78a4616f2005c6330c76035c0fa839116020d9c20883e7001607b41c283a315c22b8c55780cb15362b4c53680b71265032e53a8a890c8a2a6c5698a7d019624d2322ca97150a2a545548ab915822b321f3c3e7154a2abc55b4411955e104455c8acf00162b8a31dc15f165518ce59e8b2e885b057c5944391885a18cc1fc8acf0722104455d463395be0fe45608ac887f30e445578ab687270ddc550439186ee0f9c553437787f218cc31d8391072618c41bb463b8c1a29ca319c5fb150518c649a8a4100a2290a317cbf1000e2fca316cc2f000a30c2315cc3d0e7630fa314ccf50fd233ca313c9371aaa112c6ab461f9b0212ec6bf460f9b420d8c6d144159b5200246d5441187ce2aa420a85fb070a2a1a1f3c4110c1e18341f3460f8bf62a12306ca6d12660204537438d8c1a308c610838d055624fa306c93b18421c1c6114609840a24e2301c3130e5a1f12300c9390b6a1b2c34345ff974a08d45d345fd9282150446945fb94fa022c53f45f998de320c6428c7518ee31a44d08c5e8a5724e42da86cb0a5517de2ea89408beb1bbc3bf45f3911e279444444059a72101469d42378c420a4c11b832e8bc3210c4ec8844868b06f44a542938c3a0a4c310433b868a0cec19645b9927204a42dc41359272082c10280850269177e4698940841f083c49c45dd9112273444844a3894625022edc93b09520cb402285288bb32504480880d11a5175e4018805062512ee47384bb1281175647187f911b5174e4b581f08ba324dc08a81a30319173e10a811503e51736271832d007203222e5c12f0409172639787350625171e1fd83fd0659171605680af06110eee1dd83b90611170e49e86f10faa238c2dd45c1800a05140a182c08b7f24f43bd89d90ef916f625482f28b771ddc49e45b9842a08322dbc205041602142d6c2170659168603f80be8b3f34e44348d3a8b3b1ee43de832e8b3724f419785530a061df22ccc807110d165631d894c8b27099429cc1510495014602885391275163e64c87731935162e33286630e460c4a2c4c811101e0c4a18cc3191275161e5ac8b6e84372e9410d8ba681cf039c49a457f8efe24f22bec79713761e521aacd6906aa35aa074c26b01d115ee07489348af30cbc375877e81c724d44b680e28117022c49a4577992e32aa2baccff06a634022b9c8c3112515ae6c5856a8ae3268c252456d8d1224e22a5c54b1b2915ae2a58d928a630e6c29844a7894e262424e455d90b224fa2a8c93b08ae0c6a2a6c6590b1914c64a084d10a611516487854487ff34e41ff8d3a8a97363c1ab8d908a9319bc33683128a8f144446945458b6a19fa2a1c281065d15063358669062514fe49c868913aa1a0229ec709127d14ee47c88ff129914ce37e87548a6325040e285308a0f141c49e4531896e1292296c7e50f9d14ae49c8667120619fa294c93b063a266c18c431d863a24ea293c6671281) (ReplayFast.packedGroup 6 0x1e523c0c5590f0122f634885670d0922d6281832f0df21e5a458c83f055e211a457c9390b521a3c34342b5856a0ab43434579927a141c28185590af122b6281832f0dd61c5a379c5ed04911a8649e88f50d410a6e379829b127922ae21d803d05e1207610489770415204e49b867510ba1bda37ac9370876046c37a816103111bd649b843b02360a4437181888bcf179c2f183128dc70564184439f8dc61bd43a2439d873e0e7418443b7903a25041db8813127d22a6087812d072d22962f488c3110d228e179899905ed228649e855511ea227e49e86f10f5d22663fd87fd06251b9e37387448dc31fec370488d90ca219c19743b187620eac4728504910b12e425d85048dc31ba437045a18b4224ca438c1dd03b60c22437c93300e61c32436c3b507660c22435c6ed12fa062242ec1a3034a0cb23a3c299088e0bc23a1c7430e8e20fa42dc25f02a2094a42cc937021e062242bc94111c620042824855926e19d417981890056042c196416d806605b438448539012202c18946fd8dfa1d123f7c7390f890dfe3ec837f12790af63ec87d5126610ec01e82f285770aec15e87208f5f24f43ea85ba88d724cc06389690e15109e3af87cd17621d941c08bc3084e18ac3f48b9d08d631543b487f1176618bc64087730aee2f1c6498ca50eea11b462b8c6d1906325465387ff197a2054667881719be20c4246884f1a26152c68f84531a6210546a0856b0c521eaa3d3c07b01851e9668c8d2e8f33346469544899a1e33ac244477f998e33623becc9f19711dee64f8cb28ee731ec6474769989e3192317cc4f18d511ae317846a8c5718bc315476597562efa3b1cbab17891d8622f8b948ebf2dfc5ca467396fe2e6a217c42f16dd189e5998b4a82bf057c5a2447196662d12220c4410f4a32d2220c4410f323282220c3f70efe32421fbc38d0efa31f21c6c38d0ef6319a1c6c38d07ee11042388c14871b0e3462843f78c1e0fdc3b98bd48c1f15843b48bc08ac3157c3b28bac8abf117c3b18b9688bf117c3b08b8088bf10bc3af8b70885f0dac22f8b5a86d7057c2178b4686670cd400984b506d5057e20b815f166900b6007800d0666012c291802c8a9b18e40d9867289e7178c3fe83410b62165c2a644db8fde15821e4c91d0abd04de26d8136853f13cc14f437786ee2b141e4862715b5105e1bb84170c1e2b1a30fc7a70c3d0d561aa87ae909f1e9c3d7484d9a6e351a422cd351a8d210e69b8d44906334d46a248279a2a349240bcd151a45205667185fa900f32fc66a47ff9982334a3faccbf19a51fce64b8cac8fe331c464347ed98e6321a3f5cc7319111fa62398c5a8ef31de462d438197960e023efcbcd07011dde5e687768fbb2e8c5db47cd97422eda3decba317711eee5bb8b8a8f6b2de45c6400b80162d9a3d9c00b16c90dde3d9837715451ece54f8ab4882b366420a446f9b2e1052229cd991b3910b66cb8d9c87230e445a743cf87222d32005c39100162d421c9c3cf166d0e463d9842d08de114c1c9839115fd1ece1e78b3a8f630f3c59c44159b3610522a5cd8d0a95187e6be861e8f5f35ec30f46b99af21ae23d5cd770d710d566a983548f4f35441aa46319a9e18c2314cd4d0c6118366a5860c8bf733c42fd448d99de12322bacced0aea18a467c45758aea34123d2cc9d0f3332343bfcc790efb318c3bdc38d189911ce60e84728ef3307c239446d983611b2235cc1908d518b660b846a8c57304c220438d88e218ac3168c11071a3092316c62d186518ae3158c4087032f7c1c0477797c20e02219cbdd08651dd65ed8432884f2f64213467197ae109a317cbd307ed11c63b984710c5e2f443388be68c5f18bc5fa4773977a1da65d4876597261d8e5be876196da1d7e5ab845f968610be0af8b30882f2b641e4415f8c4e057c22f842f15ee2b5c20b415f82be2c8a313cac30c1f2a7c55843a594660e9224aca310749105624a84150c1e369a20ac4151b5d125624a86270c1e3692313c4151b590d561aa8d670c4e35721aac3551ae118c63188d650c4e356a318c3551add18363068d630c4e3562306c3551ad917ee2fd862919f917ee2ba8d08891b12343148cfa891b15d46834489891218a467b44898aea340a239c47309120e3461644898c5a30ea239c62b189111b62368473071a30aa239c62d187111b63158c4688d711ac236838d185111b63168c3688d718ac6224441888211ac1c68c2688d718b461a44418c56310a1c0c381088219c45f744418c5e2ff2219c48d086619c45f644338c5e2fea213c489084e19c45f544278c5e2fe21fbc47307ee19c45f443f78c5e2fda1e7c3cf08da0e4c57d8440879f057c59343c9879211ac219842715f10f260af8b24874b0fdc2fd860d079e0e941e486308ebb00fc49943b187621ffc49f475b9016165c32f858c871733a4673838b19ce0dfc674438b8fb224f2060c93507161fb449d40bf926600f406080bf05de259c19d417582ea05dc04a85bc8b2b1e7c3cd85950a0516de2db89388eb3046c0f846e180021cb437f86e08eaf0574124454f866a154c2a74557866a155c2a745f5927a1ecc2fa406d866a01cc03647558be6223c232893a82130d041cf811102111d4e19a80a5011201b22e9c215022a174c2e745d58baa25023a8c34102c604b4084420592720f8c1f2820486df))) (q (q (ReplayFast.packedGroup 6 0xcc4cb4a2781de03c41fc84e28cd32ed43348b8f173128964468718944724042ea4a2181821b0a50fc28f05f5265e18485c50e11251e4a3891b065d151e205894a8a7b195c2a342bb974a0aec5d342ab855614f22a1c2f5132e0bca13fc27f0d0a150c3c849e38a22278a50ec7a309c9286e21a85bc837306d40dc894a943302940538308942f0de44a54a1586fe014e33a80530659284e4df8d1e82b324dc0ac8a04914f1af445386de942304bc496440d881a21a449f4a0f8b06160418947af80fe02043d7496f81be25bc070483d823a20f23c7c7e50f1d28363338a0b920a23724e2c93f0e7a271439a4a09808a038a503c4a905e902060408932940b24dc21d89fc940721dc001832c9403197447488dc93ff199c48188dc93fb00f40c445bd858a16f24fdc04501cd27e601c870a8127024c1b34121927a1ba4471857e8227044c090864893ef1c043a24603874e1f94399860292db24e4106896d041127d6027893493e3043c0f547ef8f8a1fbc4f849f38e7227c639b85488e071c0438183f293df00e419645858b0a247406349e58ff2278e48088dc923b24744994117822e0ff41e949e1871e017406f40ab815624d24efcc5f127631fc640864f18961da24edc03d08860bc24ebc941122e1a9a4e7c70d00c61c2a4e6cb5316aa06cc0dd832c9397062404786f6812307ac04881ee93930a5417c4945826616d41b348d581de03c44a5410d821a048c1cb481589e21412383c937023600d40ad81888a8f2504481854685571c1c155893a882f0ddc20b8957157d1ec613486cb04191d761bf80c10f9d1a261a8832e885f1a245a08933128a2abc597842e892b125446a461f892a187a1c5c38b102912263ae838b0911183624a860c8aeb0e2c2ba462d8d121ec2315c8e70c551586473862c874b1a241d28561178911b6473846c8fd3239c3f443938d120e4a1c8c68907210e3634488e7074a0e323b0c689074a1d822afc689074a157a220c3a511ce1a2422043f7874a1a2447383f7191d057e1d2868902bd183e34483a50c1d271e1d286890ac22efa4e1c689074a10ba1b5c689074a0daa20bc689074a105a1bbc689074a0dda213c75d11ce12541c5842688bf1a241d2845f17351eee00587ba8f6b002c3da484f892a213a1aac49506a918c624a86308c53125431448278eba209a40bc75d102d12361c5848c8bf70e2c67285fa93831d7468849bf8eba344a4dec93301da00dc06349b7825e0e5a0b3c2610a2d058e0b18167061126d6098820c8c8b17b432249b384362eca351c8951136253215dc6a50d460cba0fcc6630cca1b2c49f85b505760c4c2f381f908210d4e4c88353129526c638a89d70e2526be01988a2935b09a43658939038a137a3bccba504662e9a3bbc32900720bda219c8e707161d7424a89391722086c3af8baf0ec62f24219877708da1de462b87f118da15dc64187f5192a20546538817197620c4667884f19be152c24689731a2615ac68f87ab1a62350431447558eaa223c45d893e9357250433389050db5269e6a08d430b3e34a469649a59a7221dc69d49a384c202a4126499f90021b5a4cac15d04a1264619283271295263625482a5063d262e03f80810b7526263ea87c6930701e410b81f292ff24cc01e837d0b412526263894883b3195c32e893903b2097c128497d927619fc64149798a961eac2b5897292ef12dc0e581f092d71a044e7864c881f21a4207893e8f67227444843cf91c61ba441f400b8d121ecc1e78b4112ea25ac00543cf879e002a4bac1a916591d7668583b71a191a26579811d15e91256344893b118635821d2c3a50eba12524b9cd9f082925ae1c98390915b22b449e49698152056c45f496782ba257622b8430806324cc05780310e1921e608d818890ef21e443b832e92b702a42c949599206203446e495795aa03cc569494f929e1c62058c0b10f8d22f645e8938917f012c45f49559002237245fc0310e110b4616888be92a711642184951854e0a224a7c2d10e410cc6198832c85bb1e3c16e879704f20cba4a4c07f123d251e5d2869d174d0dde5578376928b125401f83a4928731fc498cc5318d11d9e69c88791a7506a65a981a916a914d649d87670a6916ae2d5871905661892497c91709a21a9a496c93f06ce266c1f8492b9a3634b2494c0790b8d080620885b50401249e5a9864116a924965bd8b82856324e42d48625056215b2491c9390b521a1c1588624924309dc197491f823607aa48ec0ed1269246e5d2869f174d1676661859d19890aa6140827d0e2503f607e832c84ff1a14154864c83ab15fc13f85ba83a72004378889d116107260e981d50611071e0e381c90611136649d870f13b6136248ccb530c722d5248bc90109ae24fa489c4e30e15241e2da88bb08220806100862491e71a3447941018aaa0c4a041c0830e1903ee56a8ad301f6040419648fb8b1a0c4a47bc93504ca037a479c693129923b665d8cce846f064c0c28203046d239e606829b181d238619a830885bb24ec37c879705ba1c4245ac8b50a061e4a45ac9bb0ace22d229ac5351275236645d841091af347c6988d4086e70dcc19648d5909e18a42a587ab085a15ac23748d391821b72348c691065d233e5c18b988a6b23344ed893b0a6a230c26c48cd927614d4461870e9193155421448bf85be) (ReplayFast.packedGroup 6 0x4a43aa8aab126e00f417a8ac90951024e49f8129012515962b2854e8c7f24e410a812912d90cde22b8754862b24ec18f896306350a4e01f893909260d1c49e80010e4e1f544c487cf015608dc2c1893d11c62a7c37887850afd08de1308518843f225c459889283ef197c330831281bb24fc49c836707d225b422b87550132050c55582f505e20c942548383043e1a5a01fc03f126602a449a403f8936124c55d8ac5120a00fc4c98954807f0374556893b0172031449a8293092608dc06e87c501822ab4562849b092602e4062803f00a20c5423281f708ca24ec22b8801110d07de49f880d110e27fc2128248807f0d1c49e80dd155a03140508abd0f8e0dfc49a87c501822b1448284930172000446c893f03ee24cc482803f066e15044aa41f783ee146433389548aa324ec231804f06290a4e0278ab0846f09a4365851883ef24ec178870b1556034c18a846508ae222a06ecac5120a126c2498347127a00040558ab90aa21ce42c181f70db21464134823701ba14b43eb87e5157202ac482816f0b0607dc36c851904d2230c46982930c422a4445a863f0b2a298c33d895481bb02ac000849309362ae438788d10a82199c4c981f70db2146413488d9126624fc49a848b014202e406280f51592281c22b83e907e6023425480dc940f291c443889d1556119449b83e907e600f40468a068e1f24145628954846f24ec3f288c30e1e0a4c11b88b48aa300044828ac50a82255206ec55101ba0c7a564c93301d62912563c383142d2b161a388e312792b0e2d9858c957b1c9c4c44abb926a24cc05486f2957302ac379451f8a3e24fa55bc7310a592ad6471895495671194209888e956324ec3e280c1062a1194231845d127e20344434aad8e620e9a28fc4630a3d085e10b807914b12aae225893691cf250440087dc8723239c1c8898516910e461c88b60930b2d4c5aa898516812aa642988fa850b09cc1428312954f01fc0f5898703d10a8e15182888a3f24fc268851e954b1c9c3fb8aa39176227444948bf82c222fa550c93306fa00f43254a9f9002152446e4a998026003c49f886d09a204bc1b34a4d865a16b403e80679496019c52680a2952f32ec6988ccf14e6284a54acb2f0c4e24dc5ae8b5f03522d042384713927a1f64389453d800206040f081c9128214f449c4a9381561f12548c1f50c392a3e2ba8a8d8cf2332a545c1f100ca0254254405180a224d2544c93f0b6a22ec3904a8780fe07aa3cbc503065e1bec3cb4a85974a08bc5d349938e6e1ce42a04827849225c412747dd91c6209a3dec7dd0f7a2e945d38b9d1722264c5c74a8391ca20fa523c739111127560e58252937f075c4d14827928214144ea86d6902f1c9c523438b8716209a2fdc5fb104d19c62fd88168ac319c42b048e787222d8a413c9bf104d11ce4df8d2088db11b4473847318b924562368c58919711b462b448d99c21232232c465117624fa26bc91509ae24e2232c465119624ea535c5d714d5299e00a8a66934306044d04a8182f605bc39c8a3a8b5716ac49f4a5f8302297a1d4c3a9127d275e26889d6933f267c4a048bf814e22fa379c5e90de522a60a788a882db0b2c0b64333801a0cca514c3b314511a263b5833b0eda1a222a3cd391a7610142a349b1936224f21dfc081077d0a7614d829c8c4f18b431347a78f4e24ca53cc72714f2291a53fc3410611294e32a8a5294bb297449c4a7d84d209844b5c96b127129ee39c87370625039e48086d681c324d4073897101c129e6222843f12950ebe48286a6875b0eb41d7830894ef19742824a7591c62502539ccdf091929c62e4893a94df135c36b451d9282206c28e404d809a1c22536c44906c529ae18981f50b5e194c5304a6992821ce41b486da94cf21b44a84a659002238c36b4a63920a1e4a530c5970b19297e0bd87011341297613084de94b71bec483832e94b3072c0f74a5791d2295632b8a0a94a7155451540b3816602d418440ab815624ca528c5d70bb9293e1c588168687167c49f433f867e0d0c4a5481d86d6270c2c381a916810dd61ba8679127915ee68b857a8923124423c8a4b148a24d405489328af7329465e8ccf19be2072072c93501ca258c2bd4a4d80b6017c0f74a45926601e431949c1999615d64e08cdb0ae9207624689bf1a3e25cc4e08575148a336a035c81d1271019e033806b03dd292e031806903dd292600f8017127209842db4a478e761cc417c89911275269e332866306250dd66618375198925ce68b8d1b1a662134427854b12e615ac3d589a70c511b7e47786de948b332c6578cb6868731d41a18c769343175c3748744867f31dc19f8c748eff31d44d08c7689131dfc24448118b0616042c4418f8bde2044443418d926e063c4b0818c948724fc1fe81291259290618987370f8928fe49a826101c90ea645c83a8947b055c0ad8308947722ec51cc1f5110d01960f5806503e128de49c8b8f0cfa28d65cc8bae882f24cc557841691af1fa45e387f10eea15dc23687f518ae0e2c6368817190620c464a884f194e152c65d8973199e15ac66f87ab091a18a44df88d6946717e44be45ad842a16b2518c933007a02f2082c3e9020a0fc2517c8b3118218ea2a2c5451271148649c85690cd61482516c7370f8d28ae2b4842894530d1c14782c312a105c60b8800d0596)) (q (ReplayFast.packedGroup 6 0x1094210882712692cf63b487728dcb1b944fb4b3b815224d259cc939127e15142b38b37927e243c52d8a888bab24fc2ea894092df25bc49a4a77928223a453b4b3589c6038a57dcba515f62e9a599c6cd0db91106220867909112cc6043832c963f16bc2c64943839a199c12446fd98c224ec625867f12850106020893e8b9317942d78aa28a5f172437e44138846107420984210a5e17a4212895d127e119449c8b1f0b6a243c36582010c9a159c44646fd8dd2200c37e4b2d8dd21bf2595c0b903e51c7e44e871f1125248e0e783969243248c300894f12421932594cb2f10391b8e37786e295ff1ba42dd4af98cda19bc2e485490dfe268231cc6390c820cba48bc91709a21b5a54dcba5045e2e9a1cbc10f072d010648783a8805f00bc020478d8fc21e3447986828ed71dac1974709806a1c2418282f48f571eac2b544179536105a46bcc8b15fe235a562caff1589207657c8a9b103915ee57f857a92e72bfc4b9443399162bfc219442f95362be4217449595fe12523b9cc8b0ee50e9654d8af907491fce64587f28aef322c2bb476195362be43b0455f95362be42af444199162be454d8bcf0881057e54d815e8c1f2a6c57c860e938f2a6c57c89c693872a6c57c89c286d72a6c1b5437795360dda213caff1916109a2c3caf90b0d117e57c8a9b08bd1eee57c87ba80172be40058b771719152e57f854a8ad72bfc2b54b279916324a592caf916e92c8e57c8b729643322c64a45738bd22274400871f0ae5175648085d487a7046c25b83d2963f10742098423084a1084232895d127e16d43fb855c808301043844b1d860a038a348c68f0d210fde01a802c871b2be46458a9b071a1dcc58083f692f32bfc1aa89789637086c5c74b19926e04540c6809503e121de503834f10ed0a1e1418287107d2a3e57f8d170efa33445398a13151e25ca58bc03d017920f608e884113d220f258acbb116f61d7a4fecaab13fa24da589c8e300fe24f2541c59715051f2639887c8845708ac4a547638ec61582588c1330c392c3e49b803d02212c364ce82ee961701bc0c44b09865a12a414582f6822324dc0888b07888e0622582c89d10022222091c6f115b5042e091810b072d2c0e22382ee9603317c3bf8c6095ff2bfc49f8d871222362257fcd8709ae36223dacaf916ea1ed257ecb9f0cd1214609984d710a224b257dc695044a24e2117c233045e0cb257ccb69039a2daa4d9c93917222e744d94af784ba1c5226cc179127614dc26c4af58b5a1a6a579c02906592bc601d83290a852bbe01d85bc8e67284c698472d8e5a1ccc1894aed8362064c4464aeb8bd21afa371c865108d05860b086e280fb174c03e4ae98eca18aa50dc32d0072286a573c2610166093203ec5ad065a01f40f94ae5926601ec1be80c2938b09840ae80a909e2094a15fc2bf05be2712571c26101522652570ca9b126a2b044ab836a94e31d1418944d994e21362107c5ad041d2a7620b8a9b953602ac54e4adf970a2e644c4472b98fe15844984725919631b22b7c7250e560c4a1e4c3bf079215ba56ec6590cb60c4a114c4a90452264256dc93d0faa15fa56cc08100fe1c523a8c86d0ea127762f7858c8abb15744ee871895af047408d883e87db09f42df402b83960fb2013c02700560bd2012c937006e00943764a39926603b451c45f998ea0cec63b42bb990617e463a8c7713ce314c3b582bb15ab15845d78bc28d1331d43448c76959f2b3c36d4ad392661c2c063837f1315042609781088ac32f3c2b0462b979e18aa3bacbcf0ee91f7e5e787de87032f3c1c0438d979e0e321fbcbcf07ed109e5e7842695a324cc4e58912959f274436b4acd89761b5a565c37d12792b16693893f08e634c442684950b3e350255dc1cb104d12c62588362947324cc01b846a8e53230c51c458b8e52162a46bcbcf17121ef45ce8381124a235a55cc4d711b928ce6378a328a37146c4a04ab1926a013c47b4aa3900a2982531cba50bfe02744a54925976619a433e89249493131c0f54a07881a103c1964a0386fe1f1a158c939056226ec49149ff92721b2c4d383130b5e15b24f3cc750eda31da4c4c21b175d126e207849a8f2b1e8413a879491a312cc1b148b58e6614dc27c48ad927e1c844f3874086631f5438e87ce81af31d463b80d70661225e47189e48f2f02a44d1824d127209a42da86248eab064c0d888ac8e1f02e41f346d986fe1f54455460382f205bc2c186028cf70014197449b881a280a245ca4b148908de03c80c8810b24e4130820b010a1822046c08d07e5037628187970ace144a062c087149102e610c8213129500fe00080c501420d1c49e803f0172037424989390e620e9c05582371269037639883a7126614b43ea837f141e206c45288ab126d02e649a80dd126602e4480880d007e24e42498347127a000407a8a0f0cda238c46e4293810e039206ec0b91266037440680a1018a0a4c39c8a810f8e0dfc45589368527124c01f8939126603d405c8901101a0d1c49e80010a92238c46e40f5815208da06ec0b90e4e0d1c49e89890156203424d84930de62a8a05cc935126602a424d848b007e24fc31f829301ea02e449c893b0926028406286f3100219ec06e84a9010e292206ec93f12760c541eb833701ba2aac4af82f88cf703d405c893f014203141f9892d08ae) (ReplayFast.packedGroup 6 0x2f1c3ba88cb168211c466b87b50f7a0e043f48465127e157449b803d1aea32bc33c8d4912722e3c0208b991276318433f87f118da320c59087f30fea0aa449b8933015219fc49f8939121e2a245ff8b8f12822a0466b8c4b1aea32bc5dd8d270cf22cbc1c98391164a1ed46a485ed03ea092c2b4826904ae0dbc2a2859f10c62184142825d056613a40a38937007a11943c181370ac62aac09d88910e761efc50b85bf095a08d403f8a588567144c46987cb0f8a163c32387710ede21fc46b869915ae25dc68b42a9911e300c443873b05ea0c8c605860d14c1088e4df86f3049a24e4447879704d2243c0208aab05d20acc100893b166e03742b185670fb20df41b782a905d60adc176850a826f1f641be85be826b04d449b8933189635d44a08caf177619e4597839307222c943da8d4919ae24d44ab80a9137e24e45c780410cfa2b0449d8c610f9a0ddc33f8381152a1fa459187f117122e744928bc70eea232c6368c8316421fcc3fa842f162a2f0c2b086fd164e32a465d8ccf14e617ec5628575199632dc651897f193104d6232893f0aba24dc499803d189635d44a08caf16822eec33c8b2f07260e4459287b51a92051c4c78cd70e4224444878939172224d41308bd70bda055c447888718061cec39882f505e224ec630813d0646088c1be867f08ce1f3464c8469082e0e0409b8a9508e21fa409a8b230fe2021c5c489b30aee27345e387f50b0e1dd456f88cb178631b42b08c830dfa2c84606472199ae119449f855d126e24cc01e8c4b1aea32bc597839316822d245dd867907222c943da8d490752253c49d8c610cfe24d43908bd70bda223c4438c030e76158c17a837d064632645b18b5d16462e243de83810fd21fc42bb87f5082e11c42c38b8515fa2f1c3ba88cb18da320c5908ca71976333c53985fb16a11c864998bbb08ca0ea449a80a912ae24ec33f8c6119ae312c6578679165e0e4c1c88b250f6a24e45c7867d15821f341bb8381152a1fa459187f117122e744928bc70eea232c6368c8316421fcc3fa842f162a2f0c2b086fd164e32a465d8ccf14e617ec49f87210e022a042ae8d75128235245358b510ad2223c53e85ed049530365938c0b995232ec6678a730bf62d42604c26103ae09323b2c76104361d925a8cd27127e167c41788311a2e2d42603c7d50e4e1f3a602c7a3136124a65ff8540905320a44944c0395561fdc5594c018e6e297a5ffc93f121e1c044078a888e371bec377871a92d716d44b54bfd952a2c8a5fdcc81164d2fe6499803d0e152fde1db839b14ed2fd651e86d2961f24dc0ab8b0e97e7160453d4bf198a62f525f2cbe5175d2fbe5d585ed02cd2dae37e8b6a97db04a41964beb895219223dcc7390e6e29aa375c03d070611242b143f78dd61ee456d40b5816a0fda3f1c7d10fc61f3a5f4c26504a52f9e1ab88d4924324e449f85e90d9616d44904be58cfa2e425f1c89d0fee223a5eccbd90c552f8651e824893132f5c49a4225931224e2111cba5174e089411184a897bf1cc45da4bdd8e622ed25edc4731a612f665b787648827194c2094b3d989624ec630867f1679279e63a8c7713ce1daa5ebc0a902cd277e2e282488eff2c9c3bf89de97ab31a45c54bd384c2145a5e8ca0f15792f3e58a821b175d2f3644e8bcb0e4e16042c185d711212f2e3ea87270f8d2c1e49b803d160d17560cf8b4087fb24cc1fe8a270ba92f163938bb497830edc3d94259927209642f84bbf978e1dd25decd39140e34ea1e9c39b0b8e0f4a5dcc3850bae223a5dbcb5d1645158e2b182f0976b222c4f48886975b175c0fa888e97572aac400888e97532aac52849c9864627225d1c26104a11f764a088010fb92e8605c81ee97371f1c49a80ab172f09841254b95821e26da5c9c54d16a92e3622383d2971731fc5934b81807a1bda5bfc0790951158e17e82ee8a9f158c2a74b7d8faa283c1de4b79860e0c443244339867202e25bbc1cf03a20c22384c2c70e11285e4c88a1712c12dd60548166930f0de44b042c186460b02103c987040d2dce2c38b8496e320e441a85ba96df161c3af46b983f2221a306cb15175e161c3bc89cc8ad7183435c856a8d131da434487728d471a8c4474b1198aa31a2395cbc30e562c9a104cb1104112db663f8b6b964e328a5b4c93702a206325b3ca9b000a251a5b2c11509512d8e5a98b55139a0d3c31c4a619786298258acb8516292486490893e962b2e3c51b8b9916292d8665b89c09207240c4c98b5b91c623725accbc30ac12d5e19684a9058100ee01d832905e92d465098d311a8225e63148978969f2aac447451b928207dc28d4b3f8fee1eca530c5610dfa2c9a4b0c2f912c20bda307c60f0c55242e3fb888691a7242c4694929905615fa2eac70b126600dc49480c288471bc447181d482db05b422b893b1266108c2ea8936919b34e443b8d3a8edb283c55646d992761db446645d58db22d322d9c2df0afd104e2d98a6082db24cc211841308ba24ec5a686d9126d012602480a702d903f607b80fc805b00cc0164413967e24cc21189370db2104c2ea81c5126624dc49a89c50ba9104e49f8939121e16d45a6893b08ca104c456866303f21c0450787c6969b1f9439887ce96970c0418284a901c602ec2e74b478706234236ac0a90da92d162658b43895a129259fc5d50396)))) (q (q (ReplayFast.packedGroup 6 0x148c02f4217921602e439d82f5042e12b450b8255042224d405480871695085e0eb821716ca07c202fc2f50dd60f8c1f2845108c20834102805f0952088410e8a1681c324cc49b803d061e300c2b1837d1932335c5bc8c6100820f7c1ec813b165e0e4c2318b41169219e42328d490cfe312c5dd8391001624e45c787510082118c49c8933126e00f41878c030ac604ec23280e108fe300c1ef83d907c611444cd846108ca2ed411d8935015224e42da890f007a1bac09d873b034a0bd419a856914a619541808305147a1f0c341838f05121e4c34a847911a911fe5da8935015224e42da890f007a1bac1ef83d902760f8c228899b08c21cec0d282f5066a15a4529865506020c1451e8a7d0f861a0c1c78289049a1e4c34a88d508fe2872070c935015216d448789370dee092c1348a7d0822189404585670ad201442a681a501d61d74070475196f6242c5c687f7170e1cec4818d170f7a2e7401d82f51aea152c191832b0fe22a6c2bb8bb3177e232c6368c8310c21ffc5278ac106ee11c44078b8317322ebc5ac8c5318d22e2c6518cbd151e2cf4574875f0b0e24644e68927069e0e9223cc47914390c3e49985ed061e2dd449a430f926e0104499803d07be0f6409d84630bda0c3c5c687f7126a072c054825104ae255c597839307222dec5c38b8f173a24e46258bbb00161ef42a58d1719ae0f9449186eb0bd617945a08b4908a2118433c84651a9219fc5578a9d08e2203c4928bbf11961fb4564897f193215dc5608b290bee1d7c5ac8c53146621843ff8a4f0f161fdc33f873b12061cc450b8d7518c217fc63487508f17224452f844b0626272c19a84a90a460bd23a8cae917162cf42bd430f827624cc187878b126617b409d898f061e1d4449a478b937e24d2187c13b1272243c2da893501520c3c38087370ec91d460548ba285671e2c3f382b283bf077c00987508fbf05ec4d041718022003c0b8446d8fbe11b21c0c38108d91fa63ef87e88a970e043f444538a96114a216c54b08591fce59087f290c72c8465448619642329a1c8c39116491dd65e48774901f2d7c59144278f76109a3fec00b11ad032e49e834f0196075229ec17b0a7907060e08b9487ef0fdc49e4423884624f23dacb4512811e5e0eb89c489b305bc26c475583ce1d523c6c7e5127603044fa83188edf22d449d476582f62682329c01114cd104e3fe84128b93194c2e4402d814e00b22aec55d127d1c265558ab2878f04741e3446788ce2c522fbcadf16290a160fd8284834b1cdc39c8a6a8277250448085f6816b056c05a40df82b61c22020c465127e010406f813b0edd010e01b80ed034a010c030462b8eca18aa3b8c9230611063e2ba877d199504ee39388110b0616040c7813a8edf2f2c06f476b8d962362390c9390cca15a436585448e3724d40768a088dfb022418446e583a21afe03981ea8d7301cc3a94699999e32bc65d40df81be1fdc49f46478ad223222d5c153029e0c222c7c9c70c551636398888681bf24dc499803d01be06640ce80410bd211940c58aab111d15be57c88968ac324e448786cb12d5132e36586510d690abe304805f0419093e4848b3281bf010449f84650bd2037c4a08901101a177c4f98886830f1dac1d240df9266010449f80df102224dc49f85e9180600f423288870e761cc417a893b0e6e0c8c1808305141e24fc2d8855d126a02ac2f486b10d561634312811d055e061c59c81b31669037e265893f0fee24cc49b893f008217a4601803d0ac61f643e38a2d08ca01044998937007a158c12787d90f961cec17a8305126a1ce4060893f03ae02a413089e101be2d2c0458add119213cc53d44cb955a24ea127c93f1272243c1274469975e1d8a233cbe515bd0ce619c85ac882f32bc65b43a58a06223438d832e86df152444b42eb86a2140a154c3a50ac1093e49f85e912721b2c48386b9124108d644e86f1107d010649f8235126e24cc020895b126908d64a089010bed059e2e984b9149904f60e5824e825716c43ad4041927e010448085f71266010449f880d02560aa449a412b839624cc49f8041101a24042328935015208d44998935015224dc01e8167039624fc020880d15022404232814708f613a44718955125224e45ba8bef042e17b44438bdf0e7624ec32482f1027a04ac25480b9022a07c211ac9bf0de6146449c888704d2264c2d58b3882cf24fc020880d120211944748a5711ba24e4330865f14f6221c2f6898912650106499893f05d6203c020894108ca24d40e580a9178a2f2c2f685eb03ea0a140b3825104de08d2187c5ed05db07d4125856914f90bae4998041126a2504154893e85d312dc48f42b786160c3c06f42b38f1a24e2154c7270dca02a45e586bf150228ec2f6828504de2f5c125823584d21512111c5ed049104ee2b786e5062504d62c38672808324fc3fb8941127e01042da893903ae04cc49b8933007a119449a80a9137e09840a384e9049617b460188870e761cc417a893b027a0c0418289e1071e12a446a84cb04420832020c9410396119449f855d126e24cc01e89350152088c49989350152250409a81cb126e00f449f8465008209845eb85ed1806221c39d873105ea0bc449d8301060a27845a5404198962eec597839307222c9409a8b7b170e24cc49a8ac106ee2a545918b8315fa) (q (ReplayFast.packedGroup 6 0x17e47189930475009e6258bbb165e0e4c1c8800b004e2dec5c387bd0a9619fc020846316822d241bb8471101e2e0c5cf8669177e232c3f68937016a263c06f805f1a52038c228899b19ae13a433c8d49028e24cc557897f007a255c40e8c990ce62f3c2bb8b5918a628cc43087ff01c224dc499803d09d2263c23281470e760bf42918bb5066a01cc2f585ed1752031c4e584e311aa170425681ee81c3044439c87310e6e31846348b8b01c20cd403981f50bae031c38488d5095a085a088c933016a19fc2288cd709d2263c33c84651a92051c5da813b0bd617b4630824b18d2095c5c58a1701c212b419a8ba9042d0436013804108c624dc4c780df00be34a407184511336055c0e0810d072e04cc1eb8d39171a345c5bd8b2f07262d045a48ac106ee11c44078b83171e2e6449a893702ae092c12b8269021e06341a08c4b17760e440058b870f7a152c33f8b9f0cd22efc46587ed19ae13a44c7867908ca35240a38933155e25fc564803d12ae21644fe881d193212a42fb875f0aee2d646298a3310c21ffc5278111126619fc6a4873b06220b4c2ee8c610e1620040788d7514c6109a088ca170bfe12b457481f10c5e17045c589cd065a328c1c681bb197a2a3c3128d750bd6148453d8a50804f017c694867f131e038c06f8c4b165e0e4c020846316822d245dd86790722002c49b8933126a2b0401e895706ee11c44078b890f7a152c0138c4b17762cbc1c98391001601042318b411692263c560837708e2203c5c487bd0a9624dc499893512ae00f402f8d290cfe038c06f84511336335c27486791a92051c10e842f0682055c0888b850496042c68b8b9f0cd2098412b88f5177e2e3c51b88cb16b21fb46298a330fe6018c64c88610ffe293c1838a170296151c182873114f6318432a823b1aea0c3a182c3070cfe24dc09d8304843b010449a893301be038c49b803d016a07f41c7873b0a460cd410e438f98962eec59783930722002c020846316822d24560837708e2203c5c487bd0a9619fc49a89571a92017c694842f170a2e7c3348bbf11961fb449b80b5007a07f464c8577155e335c232838f11ea312c1c9839100162d241bb8471101e2e243de854b0cfe2e145cf8669177e232c3f686790e621ee4630833514a6155463683090f82320c5148caf0fe632642df82d70fea21843d080e1171631a46298b5908ce04e422f438f976a04ec2f68c61049631b41308c83146e1cac0208465176a17ac2f688f5126e00f433c8d49193221843ff80e1066a2ea40fa86490ac6272c37483230fb20692013c9b3177e232c3f6846508c624d449c8261049617b42748157176a1cc46308b91016a2b0433f8c4b19ae263c5dd842f03fa17dc64c8b590aee314c51988610ffe2f54013430f995e1ff2183c67f0e760c44182cc6117aa23d468b804108c62abc33e8b4119ae19e46a48b2f126e326410e8ca30caa32f46678a73142634c4426823b1aea213c5478453167a105457487ab0ec218a45a98b551a822b240dd8bbc80c700f42358aa11472018c513835f16ad08ee4828954843b119447a8bb50bd607d45d486e90eca158c3ec87cf0f0615fa0feca2909aa0c220d2c4f50b7504ee18387e512c21f643e7413996a618e45aa4027927224d409d8939126a266c2328d4901c20cd427f808907ae04a426f80e500d20274254896102721a5c0a285c116ae176c013875d15561cdc39c8bac82770adc044852281c3038418440e3926a02a449940e1945225446578c99092632ec6518d75199e32dc5398ccb071615d423989731a620ffc6a0884d12f1037e02080df091e11f41d983b5076e119449b80e301c2010406f83dd076e24dc52b813b1269038612485ed147a221c5d5873b042d037e6258bbb165e0e4c1c8800b0082118c5a08b4915820ddc238880f17121ef42a5867f126e0f7449a813b076635d406f83b515ce2e3c5ce8925177e232c3f680b319ae0e6c68b83d51a720edc02f8d290cf211946a486f3111e112c499803d16f2158c630837d18da3264641857710c21ffc5278831092a35046988a1314e6333c6578cba81bf01041d983b507b60f741db845108c2119449b84e901c6037c49a8261016a092c43685ed01121664384821101ca086405c82130272205a06fc9370082069407083b50766038c23b83b708ca037c5c789370082069466b839b1a2e0f5469c83b700be34a4597839308c62d045a486791a9219fc6258bbb072217942f58935158202d41bb886d08e20cd44078a7b03ea2ea45968c61126600f42b18caf06fa07f206fc5990e121cec06f886d042f24cc24586e516ca19220fecc990ff9069602083dd126e24d409dc93904c202d427f886c81c7171449940e187660ed41db84650b92038407183b507660e6c2e480e111ea0edc23285ed0bd624d405a886d066a29ec0fa8ba911221d943748933007a27f426a8563107a1f6441487830f9d038e2cc870914f6037c19a886c81c31714499405f861e24dc020813b07c60f94228846108ca24cc60186eb007a158c1bc80e103ae085c49b804107be0f6409d80e103ae24cc01e830f18060f8c1f284511336118449a80a904c226fc125815700be300c2328bb5121e098401e80a90dd604ec39d81a505ea0cd42b48a5306020c1451e87c301c625bc144879311aa07f423c405f89fe) (ReplayFast.packedGroup 6 0x9e232802700be2f343938bb50bda2aec49a405f80be24dc49984650082026c55685810621026e49d86eb08c2266c228809b11c620042f48a0d0e122ed449c873b0e721cdc49a864906de0c8c0b280a90601026e04d846500be01042f48bb50e761144230893712661bac01380f5126a02a410e40f581ea02a449a40f5926e17a449a84610dd6114449c81bb038a134405a8ac90daa098431f80f509520c3c32488d5042e285a0b2c93909a223542718409025208841b3849912d9038625c807f03dd026e49a893700be010423185e9038211945da873b1266072c04d8d1717ba318433f8c4b165e0e4c1c8800b155e2a743138b4108e2203c5c487bd16f62e0c5cf86690fd21fc422884610dd6335c33c8d49004e255c05480b512fe2b0464c842f0aee08ac3ba88cb18da320c43087ff149e03d418780e111aa285c5c7830104b6084c36a82170c9103860e58c6118962cbc49b830f142e05940a180e10c1e0aa459e876918aa18bc5fd8330842f05dc13d40f588a2118437583b710da1c2403982170c66037e25688d480bf009c232893301be24d407a8abb127217b402f8bb481bf072c4998465004e088c49b8027039624cc23280410dd6118422880df061e093449a422392761cc459d822317690cc66ba857a862306345ef424d904e02a42f6824d176a095c39d8a16861f13245a1430784aa17c2182c8050cc616442d389dc86030c0458e40278842009a017c02f06110bf6063870b08d6020435042d38fca0cc215dc93f121e1c14456424581161a2a120c98b03d50186022806084572dec5c18673179d08a665e8cce836f23f4391414396a606dc5aa40278286009c23287270bd22ed2113cb7b0abe2ba458d858e831307740c441fb8faa2b6c0a3c9b90e2d050e01385e908ca089c49a8027048a24dc49986eb008211440fd8143004e11940a3821c844f2f7449d421d976a1ce439b8add0e7624e42688933007a071456481bb0c7e12a44b6896105ea04cc3ec8aab15462ee45078555072a1f2c3c3813683f7050c01381c188ca2ed439c87370b9229ac5078a528287009c2f48143048a009a0ddc1bb130e02e20a1c937165e0e4c1c8800b16f62e1c3de81431272086c5c88b9d176607142328041176a1cec54e862717ba24ec231809b1682345c238880f17062e6449a893308ca2f7449d86eb0cfe11442318c61176a335c4bf8c9912720714268873b007a312c33c8d49028e255c31f8ac90952258417a837918062eac05c8d291aea25b41eb8ac11a7210bc65784328287009c1228027126a090449b8933004e01042328bdd12761bac2288bb50e76051c56481fb09a2050c25481bb022a07c42568a1711aa07020fdc937008211945da873b1266009c5ee893b0dd611440a381fb09060f8424284c90ca623543198073048602d43b841fb96f62cbc5578a9d0c4e0104013893708ca2f7449d8463168211c44078b83171e2e644998ac912ae2ed439d809b1a2e25fc64c8c610cfe312c1c9839100162e1c3de8b9f0cd21fa43f885770dd6114402f8d7519ae19e46a4814702860c9419180e1139a18342c387750ebe232c3b18c6d18a625f4634886117161ffc6518a4f197a2a3c59e8ac10c1d070612d81af835e09ea0a1c46517ba24ec23186cb12661bac228899b176a1ce439b89a70e7600f40a3896105ea1f645558709175a0edc2b485810aae12ac063852911aa0144256861d03de050c4a241bb81720cf419c419f8452089c4c8418d8bde14bc1c24189927209ac27f40e1974a2e9c2ff822a8137111c01d80e0804f009c49d8aad01561cc42328935176a067c013893b0fca1cc43e787d518962eec597839307222abc54e86271266119455680ab126e0104570880f171224d42c98ac112ae10bc5c28b9f0cd22efc465800b0f7a152c62f8c6d0fd6051c274837f007a1c2c07780f10a8e026c3868cd70cf235245da85a103ca06ec2f681fb1932062468b8b750aee2aac0c68b8f0bba35d45cc87f7057634a443087ff149e20c44278453082a1eac3148d411a62284c5398ccf195e32ea0cfc5ed021b2e5c49c409b804e24ec398893308ca2ed42f681c10cf2009c49d87e50e621f3c1bf8937155a02ac49987d5007a168464c8c4b17762cbc1c9839116f62e1c5578a9d0c4e11940208bb50bda092c2ea8471101e2e0c5cf8669177e232c00587bd0a96317c63687eb0aee051c4c784e9139e1c2c04d810d18ea31dc19f833b095a2c62086cc8310c21ffc0fd8cd71a92067c49a8ac112ae2dd42178b8f162a1d7c5ac810d18a618bc3b48b8b0ee6328c3be8cbd19963344246838b03762a3c0c68d74838324d45ba893883770e6c1fe8b8c831b1cc4471880104762cb42a0410d965e24dc574858f1236018e5c98b52804f009c49a8465179602ac0868027126e010423284511336051c0c68727126a02d45e08bcb015613a44c787b3176a172440185eb0bda0c4c49988a1007a018c08581fc831b1f5439387cf018224d45e580ab09d2263c49b8bc50f6617ac2f688030bae092c5cd82850ad2091c1348257126625fc564889f0eaa16fc25d87a30f0a1e0c58c827f00060cb45ab83f9080e289c1bc8352821b24e41308bc50bda145a013c93515820434013414b82ae070209dca3d049504462d78a9081c734e424d8d3a81c3046c25b806507a5))) (q (q (ReplayFast.packedGroup 6 0x2b9237cc7e5180d15f628186f90af90ac621d895c840324e42a28567121e16d41588201065e223437d885e92bb0b144ae471f91861c7a469c07f11a5260647285048e3f175c38f497d86d225024bcc43b007a19d24b9c71501021c324b8c93f09a20e6c521496b931a0cb2103c2070c11259e48080e713a21b6a07ac0f51999254e05586b104a11cbe341898116e9128e482891a843b1cbc10e424d92820934251491b90022d6a488c5e90791236e135804f03411b4649984e30da20cb240ec15512a51a060df898289af207449b428189ae244449f4279850209e434047138e260a6c17848c5926e00d44e548bf927a06140d585030e2922b64ab89348ee7086c48d89388eb312dc0e587588b630e441c98b2e85430a8449d459782f216c20a3c147127902ce0a880b2809b270c2cb40118022013204cc93f127204a44b6809912591ae64e188ac8d3f05743b9430f861e2502127c8c5049d178e21d8baa8247048c49e4571876a076c4db449d928215c424e44fb91b625020eec34903b910ce2f184fa857f24e415f8686859f1a7c21941c383861ae20efc2cf117d003e00781de86e70dcc66140e781ce25024b2c01b002e1a82311c021003a1a820cdc1330336188a4a8c03d10b107ee0fd893c929f200447d486b90d624da4a2c70905e50d961b2893c8b531fe407344d389a613442d488dc8d3b1a744a0492991d623bc4a6492588ca223a490cb29126d169e2d389408f4f24ec18e8965063d16462d285910601068e49f83f312f60fba0a6c215034605321b9ccc506ea0dca1b2c28f06c90a8e07587a6851b0a3415142599272071412c491f86460bdc177873b058e2aac3bc89028443138c11088d4902322e4408858c8ef31de4445490d839a199c32e85cf1271242e01e89368f0302ac4bf45519276118c02787810aa10ff649b843b07f9061e0c3893a841f083c49c43af92820ebc4f589aa83bb01d40ee4903927e21b4152851e8ba706fc2e948fb913a1772046c08d07d11156226845511a9235e25c81cb150d234e0e584b901211dc649f84d114210f263fb877087870f0c1e485ba91930dfc23348b5927611dc19186488c6f24fc31b832c80e324e42d6832d03e201c44b644fb8cda13ea457c28b0545119e499803901da1c2a115c467045522b62cb8b588afb1f942be45338fca14ca454cccd0ae921e614a82fa85430c5418c804500960cb41508308909b18fc2ed4817927618fc3fec32d09520a9418a47fb8876005c00c8aee8f6701fc4f8822c8f4704740f546d180f6030a116c6d104591b3647289e48d8f1b1c366863a8f27000c28345b18b620c02250c4a112811e2e55089368f03267418b477993da22223b9c5ed0ee322ec44747518fb21d42026c16300991d565c189b3173e24923a8cb1712650aee49f88c705751cae49d87e50e621c1427c4597953a18b45a48bb7170a117c23382a88203165c08047178eea1b5458a46eb80e617fa36fc9351582255c0af46cf80da24ca350c9cd126d1a7633386da8d2b250448086da8d1f21e449b4683837e268a33dc93300fe2a82334caaf126624d45608957044d157e3eb86de85532a743168b49176e11c42c3822b16f6157c1548b1b0ec518e621d89668943134425046378b8e0a941f945f19282238c2f8463580e6031a306c46f00cd17fe08d81ea8be3214c28245d582322dfa2e0c9330af625ba2d4c7f9127d169e2a485048b3315dc3fa45938cce225a2c7c3270c9110de27384368af703043e2419f86460ca40cf456d89c20cba2b1c1550aaf21740d0422d917e0c220cfc22d033d133e267838908010cee3fd833a8a970a9419640678b5a019c19643af9282199c1d74537823e14da27ec26b09f9011e02383188a6f040c1f5452f9446250224fca65128112662c08a5284631cb41d341478af2140c0a3422d846208b4196430f87560c3a242c93904d6121224ac1cf11511236340868313a624e21a6c1d100d9041e08181070635019e03c8066853f0a7c1a64485927213440988608890724e426889b488ff2e0c51a8b58886f10dc5a3416989e202a40b4447981120392149c93501d60a4a237c21508dd11de0818107062911be08c81f082d305a413289d488a72ebc3ba44338d3a19ec11741bb919606ea216c933155e2b82213cc830fe51056555883e880f089c3b084068823193c62544078cfa2ba21fecb81126d0ad649c893f0b6a0804326868704ee0ad21f1c7b917690f8648d877900c50f7e0c2859c87bb00f40ab885887b724ec630867f17a90f663f3890d0d9e1b7215ac719129e0ad419743d588a610520f0c1e1042d0ece4f185810f950b6649c86cb0ca20b621cbc77508d9085e05482168623245463641dd83ba1d4a16cc9390b521a3c18842d585b20b54325438f8f421e02180c5e711f5037e25980de857f26ec2b6413d8b6a08043128301065d00ae0ae802b12e204f20b6c2bf065d009e0b68026871b078412943538bce0c4c29b86cb08210cfe4e5832c867b160c2c08a0f11320cee37489f6867302ac5648934866310b423742bb927e16d415d40b3839602cc5f443118ada26ec45743018c6a18dc4a6427b93162caa126c9a9093d088e05a8a2903c108764018b2c842f05445f441c186ee11c20ddcc6d02cb320c43040f5995e1dea04dcbf11945017e259838314d9) (ReplayFast.packedGroup 6 0x218e49c8b91043621865cc845286ef0ddc5db880f130a070240ac5151692203c59781c08fe7165c59745738f7615ca356c5ef0bee1ef421986ac8fd717bc2fb87bd13661ab23f4cc8510c11ede64288628eeb32143f9475f922a1faa38bc91518dd19ce46587ea8cc7232c637464797621dd2316cbb116b116c62d88b868c4f16c45c4400b8b62002a1c8c391170d17de1c88b888bdf0e4400544d789ae19ca2d4c4d70ebd165e26b8b848b272a743134591953a18b21bbc3770c4d013602685ee8b0f25ac49d457d94662502286c50d1281042651e810886a7199433183528a231edc49e41838306165a258c5a912810a8e151893288bf23c4453442f83ce15f21cbc1cd12a50046163801086f72b3c4a0422d86f612c2115c80b0b2107b632a8646828f145c4a083c318962a743168391028e24dc0a881a9165e2ff41168935085a02a42c985870a2211b41cb87170bee13c45c88727142e07b445085e907c624fc0a88b15159213440988a10828f24dc4db8aaf153a18b41c88bfd045a0f0c6258935158210bc2888b85072e08ac4bf893d0faa255c5a0845f127a249c48c86f1028d117e22f8b2e8f872dd455f45178a2e24d22b9c7bd0ae51b4e51a8bbb045a2e241c08bbf0d0610ca356cbbf070115ce43883808a2f145c54e8bfc8a2f15cc5dd8b2f07260e441e18c4b045a2e241c08bbf08661cbc05482610a2e17b44a845738ae624e4472865d1002282a2b9c65d126e00f405483c3189615cc49d8a63016a1f0c356815d08761e5c16288570da6272c49e81c909520df450f47c38cba0f0c62588e50d5a200440a46ad8bd225422c9c67b126d15ce1e18573189515be2f489e28a5724e45c8821b0f9914561bb862c8a232e245c28afc896b24e45c8821b13a50f0e1e18934886724e45c7867d13a50f0e4ab8b2f07260e44560837717fa08b45c487e915fa2e1455784d6869b0a5c324422d80162e243de41ff89c60322006c933001a225c49e89350cf624da006c66d069a24ec0ff800d126e283c0008161126a08b421d86868767071423742dd84060b720e7c07f0972073a1a6c7f911721cc449b83c3076624f42b7817906990f0e44986ad112e1e0449e43b38f0224da1a6c1ff11020cf20e7c1cf13e10ae627180bb012107fe4068981117617a40ff888f0b0229ec3e187c10cda10cc41983b2801b003449e858305720cec1b742b9801a240419a8583069a1f0c3e0893d0a222804471836f0572299c1e18514869b00342c9893c801b003400984b5015614ac1a64a87802a00345bb86ea806f2a1c08a832d09c600da53ec5090a161f3a538c77d151929b6463835294cf24f447186e903a9299600f80170b5a01e40df869a94c724d405482610525220e441851a938b24d4054871a919b24dc14a843b067d03d664d877d01e91dfe32886b7138913e610e876c8407080c27c464196a62d544b2864111990f6e1ed877f17152896512893e949301fc5244a61928212dc1cd81c509411da65c58bfb16021da252fc07f0121294e27989f4946f0e24200c4610801147e49f82a70a3d28d61c88a9d0c5904260e48109061128ce48285410db519de1408901093914ae04586770a55289e630893b0cfe1fc22e5c93909a2172a511c1750dd907c608a81f0806f00dc0644a1d81d608da438c755177d1436438850c84af095c129495d8cc62772490c9210ebd0d764ae85e9141a26e4578435b86ba0d6c0f544198e762aac20c85dc942f17a455247ed8e0229c2217cac1126a24cc4ab842e8edf24ec38288c70edd1e3e382878e87f724fc15283fb034512c62748449096112561da84948fd71fac3f68b0118d911c654e84709423119445d88c3020a24ec42e88da941b22ec2f48b4e844b08945ac4a0996922eda2c8c17902fa060c336859093eb29ec2c4898092e701fc0f780e115991b06263846e84c724f42bf87d912e5082638586750d8101ae035820884ab0954131894a837b06f449b49ed88ca068a3a0ca0f074d1cd649f873513da1d024f9c8c30e62222a4e6c2a51399278e4618bdc93a72e745d948fb8e4e23ea48fc89d123d274649980a9126926ae4a081d71355074e47181d2939b24ec18e831708ca26e24e3cb5316aa18f4321894c8e3324fc3fb88bb0e31271636286b493870dfc3e549bb8e4e2cfa4dcc73b058a2ed24dbc933015224d248fc90b1556247a4b3c967128126d6555843b111d1c461458026818b031449c420384061c42348c32f0d22159c345491f961a247a4d5c94109a21272023c93b0952118c023896a934312a4152831a931b008400e8937022a21745b448c58646231248fcaab12160bc21b2c93d00fe12e41b248959166225444740d79276318406b87f0914b1cc44524695928219b434a45d9928219bc2ec4763852a247a2f7c76104361d8a209c5ef08252236446894093130c8c1948a4c930f24dc08d8b06930317a43a3c8bb110d10261be803d0e8d0ac61d582b08807289c201840911a91a965aa8b53174a2e9c57d86a50a99257621d82c515e125463938b04918b0a5417b4035926e00d446280530ded1ede0ea857f0f6e0cba343c951126d00ae278802a84ef1a1c13b864c815f24fc48787050e8100460578033002107c60e281f08a371cdc39c851a8d83273c36088a28a6714cc49d488d9002260242fc93301d6)) (q (ReplayFast.packedGroup 6 0x34ca1d8ca1310850ebe5098d32872b32f466843859976201a1aaccbb19a10cf63dd87cc861b17bc3de400b80161ef2181c7bb0f790b9e6b9884e85c335cc1aa42cd9ae61eaa159cd75109d0a8e6ba8354852735d43d5428d8f8a0b843e34245810210a211dc3bd126d053e186814e84631fb4189421f8b121b7210bc6570475081e51a893883cb081c49c41e18b9624e20efc1a709ad064e0c9842e83b727c436241a78b26165a0d0c8bb0bd2223a0c0c28f123d053e2f9830315562274179412d8aee1ffa093c72714cd016e395893a8093012422f893700b623ec39386bd142e17a41db8803100a24fc5da8a0f0c36186445988c10f8e05443ea87d306fe26dc49e81270262134449a82a31421049e49c865110b5016e0248a17126e049c0c08127126a09ac02d804f009224dc49f813108b2250432e88e50a0a0ec43a5880b0ac6283c0438a2112dd049e2f481270b02160c49c86cb0ca2012422f889d0e4e175c535821f0dce224c30c88c1057e0acc09688f2824f016c49a804f126e077c49f8939075e0eac02489b704ca1c9c0f0814f0f8e0b341a38a3906fe0a3415181270da1016e024893b0e3a06842c1858100b61c7a0d0c04912761f943614189864621e20c0c4f10e7905560558292829f1c9c44e89390ca2117c49e88a111ea1bc4603889f15b62f2c3f087e70f061e143c385830eca12342eb8385020223cc44982e7109104b63e987ce80f723f445e404980921af403d856f127624dc0a785830b0224d40a98a530259053e024807b029e24f449b803d0ade24ec49c893504d6013c0aa87f709e6283454089f50cb60e54045886b12de12ac1bf81e50c9505562b7893b127224dc35e893f09a2279a096c04f127209ac49f812d127204c40c4412d920604b20a7c37d126e00f42b7893b0bd224e435e893504d6013c0a981dd0ec604b43fb83c90cc6283448f828f0b56204c4db8292825b24e449f812d02621344231814f03b6155a096c93f10da147c184407b8ca224dc01e85c9136e01ec3dc8bf3093213dc515407b926a01242f48bb5118222cc45d86110c3201ec2b7893b08c6194436589b70b9224dc35e812d127a23d42af8155141e1d94155855101821d743e78bf90fa203cc4798007057e29f431d813111fa1c8c43a83ea82ab19442f486cb136e1dfc2bd8a7d156223f43498244825b17a45da88bb0ade24ec4db86bd06fa2fe407780f11452054c0278463007a0544132822d071a13540fe84ed10da04b4201892d0342069c37f407b927e104c49b803d0ca201ec53d8bf3093228ac49e89b7098101ee49f804911762ed2024c0490d79016e2f386130c2a14ca024c4f1126e016c49f893500920eac21d881d0592078202dc181058a117449b8155007a10ec49a804f042e24e420986f700f624f424c823114f622d419e885d0f8e0dfc325805b04ca170203dc37d0f1601ec40941e189e2078210bc937126a2a343cb8940830313cc547893d06fa24dc21d803d1276085c0c087311275060644b818112761f943b74181862610ac0c04a8f92761b84279876c84631cb419e823093cf24e40eb893f0262097c2318151009e02d427f89030aad03de2a380f701c514ae005852a933b26740b246c598be24ec18886c48e7f15c418440bf8e7e02fa4d4c7310fc5132e2f484ca933b114c39243db98aa31a41ed41e78042007c2fc4191830a06444f341b18362079c4f347db802e00642fc43b1927e250435383b105020412362c165082225d210bc2170d7b250432e888c88bf1f6c22f4127824e158a10bc1cb042d054e0a9802c8abf1af444d855e842f24dc49982171269102601e837d053210244ce8b028d1b243c2b4878e800f1adc362868d000d225e2c0889691e3200452b4557855e155a45cc76919451de65a488f08d5f1abc3bc485b91e60afa39ec1d7136e216a1d4cb91135224e2156c93f0e0a22e439e82ad0751094e4db8252951b1974366486396e6218a544cc9b02c929c65c587b694cf22742eb88888477239411d49f1862227c24bacc5312e926a65b989a8826b2dcc09a4861970621824bac71712e906ee33f81ba946b075c0424a3390b221bc1844a0b86fe1f3a0dcc4ad0371242623284571211280649c8b9104362f624fbc4b70c1927c633f816488ff086c23f49a9973215d610d8ad481eb03d42ba46ff899a13244a5418182f60604178829b113227da101c93b0dfe080a27ec4fd1271082e13486cb04151cae45c872a921317a444348b78e760dfc3e34663917626e230ecc530cc5060e028861c82f305f40bc889903051b761898385158518be45b89090db90fbe62a862e81eb29c407a43eb927e0fac4d483ee841f24e4598820e93cf279c33f893a9357164c5974815968220524bac1650fd22c0463440e9926a022402784e3014a03a2008c01106110d36191834c8d0b0574129463586460a5c17a46178c6a24ca246c6850c2e12324b5c27504fa12322c9c593176e203c4c2847092a704d456a862d122b086c44048f1976e25d41bb43fd87fa023c50243bd941e0ef41bf8b7d126610ec502803d0dee0454325807900a51876027861c8b97076c2e548cb8536194a453c9b704a51e4628187908f5b250427889aa8f531c8c3d687a9065d225e3f287c491032e3c5b7464d92721b2c326456388b2158a438c2970581) (ReplayFast.packedGroup 6 0x335c3f881db0aee23b43f645798af224f2356cb6d07bf335c09682290fd90b961a18bbb00922d04560881d08662efc40a85150d5a24f447a86790152326422f894119ae1d7c2cc81db11da0f7c4e08cb716da24c46258937113e00f422380810106156c4de82e501d60f4a030c0ed00c10cc664c893d07de0cc43ab83748fdb293c3f6406180720ca4030445f928224dc22f8934914f13c449c81d713451d8649a8ac112ae1d82403c50100a51d5e0d5859c88bf02a427881cb0ead0d5620388ed07de201a0c8cc9912ea06442bb845e832332644ba8931193224f4476835503221672449ca430c6d01ee49c806300f6271a1a4c8bb13750d1e3f2871d0faa1f3a126c941039609341a383488f5b25041d587ac86d3160c1b4488195821a263448b2e8bef22b4490424d928212e40e5824c866323b45398733108a0acc19882930f9a135c320892b13822dbc2fb45798faa15e21c7c8f50faa1bc41c748798a160372176c5ed05d90b2e16582c910ea07244ca4875815224d2431c67904512176054893490b7057445345f795d217da429c15d104d183e5b1860e909f196c4954849934e153c189400b8b62002a421c627001520763bc86269027054449b462d84ce13b44db89d48aeb04d42ba88810c591ff60f387db1535187e0e5806487bf29cc5ed861e872b32641ed8cb7072a0f7c3f3ca730ff90f7e64c83de849f1f9c127480b91da1e623fec5fb0fc11dbe49d87e50edd104662f893b0eea1ef42088930875f0ec41d787fc88b329cc65b85fb138220c45ed84588fdb20c4539880a8f33293c53985c08c9f24ec62f87990c9e1fb2407cd170b3e0ec4405c7330ffb0acc3e6829307a90b761de8d170b3e0ffc3fe42ad855a0b72403ca73196e17ec40344af9a2e167c1d883af095d201e4e087e08ffb1f3438b87fc87df0fbc45c47ff8cf21eda101c203065d170639983b1095d0f7e1ef81ab0b810f6e62f83da895f0b9c3e684ae87bf326449e89c107be170662f85c112751a963bd829309120ef43e645f787de22e465b436b8b2226ac2fb89b317220dac34488630d4a114a351c79f0f3628bc35147f5908a135c3fa461f8bf6187a3fec4271a7a15ac1ea47f58ad6109c1ea47f39a7a18c23f6c59906e1187e422845886e3187c0b288ed14e617ec5888b6d196e27045ed884505660dc419843e188a60f842f7445f949e29cc22f47e197b6211415983d506e30a4c3e6837109ad172e5bd85cb126d117e39983b10fa61f3422f4375996e0e54539873307fe0acc19882930f9a135c071837512551de640a85150ef10b866a182e08547350c15144d79a86135a318cd430c611f4e6a082a28f9b350426b47a59a3a34b238bcd1b0f49187e62a87168ad735242b542b39a920aca173cd4905cd109e6a4861e870b109c1c245778aee0e123dec4270fe91dd63ba87f48f77109c3ff47b78eea1ffa0d3c1a715f91eae5b98afc8ed31da43db45cb8f56172a331c6510cc515f62be89408dcf26c437346298c5224da10fc9a7043d0be617c8a1a8c7313c431c45d98bb225023d5c9ab0fe51e66236842e8f172efc2b9842e87b323041ec476395560bd21a4c4b917c20d241264117822e0cb20b1c4630262058c46d474b900a16bc4ae473d927a23d457f472b9a76038c41081d48e3f15042514639875618e2389c8c303ea0f8a1a2cb5316aa050c1a246579282237c47c86d684170a9c184406b841601aa00ec01700390b0614a82c08b2f250447486570b2d1b9e389871486db1e14657836c8dbb031440b46db9282241432b86908d872d8c2034639858a18e21bac37513811a5646583088d27200447d42b592721b2c49f87f70bd20ad21b8c34306e11a464a086910db505364a088010db50496092814c89f7250448087f911c613ea348c9eb0d4d180e2c885930bee069c57e8bbf12ea059430186b88d13069c5cc412b8bca04aa15ac93f11760ad2331c90f0b6a1b2c348465b8686345a20bc4170729053608a814c8c8f269c3264629965e069c5bd85ca808f005c00c8046857f24e418989a70b5e0afa30dcd290e650c6e49d82a705860c6a017c523005d186649d89a1065918563fe893a8c2724ec49a804f0aa227842a54435932629a217cc435058a0a5c19182f88c2317b42f48bd28a6314c44a0420f916e0bba00ec93904c206fc00e801f018a25ec10745d9901a17644c0869514f516ae5bd89ab17062d0449b8b2f08e216aa100c6cb0fee1b841a982008c07079c0d88b628bdf114c48a864687b70f6c6514307927206fc18345e790a623722bec3690af90ef668e83bc8b97172c59781de87ff0ec4422859f1a510d0e1ff83428b9715d42d545c1938222a41ba86890ef516ae5c78b9912722b541f089528b2f250448286a683b3189c4d940498092250440088e5126e054428281d9015224d22b1c41905dd155e49a8ac112ae077a299c941101a259a257c2cd07a911666a4845886c712bc1b1451f8e1629144f744f78152149226bcd490c511236192837905f50dc668b892a86db331447640ff977a03fc2a34049809224d44ad893685830b041b68371129511ce301836888bf0a4c1ea445d97e628ac53d4191996e06445b6445985663504198862905250ebe68d83ae885f317c49d87f1082219ca215cb49101d10a63cc8d3e882711cc42143bd88e6))))) (q (q (q (ReplayFast.packedGroup 6 0x24d4130893702ee1194461893b016a01341a086590b922a8c09984ff10da0c2415383e8809b01ec4a08007047208140bb84650092230c0d28d1718c2051c49d867f0fe224dc49a80b514c600f45978207158202a44ab8d29009a015443681b7127a23d450786e90eca098c3c187cf06fe21ba0dbc7c706fe21ba02ac93d00f6012400382051a522b0449a8957040e24dc5978941047205dc23288c3034a345c6308147127619fc3f88a63009a157c47a88c1116600f405484d10bd2075c09e8bcb051a1f1c2bd837f138a1c2c3868055025202641f8877f11e6103c51781b71299015607780f1127602d401e894109a212a42718615054a041416181a3025e047c18482ef00aa112428684ed07f104f649e88f50b0616045078a510dd21d9409e826305561c0c48e8783011a0cb43e7811f06fe247a0d2c937126a24ec05a8a6304c202a4268839b161e0fec449897109c60ca402280e506361bf20bbc937007a2cbc49e8207000e24d413080a912ae2b041028d29128208e4268804900f617a40eb814702ee24dc01e8207000e24d413080a9040a01ec4a08b0f088e069403d82070bd2278a0d2c93b14c625c405a84a9034a1cec39386490c6a0a442718479061106962f48bb482ef345c47a856f176a24ec630873b0e4e1ce439b867f14c602d456e87f1009a0d042e48805154626d409984ff10da0c2404c84a90c920bcc14d828b06fe0692026c7370e722b743938c4b0ade318449e867919322d045f98a7b155e12642b28b9106d6018c071804d12ea05da103c935000e25043cb8936840b01ec2798007126a098403d893d0bd20bf4176893b14c626dc45d8941047213440eb8bb5137229ec3a4849901160394103820501da185217ec941000e24d43cb8936849f0bf43e34239866224f403d893f066624ec49b803d117617a412788f50abe1fdc27989b9176a225436389b514f61b9c11c8748849f01ec49e893f066624ec1a1824f126e00f445d85e911ea157c3fb84f3137230045da89b515022b7453d86b50e9208e435b86a30dcd0d0e2c1858109e627d2107c03d088e0d3414b820e866717a41764331926e2504003879712690bf61bf89cf0b790bb64088aac800f001c49b40f3870611142748362800f24d403d82ed0bd200f449c893d015223d42af85c90ade24ec16c849907b21ee41f188b3000e283c3bf87c7051a18ec53e837f11e6098c47e829b0e46247c41085dc800f22cc1ec893d0abe23d409e86e901e6098c5178595000d0bb649c85c900f624f44a082ed0c7213e449d42ed809201ec49c8651127e243c15a407b926e01ec4e8897e85cb1fdc1be8a3d03021a7a0fdc937147a00f445d87f717c623644dc89b500a221544cb41ed86ea2b520d5c0750666033c064407b80f606ac5c88bbb126a2b044ab8225155e1a220d5c937007a24f433c807b1272326422f8bbb128201245a08935158202a41308c090a2a205440e824b09da13a44d987eb0bda2efc4f1875f1276318433f8a6303b606ac49e867919322eec560851500f6012440a87eb168220744d98bbf0ebe117c49a80a9128224e4130824b0bda278c63081db025a24ec531867f12ae2e4466b81ed088e0d0c49e867919322eec560851500f6012440a87eb168220744d98bbf0ebe117c49a80a9128224e4130824b0bda278c63081db025a24ec531867f12ae2e4466b88bb069226e45978c4b069a24c43508b6d155e08a43158a730bf62cf43be89c108260acc1ea8caf0d4907b66948caf11da1f9c4e08aaf196e2cbc5b689311622312c315838f00c506ae68b81ab025a335c52789e3127619fc630859f0692312c4988b6d045229cc1d789c1195e32da0d5c93f1a5232bc3ab8d3901c6100c2ac87a1026e1c2a0d3c73b069905de49886ac827b24f42ad870b06fe1cf203dc93d0092117c47a8937007a2cbc33e8bbb168224d4560895701522abc03d8ad50d7222045a98919124e2e3c28185790c222b245ba826313c6018c3508177053624ec2ac8323026e0bba03dc94108be01240f684e909da04f449a80a9126e00f45978bbb035632bc4a081ed131e04f469489350152255c560804916822cbc1c9845f127a11c421586270cf20f6449b803d19322eec66b87310fca0874389834713c61f8c3e78aaf0caa312c2f6837f0fae069c1e18251139e2efc13482610ebe25d45c7807b0b320d520d5ccaf127619fc6308d29127e24d44ab8ac116820e4c49e84710856210c313867911ea19f464c894119ae2abc0d38bbf07021d7c0ed859911da1f9c4e08cb716da24c45888c4b15d21c9c1c786f1114206ac0fd889f05fa17ac3ce808101e203ac07683e302720b5407b84650ec218543ab8b8f12e2345a0f6c93512ae19f45dd8941137e2e3c3278bbb00922d04597839308be24f4238842b0c4e250449a89bf08662efc5c786d3027a34a449f8957158219e464c8cd70ebe32bc2cc8aaf03da24ec630867f06e20b942038d170c821d5a0f6c45f1282072c198413d926a02a449e845f00920f6447a8937007a250445d85b5121e1fdc60082ed079226d444a889b07c62ed42aa81ed0e761f0437382d70f4204f2327cad5155e220209ec79b0f3e18ec364813c86eb22b40ef433193c621d437941ab913a2284528418599322efc362893d07b60dd40d581850b3a0cc43278c4a8eaf) (q (ReplayFast.packedGroup 6 0x297407283d7044223540a288708107001c03781710092034c4db8937007a01bc041893f000e2fdc49a88e90cba275c5218a63025505c64788938825712a449f84670e1a18dc2e3832d13360a5c4388b0306be3012086c37f169a12a428e8a7710322f44507820f095622dc2ed410b94ae12641b484ca81ab24fc32e863910ad01be49b80d3126a02d40038049127e19744728801157224f44db803d0d7a085c1118a29045a07f449c84d508d62fd451e857100de0ed427684031259034e024800712761cc4086800701a6012449d810b01a90436452881910361d02085ca57093211ca06ac00701a6012432e8937127623a449a89390f2e141428e88190ed9034e49e893b0e6224dc3c083a680eb273c0294049926e035400380d30256239440680490d9a2954330893914f6042c54085dd147608c4600829b00e9042e3cb893481ab001c49d893711ca034c40680490d9a295459d8935039a24e457180d481a705c45558007021a0dfc55b8935021624dc05a837d127a257c05480d3127e01244008693042e24e40eb84d104c2302412584ed0926123c2f68157013206dc39d87390e6e07dc48d8181127a0d3427a8b708303072449f893909a224f409984dd055e0c240c0810083931d6c53d8a63066a082c08041b7870602a449f875d176a298c4e28465065a1854152852307e602242018a3e82e3001c0b887390e6e07dc024810b03961cec086837f156e24d449b80b506fa24f447480a901a624fc400821712362ae449c82611812092c249848f0bda055c04c8925036e24fc086800706fe2adc0248217127206920dbc1b70eb62a0c26e8694836f29ec531833509520c2418a8181813e194a0b8c00701a620042ee410d82e21c9c49b803d021a2aac39d80070e721cdc0fb867510fa012408581cb126a02a449f88e5042e2ae449c8c09091e02644894171926e00f449a80a90216034c49f8049000e085c49c81d709a20984604824b09da13a424784670e16273c2f6809908060cb45da82a513d9051e5318261127e0e6c05482b7061602244e281470a4504360c08939000e05c439c873703ee128c0864181926a02a40248261126e092c2f680071812123c01e893f09a2042c0b881cb0e621cec0698801042e249404c817788ce273c30a4171800e034c40085dc821b001c0868217127104360858049126a0984054893f127a28a40ee813b126d04060fb8937007a239449f80930952192414d85bb03aa15540808aa91082126c4284093927e04a40498367012e1bb2085c0d30092001c49d8935015203564f182170bda0432069c0070092085c4538934810b00fc148865280eb2b2c48f4049800e2eec28b80490a6634a403a893d193223a42cb851d12722e4449b803d01a6001c400808481a7345c4468801133e195c0e686610a362abc47f8935158226ac4ab80a904c22b8c0ec868904a2253c2ee8bbf044a1914625875f1276318433f8a6301aa34ec071882b0f42098a042c00700ea24f42cb8939126a098405480d314c60214299893f126e00f4474837b122e06fc28d85dd04a217b44438465127a165c49c85331072098c3c287cf06fe119c48f83c1112503565a08ac1102a07645df867919ae1c940b2812d149e1704539836d04521f3c5b68aaf0fae1f4449886df138e0ea2042c0d3126e001c03a893d0b2e24e44748533127e220c49a8a6301522b8c04281cd125d034e49b803d000e01d449e8597127223a449d8731156e2cec1d3893506fe098404180d506fe24f449d86f916761f943988447007a0b2c15e82090dce1b641754085927e0e6422b8a4311261c6c060875d180e0be203ac00706fa034c446880111ca267c36d81cd0cbe1984140893914f624dc03a8ae3126901d62ee891f052a0a3c49a8a63015202d403d8a3d00ea022404285cc81a7042c0698007126a24ec3f287310f8a098406a410b8db624e206ac88d1002197c3308645072d034e069872f1269034e36d8938817f04a42a540af8152119a03dc1c91745016e324829b03a901565de88c90e55001e003837d00f6250449a80a900aa016c51485e9017e15bc057893903ae09840ee8a63126e00f405a8a3d10da0c2408581e10952119c23586d1019a03444e640af80f6001c49a805500b6012405f856f0bd2250451480a906fa19442e48937007a08b405a8a3917f2217c11184d5098207f443680ef015e28f422e810b176a12a436882a501a61194276840305820fac2218b0a81a703bc07880a912821274264838d0d2e034c06a8316828f171c3b840bf80aa016c4a08639126d016e49d807b0bd2278c49d8731118601ec02a89350152001c1be87ad1272172449b803d087605743c08a3910be0ff446687e50f92225c52080bf09b1015649a800706fa01ec4a0893f00aa17a445d805b03ba298c0a387f7142e26e449b8a0d06ba242c17289c9067d051e49a805b12821e5c49b405b80b601ea057c6cb0bd20df4488818103f5016e02489390d9624fc2f489070b6a0b64487866315da1bec39a4055927e01ec2798049127e24ec4638935000e01ec4a087310ede1f94382805b112e01444fa8589062605c42788055055a14f40ee83bb0ced015649d87e5127e231c49c82d90e4215842da80af0e5a29b42b38aed040501360f08308800f081400389410472134403d85e903ae) (ReplayFast.packedGroup 6 0x12ec4718941039613c442d84a50772277c50b86490226047c08182530012052422d892913520c7a129c38306f20a0456384e50172243c49c422386461f6449b843b058a088c37881d48447192414d81d483132d8c146894103961fdc11184bb00ce243c49c405b927e18e422b89411002238c482823b12720b2c02d8743115625e42de829b16c6019c03c884106c221dc16f8263006202b42e283ad05b1016e13782c5126e05744c388e30876200401e83a3000e188c4b28253059624dc13788e3058a00f421d8b5516a6007c191818900b61532129cb6300ce0ab41b084c5097e123412942d9813e068a165c26f058a24dc0ae898711c610ec400803d0746246449387d906fa0ab41978b630646016a156c6ef0b66210202dc42300b502f649b843b02ba08241628987030e00f41d1826f16aa2d4c05e801f12f21534156893702ba082416280bd087600f419182fb051625e40e584f1142e277a156c9410ff2238c3a18422817b24dc0ae8987007a001c13786a116c601e414689410fee088c0e584bb149602f2146c7f911c6088a0c3c937007a09bc48c892706fa0624350834f030e0df403f800705f6287c1b085c5019201a452c852e84df24cc49e893700fe2a8449a41e19496078212bc8c5052a0c8c2b14253926e2d545a981bd068a0954277825280bb24cc49f80f900ba095426f423b928207340df85df120a24e20d4c1a9126d07b64998179800e072c49a80a9021624dc0bc84b900fe073c0f6893702f21e0449d871d074d07b601e843b06fa140433a8a1d006d05e6085893502d224dc3cb89390056057449d893d140a082408e850102f2042c49a893702ba0824280843b007a10dc49e84f1039602a434282670f2e24e412b83ab086211340f6890512862ad20f6c30f08aa2b1c3854179927e1b84463835302f208ea085c93b0e62042c1bf816b8fca1f3a085c933000e2dec146893b0b220e4437c8c4b0cf208e40f18875177624d4061846713561d543c5810b0c46234c64c8caf0b32263464c8c5f16f62abc2c88391158224cc49a895713561d545df872512761cc466b8b410bba057c49b8b2f0c521fdc40086030cd234a41ca410b98be24ec14686f9189608e45dd8933000e2dec557859107222b0449a895713561d545df87250f162ef433c81e30e6221d42fc810b127608e4499893510ea072c292816b13c5042e5a089f30bba057c2f68937165e18a44c387f710022dd44bf89311a2e34a464c8a7102160f7a0f1c1e306fe24ec39887e50f9d078e499800712761cc443a8937055e092c134890b15561a3c68b89cb13fa062c5bd8b2f07260e4444e8c4b13d22eec62f8cd7052e32641568079155e1c2c2c987550f162efc392802903c617e45de8ba502ca0dcc556821d13c61ca42f58285126a2b0413781ed16ea24c449c854516da1c7c15bcd2901c90abe2f689e2855b24cc48588750e190a5e499887512fd0a3649e893713a225fa128c66712a908e62b7893a8463272c11e85b8830f0e941958186845b0914386422b800e1bac51e41b796f616ac10d81b6844b00f44378a3c84471b8c270843d074508864988b6d01c9085e49c84d10c7d082e4a089050d3907ee49c821b17222dec28a8391096a07ea104c93708761a1a103c007126502560478094830b2aac44e890b03090816625867f07861fc2101c937147a261a0fec0a9143907ee1bb886080df2f6c42282e700de0f520fbc01f0036345c5de85c082731dcc09c41e994161c320f0c5c50191025604a81e881ef0d3c07c80f683bb21bc28041d99556242c43541d7926e10ec01e86ec818701e407580c2839324dc01e843b0d0e272c403818a836f2cbc0f641a5896e2a1a0c2c93705e612a408a89cb144607ca088c737022229ea0c0c6ed03aa15320b8c3151269051e056852281330264072414583b62c040b2413d8cfe1ef2095c4eb08b6133a086c26d146d03563e987f301a9042e5c7893916da22e40f381b10d8504263f287ce8203166440540e5825a08a45278a7310621ccc15987cd01ab0a4c1ea40d3938e2d8c3e885f481332c4433f8b6c810b10fc2c7408399322efc236842f0b321b144768a730bf62dbc574818507b6196c22c406f859a1f3442784d6809320241e740078092001c546893701a624d405a8007009201bc4db893f0cba215c10b893904c2075c0428083092e21b43a9808901760392041c08506fe0df40038083042e24e406980490bd201bc474865d12aa24dc01e80d51002298c42b81d7127e2ae4349856f126a26dc04c81090e761ce439b81010006006c38d84f50956141c1158bf28203200449f832d0c2a0a9438481008213001c024806f0cba215c10b893903ae24fc47488011572034c49a8099010a0df42f48955126e00f406a8a6304c215bc4db890914061d7409e89c50b0e0d043ad84dd0a450216003804900de197442b82171272075c49a88e9100224fc55c8937007a034c06a86930ade02d44db8085092e070c4364085939e119c2f4893f013212a419680850e7625140bb4085927e0a9448485dd07e6047c48f408380de001c0248083010a295c24c810b10361aa453d8a02810b0124037808306fe001c5a68383127e2fdc49b80d3126a02d447489b70cba24e413089d714c6290c08681d7034a1184228899b028e0214084808909fe))) (q (q (ReplayFast.packedGroup 6 0x166c28581370a1219d431786051369032e06587d912c20a6c2818ad8822729ec1378b5516a624dc00f854d0aa6028c49d800703961cec39380991232249c0898937007a09bc3ec864b1269044e28185be81d7001c0e5826f126e1a845b180790dde219405e8a45015224d2065c919124e141a05ec069149607cc25d883c813300f403f837d01c2231451880690d4100c6018830880eb09bc53d89371232249c3e080ab048e25fc28185be8017345c32080a3127619fc49b803d18c2335c02d8985000e2dec2d8800b124e2464137859d165e259404c8937007a028c630893b0396001c4f4889d189602f402d89e9000e2dec2d880cb014624ec49b844b007a27a444e889b01d621642918937007a028c4c2800716f616c41378b2f072601d45df875508e210aa065c93f13022eec5df89ab0ea902f639280bd00fe0df40e784b9123e095c14781e10d4102f664c80a318c224ec02d889d040a226c4f489370896345c320867f007a335c0e58007124e2464137859d16a605943dd8a4f017a17b40ab815b02e628f444385231176230449f8d2910da20c42818caf11da29cc39987cd084e0f5414988e3007e1b9c45780810d422d8c06981f310e623e411987a8817b227462580a318c2326449d867f017a2db449881a904de001c02d80a31276032c49f8937089600f442c85230c46259449a80a9159202d4350861506120a2c01340998bba200c3fb8801100a24fc6948113039e055c08785711932216449c8b8f08922d9c4e980990b62274c1c98453119e11c4215409988da1fc455789ab119e05245078bbb15822b542fb81db15d202620a4cb8f000e2dec4d588cf0146318449d867f12ca249c49c8b670b62274c005846d0fe234a43208cd700b62464137859d029224dc01e826f16aa2d4c31e81bd0c8623043e389350fb21424054862d17ce1c2a0a4cbb50bd22eec56a8bcb03b6312c1104113814624ec2918113014624ec291805b0bba1fdc49f826f126e188c4b287d5029202c449a8ac90d421c4430a4149947a0c2401689348227044c02d85dd0fee24fc4028803126e00f4051800716f616c4137862312ca26ac3aa8bbf177626dc2f48a0f176a1f1c3e284650fb203044e785868227028c49d805b0bba1fdc694893f1002190433f8c6119ae249c48c826f0b3a312c1028725022628a464c81650f76293c41882b307aa0a4c3e6873314e632bc4764113814624ec49b8a3d061200b449a40759276188c4b28b53177626dc48480750fb21d743e383390b0d03ae49b803d014624ec02d8985000e2dec2d8826f165e0e4c0a18b5516a618f40de86430c4617b40ab88870a4622ec460893f08e210ac3aa8bbf177626dc121823d14fa01d41ab837907061d741a286ff0801032e4f4898117762abc2d587c3036d02f666b8d17014624ec33f8c6100b622741028927123209bc2ce8c9902ca1eec527889b13d224dc2258641007a08a453983b101d63264051893b0cfe0594630805b113a08144f48d170c82335c0038927123209bc2ce89370c462d545a980bd0bda055c0b98a3d110e148c23288bb0c0e182c49f8d29054e03940b884a90d02148205ec0a3127619fc630805b113a08141378c9902ca24dc225803d13fa0e8c42c8523017a0a6c377864906462d8a05eccd7124e24642ce8c99113627a468b864116aa2d4c31e86430c4602f469480e511c6032c41e832f10e60b7c414826315ee142454982ff11b903ae0758c990146318449d805b113a081444d89e90c82335c0e58007124e2464137859d126e2d4c2f6815702b605cc51e88870a4622ec460893f1a5221b415380e511c600fc14488af05361a8406980790a221d4403481f281d70e8c42c80eb14761ba405e40eb99ae16741148a731a2e34a439987cd084e0f542b58d3d125627046578cb6817b249c48c8b5516a618f4321862311762ed430280bd11d6142c3e7862f0a1102f6065856c8147016c0038b7b0b6206a4493891904de167449b8b2f0c462d545a9873110ea26ac3aa803d017a312c1e180a3066a2abc4bf89351582155c64c8ac90d4215343b984530ce61904157856f0216261c5ba8bbb016a12a468b8b8f0b5617dc4ba8ae907de03ac2ee844b10b20c242918112814709bc49b805b0e62028c000817b017a00f443a82af0ade29442eb87650896078c1cf874f16c61f3c3ec8675058e28ca089c28b0c9103ae3fb88011a520f7a05ec34704dd028e46181f51769016e02d893b0e6224dc0ae826f00b624ec1a38209007a10ec3118b5310ea14b43ec81dd00e9016e137805b014607340e5894111c61a9a051c05b04de24dc493862316a602f4278885b04d2044c49a8797005624e431c893f0b6a052449b8797127224fc2da802b000e09bc48c892712ca1f5437887af014624e449f85b50d621e042c0858304ee048c44c816c81471f1c2c5860104ee19341678063065e022c07080eb07ee028a0a4c43b007a0b143fb88bb144a0d3c13c896b026e014a089c0bd09e2016c49b815d04de2d545a9863d0c86246449382b1127e24d447588ef0f2e21e449c40bd84de127c02dc93702ba001c13789270c46259421d803d04120b144c383a300b624dc0ae8987007a001c137862312ca062405e89370876057410482c5030e0a04137814316aa2d4c31e81bd0c86007c191854d0446) (ReplayFast.packedGroup 6 0x182410a821901120dbc2548179054105ee14b893682f31a5c49f41738a4628f44cb4171943207fa032c0f91266019449e81cb129224da0b6c93308ca242438486bb034d035e30a80d3802e006c2ed4065807e044c400817112662c3c01f880101f224d40e58113126603cc25b816d01a62aac4cc843f0e120f2c2f9888912ee1b9403280d712720ecc109821909520a841c48387158e29e2069c03f01f224d40e5811302da254440088e3126602a425b80d30fb2257c0a5834d0c920ae4194860d1272035c444883915a5034e01f80f90396044c4a88933096e05cc39d80d7069a24e430680d3065226ba0b9c80112662224383805b123d05c649d823903c617ca0b6c0f91266148c0d2893682970a6c1e88240829310a43fa4123901a1d1a090c937130e2c3c0d2844702b6148c0694113926617b44c3403f926624dc49a81cb09e202a4429803f0d0904360e283290646019a07cc007126503ae39d82ab0e9a0c5206bc9930945034e25b800700b629941d98bea8147028c49a40bd8d6216042c180bc807f072c11f80d3127a24d401f893306fa24dc0bc803d035500fe49a80d3127a12e411f81cb1266001c1be803f126e0df401e81ab0f65034e49a826100c624e201fc03f06c9033637481210f121d12065c0ed13f102f647185e6814703b44fd4099822a24344428aa680cf16b40f8806680fb20ec4118b1e80f710e4468407592822004105406391c62414128405b879a0f4414881c70d7e0c22018c06f095e34a2005c52302f1002649980091282016c4c2800716f616c4493891904de167449b8b2f07262d545a9863d0c86188c4b288e3100208ec005873b19ae1a4c47387310e721cdc24f8c4b12722e4425a893b18c2169c01e821b0cfe08145dd8bbf0e4a140c29784710cae23fc694842b0a12233c56a893114e21edc018837d04ae293403e836102fe0bc2018c67f1282238c49389190b3a24dc64c857f16da0a6c377822916c629cc19185fb0c92111c0fb400b80b600244a088010bba226c1378b5516a618f4321849f00161f4429d400b84de002402d88e71272086c4a0849f05022e4442b8cd7129e312c1e1893710021774225823b11c619040038b7b124e24642ce8b2f130a188c5aa8b5301621f1c49a8ac10c221ac4062877903f6278c4438bbb16ea17e4350854d01ae233c49d8c6108ca22ec0ab8173116a2b543928d290a4624c40e18a710f6e0d6c64c81d516da20e41148d170f310026051893b0396016c003893712ca2d4c004811b05d212dc0d28203088e2a2c03c829105860f4c3248349127d00265aa8b53126e0024005854d0ee622b40038b7b130a16c4597839304de016c238842b0eaa249c48c850300e602b419a8d170c8200f40518c611276335c0e5863d037a190c55784d510de1f641bc8383026e09f413a80310976238c47788eb0dca07bc2858173180e1f3c62582050e721cdc49a8ac10aae18b42298caf0a2602e469489ff03222eec314403180120cd402d826f126e00f405684d510de1f6449389190a0615fc37481f50536009c0518c611276048c1028c4b16aa2d4c005854d026e09d413e838306f2326430b8aaf0ee6188c25486a1000e2dec4c285b1165e0e4c238842b0eaa01cc68b86410cfe335c0e5859d028606f449a855708a632bc392859902ca293c4768a73076200c439d89b90eba22ec303860b127e34a415286ff0e660c5c3e680cd084e1b3c1ea82930a7e1204249810d017207ba018cb5516a624dc065854c801709bc49389190a0602b449b803d003e2d8c37784d500ea098a004c937014624ec005873b00b61c9c01885e5068209bc004834f0d42032c1458a3d061200b449a400980f6020449b80070396028c49d800b0e761c9c04c826f1232249c031832f00ea1bbc075826f0dde007c0e58007126e1f5c3a88a4b01f202f425984ad10e60d1400480d281d7140c2bf40cb8c4624ec1a784a9126e2594013864908960f2449f8615126901ee49b80070396028c49d800b0e761c9c04c826f1232249c03d8937000e072c051893b00161cec3938099006220142f2803d04de2d545a9863d0c862464493834f0d42032c47585030b7e04dc2848675118226d2065c0a3127624dc00381cb00161cec39380991232249c2838623014624ec1a784a90d4224dc005873b0e4e00c440285e5007a09bc3ec867512c21c2423b893480f7018c19780790dde01d416b87150ea20b7c05e40758396001c25d848b015224d2018c0a31276002c393873b1a2e24dc0e58007124e24641378b5516a618f43218a7b019609bc53d87270e7624dc01e80a31276188c4b2803100ea1f645848079126e00f4325893480eb028c49d8a2904de24dc48c89270a0616fc49a855301522b240314031800e24dc03a807f06fa073c018407580ea1cdc39c80a3127609bc49b8b5516a601ec4db8935016a2b2443683090a9a052c424893880f7326403a8a7b0146318449d8727040a312c39d8641014624ec33f8c61000e2dec4c285b1155e26ac3aa8bbb177e1c940b28937147a2cbc2388cd700b6249c48c826f0b3a188c4b28b5516a624d45608957015202d4564807b0c5221b4184854d0c2a24e449889230a9e2db41f2866b056d032e49f809901d6007c191854d0aa6044c065800511761fdc393873b007a276447788eb0a06)) (q (ReplayFast.packedGroup 6 0x2224091893f13c624ec41b8aab01f2241449c81c5130605ec49e88e300420a940338933007a03e4005811d02f624f447183b508fa07ac372898b0a462852033c1a3023e247c3ec857f0f0a1f3a031cc9918c2312c49c821b16f62cbc1c98391096a2e443508a09119e114c3928165126624ec102893d19ae11c45b7846912621ffc5b68a4f10c620c453987330f9a109c1ea856b1a7a24ac0388bbb136e08c45798ad280bf00fc4998801001604744fe85dc80bb00fc349403581f2002c032817b127a0a0c01a87d503a6170c21183c704ba168c26d83be809313a402f4035807e05ec49e8679021619fc07c8b7b006a2e445978ac106ee233c625803f12660f0c0fd8673126a255c66b80091272086c49b817b193224f40328d17155e10b42d4846912ea04b452780490e621ce439b8c610a9224c45dd895b16da01c45a08863088229cc16e8717077a0172024c939007e24cc005811d00c601245ba89fd0d5d018e01f8933015224e40e68937007a002c08e817b127a238c400893f09a217743088aab13fa20dc5da89e30dda2b4c23280290dba0b0c05e82250d62280a024c5ed024500d601f893318960f0c07c8b7b165e0e4c1c8800b023a01940bd893d11c632644008d1700c6061c5dd800919ae00d45a085dd1412078c4fe882d0eaa19fc2f682af1a762efc0918c610ce634a4392847102ca15d449887ff16da293c431883114e61ccc3e6842707aa15ac69e892b0cd22cf43be8679138100d60bd893d00c607340668934801b01cc056870c801700fc0bd893d0092018c40088e3030e003449985dd1556242c0f1813b006a051c437800a806b00fc0bd893d00ca012440088e3030e1774499890b1556241446e866b001a08d401a806700021ca2033c03f02f624f403280491002238c0c385dd1266242c555890511ba19ac0068235006a000451d893f007e05ec49e80651002238c11a804900c6061c2ee81e315560034499890b05e60ca433a891f0536210449b890511ba19ac0fa8bb508ca24d405481fd15a205dc5038225022a027c376807707d500d6499813b126e171411289cf006a28ca02ecd2902910126006817b127a019440088e3046a24cc49b803d00922aac4db886f03da04ec005867505e60ca4024803f00ba21ec05a880102fe24e407c81c5126e24cc0338475016a0124555803d001a08c40ab89cf065905fe4c0893e82770f7449b405d80ba17a405a405d807e0124555893302f624f4032880111c608d449b803d016a03e449c81c5001a16345da893b0e761ce439b89b70cea0bcc2a48329064a0c9c08684d30b5a12cc25682550b6e0834045813313ba2aa45f9822c809302d401f8801027602d42f4806502f624f4471803f100220fc14d80270bc201244998235126e00f405a80f91272071400685f3148e222449d8549153e1cec4db84d3109625843bb82f113b60c8c08684490b5a11f425680bf00ba08da09dc5e9111d02fe49f8a07125a02fc1f940b5927200fc05a8933015224d205ac937021624cc400803d001a02d420c82c3058e089451940b581f205ec49e80651002238c11a80b5126600f4006817f126600f44b089db05e20c940868449027505fe17981798536105205ac933064a0c9c086847b096602d20abc933015224d2006c00d126904ee23d80b5895a095428c4071927619fc6308c4b1272086c56a893116da2dec5008b3d0cf2063a006c937100205ec49e88e302fe061c49c80f9126600343418493038611ec2768b7504c202a4398893b0e76072c1c183790fb2043409d8189127e1a7c0bf8731127605ec49e80651002238c11a8937016a2aac39d800d01f2072c499895f0fb201c44c9895880e324e43418b7514c611ec243849302ae04340e181790c920c2443388290516140c0018070831324ec32982a705360c544c584511741061e482899311b905fe0bd893d0fb21f1c49a817f007e24cc0bd893d0162238c09186111272256414287010fbd05fe07c8b7b02f624f43ec803f00ca2004471823512662b0428a8391126a1d743e780b10f8e00345dd800919ae312c1e18c991a2e24fc694817f120a23740c381e3126e2cbc4ad837716821d540e08bbf0aea19cc30e8975156e19fc63089310ffe2db4527886314e61ccc33c8ac90cd22cf43be89c112561fd469e8d3b01c61e84414418790020124142888882ff24d40e5803f100224cc49c801d042e09843418b750926070c0f687e50bba17b44e28aab176a0cb449b8465116a0b0c09d40cd9266204c27b40c5995e19e45b040bd926609843418493038604ec49b400d839605ec49e80651002238c499895f0fb2018c49c80bd02f624f403189391266072c471838312be0de43ec873b0e621ce439b893b0a9226dc26980cd0d661604006833917e624d4554893f0682098409985a5042e0c1c062820d0c1208640688697018e18540408792819b05ec49e806500c624e447187390e6e15242698731153e1cec499880112be1f643e5890102fd02f63e387cf126e160400686b10b0602f455b8935127e134c49d826102fe02d406683010586283c26e8a7e82ff030449c893b138a298c49a81cb127a24fc36e82170bd21e1419b84a9105205e611a88410bc20a6c3b140c582f624f4031893911c61ce439b854909a60c1c398893b0e76072c062826112da) (ReplayFast.packedGroup 6 0x11942f48bb4811f023404785e91769023e49d808f054a22ec49f408f811e03043e2408f92760c8c18f408d92761cec162808d08ca17a45da408d801a24ec046873b12760b142f488bb1769023645b808d0026005449a8a19121621ba046c2c7127e21b4291893f09a204bc0824087926a19ec49b405d8e621f943e2400f926e32bc007893f0fee017450b85e911762ab4630820519ae19fc693800d01f207140b389b5016e24f464c8d170cf21664527807514c6054419685d080eb24f433c8c99195e285c62580f916f62b0428a8391126a086c5a088150eaa00243cb813f165e29cc0e088ed026a267202ecaad1275003e2f4800d01f2019c68b80bf127a003407c85ad00ea023404787c7195e01746308cd7126a07142bd86790faa312c1028aaf019a021c350832d01c232642cc8a4f126a022463080930aa20a9c007409381f22dec5608515072226ac3aa867f04362d0436f813508a61c940b288ed14e60ec40498639126d033603a800d09a216b449a81c504c2298c5f6821080cf071425b810b019a11bc03340bf8b5a071425c807f02f1024e5da81491176186c3e6408f94c62ef2046c0750b5a298c196893504c200340e284d102520844044873b011a0a9c49b811512d228f439f408d931a134407c81c502521ec449a82610422022404587370e72085c4d3835101c21cec05f808d038a02042e78936811b117440284d1126e00f44b4886d011a1c24049400f82c60044047800e817f24f42da8907121e1a2c06e85030f221efc1f68a5a816f07144fb405d8e62017203ac93b0e620172033c491065901763f287c4801b003449b4035926a2b044ab82a8801b00344db897e801b019c05f893d00ce01d4499803d03a624ec0a681cd006a01742938a7b140626dc00689cf126600fc24f85dd05022aac118813b016d053642b893c817f176449f407580ce17a405f406780ce01d449981d314c624ea03ac0751271019e0ea893d09f6075449e8933157a074c49d82c5127e053442b81cd006a01740338a7b0182280c49a8979109a0a0424f414d8312149c0a641d58cf624d20acc937021e05620e9c731074d072649d8731074d071e1be807f007a073c08a88c502e106b60d68ac682af1e9406a81570cb610a4318409980fe02644a041918646083a006c00d1265055e0c8815705c105260c8814905cd05ce01e817282db115c0b641c38a3e24ca02dc00700b506f6507884881ff03fc49941b9831217f2069c01901a5032e0658932831f06240c7413d827a10420dbc4d114dd01ee273807a825709b409541ab800e187a005c06f00161f820d4c1c500161ed20bcc00703dd05860038a588283001c4bb40f1800e2992077c0070ba5030e0038758813f001c46b40978a8605e417b4077800e2dec2c8839080cb0eac1bf8937018606a449e82d3086e00f421d80cb0e1621bc07880ef0392058416482f3115625e404f80a1065a04540eb8077012e050437f8065083e0fd20d4c07f1541069e4768931004a05d204dc09b0189068e5a0815f0b95066e41881490f9a06460c883d4800f001c4994191859a002c149418f886a25020c4c9051281039600580e481ab002c06a418780160f7a041c00b010505fe005875682f7002c126417580161f9a0abc00b0545052600582b2828f002c1d7413f8016203a091c6931281042e0058530819b002c53040bf92a2250205ec94f128102d600584a080e32c4c4a040678fde2502032c00b094d018e2a0894080bf002c252405d8cde2502029c7f9128100fe4008940806b19b44a0402596da0312005c03f00160474400802508ca00a439d803f1002002c08e8933004a05ec49e88e3006a23744828939126a017c01f88010016047449b80f91266009423280290e6224d449d817b127a009c14d88e3006a237402e8905127207144c1803d0bda178c376813f00c6118410b80530fb20de41c1827a80c705ec49e88e3006a279449f405f93fa2dd42f48924805324cc44888870bda27f2012c17b127a24cc02f873111c6200401a88dd00ba03e4482800b126e0a0439d8025053600a449f89351276047449c81c51306205c10b80d30eee00ec0308389070e0e0c22181b90e1d00a60bd893d11c600d44f2402582f624f4471803513ca017c398873b02f624f403288e3100200d446e893301f2002c08e8905127207144c18281127e0094458806300be03e4499817b127a01944718801006a2374398893b004a22c4423802906fe002c08e8905127207144c1828108fa02fc00180670a062b62033c933126e00f4325893480c707ac56c8063102e24d2031c0030a0500a649980f9001604744828939038a260c140817b127a238c0ea898b0afe07ac16f847d065e000c05f4025927e017c398893b0e7605ec49e88e3100200d446e805d126603e449b800b023a241449c81c513060a0401e8aab13fa21fc43d86ed00c61f640ea898b0a9a173c2548067126e00f4376802500520c6406087cb015618ca033c6190c920cb4028819b0a6d018e49f893301f2002c08e81c51306014c0ba809702520f9c23e83f080bf05ec49e803f00ca238c400803511ba017449980f9126e002c08e8905127207144c18281007a345c02f85ed11122aac0ec882d106e1bb45a08d3b13c6048c49d893f1a5219fc031803f0bda002c08e89331002)))) (q (q (ReplayFast.packedGroup 6 0x8146258bbb0b6a243c0668d1716f62cbc1c9839119ae00242cf85690cf202a44ad861116822e3c2388a09119e15d43d583e1062224c40a287b7149e017a034c3c917c62aac4858c4b040a04ec33f8523126a256c5a08471141232bc2ba81350f560f84392813d149e017c64c806901c1033600f8719105e044c1e440c980ba1cc43fb86e10d1a1ca2061c28b065901a6499837d00fe247c0c2828f00d2171406440bb8cf204b204acb410cd204e4574408999ae32bc02e867901f22dec1c983910b261d54181846d126600d43af8599149e2b044ba88ed14e60ec40a38149018a1f345b683ef0e6624c41138d2918c20bb45dd405f80ba19e46578cd712ea23b453983b1028e052406287cd16da1ccc4988d290f1e318200fc935126604cc03e80891266007c01e8936803f072c499805f0e4e1cec09980f9096e228c00f82b901760d341e581ea803f32bc099867f1266017c3938c4b07861cc463087f100ba19e439d88a306fa32642cc837f003e02a4557807701f2044c5dd8b7b19ae18cc0408b71158226ac3aa8bbf0e4a0594476806712622db40628175079234a2044c0f3096e067c0a085d502c101f613384ed099a28da033c9571776068c4ad8936803f017c02e8933136e007c5f987c1126a019c001803901960df403e83050a0616fc040858480fb04cc499805f0e4e03e449c812080cf03e400f8933126a017c5f988050bd204cc398873b096e022402f801f17e6201449a89b70bd21cc439d81331592171c03380f90232017c39b8739134e007c3e08bf3126617a425b839b126e00f42238b8d0dda0a6c03e898b0129022649c83b314c6019e196816d0c29007e4db89350112017c39b87390e6224cc02e89350116007c03340899592017c39b87390e6224cc07c805d126a022c00f8939134e1c9c39d8133096e0cb430a834d08ca2aac1e58bb90ad209140e581ea80cf03e408c80211272269c25b81cb028207ac11780811456022449c401f81f224cc00f806680bf033402e89330736030c4db811b00be0a040a680030032006c0a58633038602041bf81370f9e1f1c3ce87870f061ac4355827e829b072c49980f9096e26dc245839b0b8e24dc4c38b0f171a056c02d414b81da24d202fc933039612dc02f8243130d046e09980f912660482061c93301f204cc061837f02960534066814f05861ddc08d8936829f24cc101411b896e046c22381ab07a505360d28936829703e449984b705220f4437282028187072c49980cd026603e425b814d029e13b40898889155620d40a580c2829f24cc066814d0396217425b8249029e2aac2ee414f829e0a441158936829f24cc07c81cb073612dc02f84cd0266030e0798937161e0694061803d0a46067c17a414d9266208c412898b01f2072c25b85ff126d009664c8024819b0174378889d0faa03e425b8933068e301c3e38935018202ac0e581131116222423288230f5e18cc16a8091159203b42c340a3926624d44ab8ac11682057c07c8b7b126e2cbc2ab80cd0146002415440cd96f60f840fd40a3926203e449b8b2f00ba19e46578b7b19ae19cc39280a3027a293c0cd873314e623b453880cd03ce06c43fe8b8f0c1d04ce49980f903da069449b40a38ce6187449887690eea021a045c08b116e02ba045c1c9155a2f2c19480390036006400b88a306fe1f1c51684ab0e72176c49f89b70e36028c49c808b121e16d4323412f81561c2a094c0a901da00e438540c980fe0df406441258082003a08fc9b7021504461bf864a82172b2449a4105862a0c845a6837f029d040e3c687cb06fe0bdc05080590611037649b893b0e6205ac3ec8aad015624cc297803d10de07b202cc05910dd01964998aad169a24d40558064819b07143f48a711932079c3ed8166817f1ef41c28679151102de64d8caf0aed02d649c8b9108fd024e49c8b9100122dbc10d8468810f293c043408f811e07a2035c73700d6063a047c0c10e35017602e893680eb0edc3fb8074811b24fc4e8817a81131b2c15f4087952e066a03ac0b5127d01ae0b781b880bb24f44998b3b12fd012e08a87f703b2178443481248083017400fc01f0042003449d808d011e1c9c1918041126e00f42f489350956258c1bf896116120bcc3258103023e11dc0398c03153205ca020c00d00821344693893f010e24f433c8c99127631840478727040a32bc2cc81e7126e064468b804b19ae293c03a404b801a0104268893f011e1c9c49d87f701260c8c04687a7020628343244041812624ec04787270646023400f802100d6021c49e80931276012c4cd81030081012e049893b011e0c8c0468087063a1e9c025406b863e161c081893f0c921fdc506404b8bd2119449e872706461cdc39c800d126e00f4013828b023e24d4025806b126a012c00685e901120c2454c8c03027501ae066872700a224d402585e908ca00340e2837f06f201ac2f4805108ca24f43fb8911112a226c05f80b702660f940c1855d0d8e20a205bc26103c901ae49f8a9908a2118418480b7066a26b4088806a819b0bcc5558c0317722a6447040bf8bd21daa05cc46900122dba05bc03d0432084c05c8ac708920bca049c08f011a024c00684f10e4e02dc20d88b5126902de36a89348127108421286d51269023e0468087127a023c49d8323126e0af43e3408f811e) (q (ReplayFast.packedGroup 6 0x4c034805d0e1a25fc31987d906f20e0c01185e9176a1ce439b80690b022fcc5d6874b0b5e2aac08e8833106e060400840238396008c3a5811d0f4607cc256809d0d2d008e0de87cb0182119401382e305b614a402880230c421534376818b022a030c51e40298ade24ec2318001127d00562b7893b002a118c000893e802b24cc49b8015155e01743ec808108ca006c2f48029176a227439b87391896269c01689330786021c000893f003e345c69480f916f616441c889ab0eaa15bc630801b00d201742c0854f01c6028a016ca7b0e9620cc41b898a802b24cc04084650ade24ec00d8069007a00542f48bb50e4e1cdc39c89a700522aac17984a9022a1bb40d980110b5e1172014c5e9176a1cdc00d8739134e2eb40be845c802b15bc49d8463000224fa009c937126a24cc01e807302220cd400a83350b06175c00940158f8e1ce42eb8013810e03e45bd893300e62b0428a8391155e26ac3aa8069014a26f45de830d03a20ba468b856f18c2006c597842d0aae00a44998087007a01cc05289bd018e07442b78001127e00cc043893300d20054009856f127624fc47d898d02a202cc2548037126e00f42318495040e124401680ab0b02160c2eb8935009e010c359832d054a041439d852310de015c3ae88f6805b00f42318495005a148c45b8058805b040c0168934806f24dc4ad8934806701b406880cf131a184a014c00111f60f846948c4b08da028a00dc01b0ade24ea00dc08701f224e410d8b7b17220cf44998cd700662d0400085e90ade16c449f8d2918c212d400f8d17003632bc4d588cf08a611b45138125010e03e449c821b16f616c425a845300d22ef40e28b911266160c2c08aaf126a1b7c09382170172312c30e8036803724e400d873b126600e402080ab123a04bc3ae871a80370ca449980870066000449f801f01f22dec5a085b1096a15bc6308d2919ae19fc49c821b038a2e4402e801b100a200c5078caf0cf226ac5e588cf1896081403a845309721c9464c80ad0052059405c81a680830284499401b80660004694893f0ade17a45a0808711f624cc63082051896006400d80fb065200e407c8b7b0b6212d466b867f1272086c5c88935158203b402280d30ef2233c22987250052010407c893904362dec2d884b517221de446784530e4a017433c8caf0cfe24cc1be8c9902ca2abc476815f02ea02e404d404185e61c2c38480a701b2029406d831b009900ce0008069017e12a40438939038a24cc49f84d108c604c412c80410156160c2c089350bae013c4b684fd043200cc49a871b00c2032c1c481ac80670cb448182c7006601741968619054a06340824041927e02fc0438939038a01744998041155a24d42428047116e02ba023c047095603643ec80ca817f021c49c81c5042a000449f825f090502b62388b2e814322dc057893480eb0174499803900361fdc4028075127e027c3e287cb14f61f6419a82f706b2028414e829f0695027e06080d312690106034893300820cb2049c6790259022e02e8863018a05d2043c05d001a1ac442b4069936e042a025cc99002d00de4988086805f19e434c4029995e02fa00bc93116da076c0724001926a03e402e8679195e022c3fb8069006e318449d8017168200a40008b91127224cc5bd821b0b62274c66b89ab142e260401788cf040a24dc597873b1a2e114c33f84710e4a1ef4049804a811701a42f488bb17c6312a043c05d0bf219e43de8a71010d01a60038001005224cc0548077096a14ac5dd8bbf08da00dc513893904c2092c2f68cd716f6318449d88bb00ba32bc33c89ab016a0c4409e89bb005e2ed449b8c4b1a2e1cec025c931149e01a201bc933000200a449c80370bd20bb201bc2610152092c2f689e2802f005c06e805c805f00a40008939117624cc4dd8120802f00a400b8933126e256c49a40178bd20bb41038029000224e4499893504d61fdc575898103421cec5558737009612dc1a683b301d200bc00b8036805f24cc1a6805d09520cb4324808b00c20a440558a0f032a0d04017404b800224e449987f7130224d457581a115561cec027805d03b2242c08e89370096047c254864900860cb40838199033a1bda01bc155024900a6297805c8003017400088e6802317a43658624800301746008933000202b404f893702a200f43fb8037117607d44da86f70746065c29c8a81043d000604f893702a224cc01e81cb006e032449d88bb00021ce439b8a7b175a2aac1d1874b09ee24d2000c9330fee22ec0008937021e00a2000c011000228ea04fc09f0e7600dc3fb805d067628ea04fc5b5121e0334657800716f62d042d88cd70012032449d867f006e318445d805d1266345c6008937165e07d41c9847117c6282409a87ab0bde312c1028725126a02fc527806912622abc01a40698b3e345c02e8679195e335c003867f126629c44768a73028e04fc0628d2716da326404f8a29038d017e4998523083204ea01bc569126624dc01b86650e4216044db8935048a26f409240378b6a243c02e80f91266072c0668d1716f62cbc1c983911176335c49b80090b3e15a433c83350192318449d8bbb00d222ec4dd80f91266072c49b8335019224ec01e805f097201fc1be81cf0a46231449a80a903fa00da02fc935193224dc499805d01f2032449d867f18c2) (ReplayFast.packedGroup 6 0xcc5de8d290095004e499802b064a0c8c1938329000e06fc078860d095212ec26184bd002600ec12a82810b7224fa016c01b00aa1c9c39d802d00660172016c02d002a0172016c02b126624ec19a802d127e06dc021804700720bcc04f8036808f24fc01581bf0dba24d2021c02b126624ec0df87770dba24d2007c00f126500de015893300062aac14d8007037e00dc42388b1107e09c412e811d05a20cbc45f807f03d60d8402e4031805624cc0df800712e600d449e402d926600ac49f81bf000e03c44d788a3073a00e41fd860d112612ec0db402b926a24e4016802a8047008c023402b926600ac01e8936805724cc49e837d00fe192a006c02b001a1e0449b402b805600a449e402b8d62003200fc93306fa24ec00f893712660004162843b007a0bec19184a909c601e4518401f92660004397801f01f200cc49e802b00a624da015c933000200cc49e828f052a010c015893702b200f40b84005800a00c202bc0050a1d0036002800c80ab00140354053800a0262028c0050311013e002806e809b0014080404b800a1702024c0050245011e0028690808b00142be4043800a12c2020c0050be100fe00280bc807700140734037800a141201ac005093d00ce002852e805b00143ee402b800a01c2014c00510ad009e00288e6804b001442b4023800a018a010c00512f9007e00280528037001401f4015800a29d2009c0050dad003e555890b05e5001649a8933001e05a40024011804a24f2002c933001e0084008893b000a26dc5dd8937087600f40ae87970c7224e449f890f11760ad435881f907fa093a008c937001e00f43cb893905761cc431c801103d9001649b80050cf624f4007802b169a01942f4893f0026006c06e40139272231c1004005965e2d040108c4b003e03e45bd85b1158220543aa8bbf0c3a24ec33f8c61126229c41e18673004e24dc33d8cd719322db420b8a730bf6004c59e8669028600f4007843b155e255c08f86a1000a008c04a842108b6248400a8b8e8027008449d867f003e312c630893119322db449e8679001e10ec1628cd701ea00b4019803b0052004c2448caf0ef500ce2cf841301f2003c010811f007a10ec1628cd7195e1dec24483bd0026055c25b83a1034a0d3437a81171a4d00b666b8021127619fc00f8c4b18c224c45b680f51a522f6c4228157091232bc3bd4029807a03e400781a50de9009e3ff80b6803f2cbc07c801f00122d044998aaf0069008e49d82c51169007e0e58937126a003c4db84f104ca1a1200bc93b18c20062007c935126624dc054897f001e005c64c8027126602a449b8049000224fc03e801f1a7234ec2028023177a102c56381b500c1007e0078bbb126e24cc4ad89ab001203e45bd8b2f00ba2d0423885750042312c1c983910eaa2efc4ba83c30ebe000449f801f1a2e34a433c81870cd20fba013c93301522b22011cd391a76103c20681c301ee03f407f402180422eec07c8b7b126e009c278801711f624cc02e80010cfe1c9c33c87d5068e24fc69480b118c22abc00f8935158201dc4bf89ab00ce345c5648c990eaa15cc0118bbf195e05fa013c021126e24d401588fb158203e449b8021126a00ac0e588270bda24cc4ab8001011a02a40a88b410d0624e45c78b7b0a2a0e4402e89ab0eaa233c013867f17762efc49f801f1a2e15cc6578c991a5219e44f18c61155e2b24033802302fd009e65780011a52017433c872701f22dec28a8391061a00840048bbb19ae24ec29a8193128e2b54557815f0105008e69d881f00a9008649b8021127a19ec49a402185a624ec49b800f0c72285c49f401b82560b1407c87d90faa0af403d87fb12660c8c193810d033e00f425680df0222264403c825b035e0cb200ccc4b0375005e02e893b03c607b44f18731066a17ac5284015858a10dc227841d0352264456382f280270ef468b859f07fe1c5c06a4011927624cc03981110211003e04380f916f601a402e8933003615bc49d8c610cfe00440118b41000217a42d8893f1a52007c68b8013001e02ac2c18581155e24d45608127126e2cbc4d586df12ae077c6258205007a1e043aa83e119321c940b28093002a312c499893b0cfe3184311803512622db466b808a802b035c0bb8615070e0e241c1896500c202240da8546801f021c0118001127e007c68b8d2901f22d042b7893b0cfe3184034805d1266009c3938c4b040a072c66b8015003200845428029177a326433c89ab01f22dec2d887551266003c5c788cf08a6005c05c8aaf0dbd00564998013000224fc008856f00d200b40608015126a04a430a4027804e1f12016c0d7126900a625c8a5e804f021c06080110046000449f80690ade004c04f8587177a2d04630893b126e2cbc4d580f916f616c43aa8cd70c46000449f801f1a2e34a433f805d126619e4238893517962abc33d8035026a17bc62582050095004e011856f010e000449f801f1a2e34a407c8b7b0b623184034805d126626ac3aa8aaf004e004c2b7893b0b0616042eb805e804f01045e58bbd18960f0c05140238ade24ec49a804f000224fc0088013010e01a44998937092a054c184831b131a12a200ac05d0fb21f2a008c56f1276119400885e91371004649b801b00521b2c2b7893b0bd211945da87370e7226dc000893f126600f404380f9002a))) (q (q (ReplayFast.packedGroup 4 0xdf402e800700fe06fc00d8015003224cc015805d06fa0d843bb8937007a03bc4628a630659006604881eb1312047404b803d126d003e4cd84610581000e3988002801701440114003800600cc02e4003926600ac0058d170e72009439b8045127631843938205195e1cec00681bf177624fc694800f06fa0dfc66b893d193219e401a8015050224d4397801d102e18fc03b84a90006027c25a80eb177e00640268767134a1e54283400f805624fc39c802500421cdc022893b0e7606fc0078329064616b401882810dba24d2007c00b004a29ec39c87370e4e1cec02e89330056003c49f8045127606fc0208035002a0a04143829b0eee1b7449a400b926a00ac49987390e4e009439b8045005a24f464c80371a5224ec6308205195e19e42cc800d000e2dec5dd872f00ee12d45df8019005e335c4d58a73016a0e2c0058b6b018900de0158933001a24d43978000805b24cc49d8409126d00960168273004a0172016c933005624ec6308727040a312c33f8caf0e7600340038b7b1776006c02a802d06fa270c66b893d1932030433c8599126a2b0453189c50e5e01dc25a8bbf003200bc539838b006e004c3c68815000202d469489310022002a016c02b0036015439d81bf127600b419483230b5a00c41408057127e1b7449a40379a2e) (ReplayFast.packedGroup 3 0x24cc015800d0e5e24d2002c0050bba0244555890b123e095c09d828f149a17140474005926601742ee8361123d000e00287270e6224ec39b873900061cec49981130016006c3848b0f0e0e016c0098648800b005439887270e6e1ce40078c99127a000c006800b0032335c499893b18c208145dd800716f6118c5a085b1096a2efc00b80bb1a2e00245978393141202d45b584170ce229cc0628004803300cc49f4015801e24f400187311276115c019893e801f24cc015800700fe000c39d81bf0e621c9c49d837d002a131c52486c10d360a644c48213010a1ddc3248af5088a0f14007893f003e24d200ac9330056)) (q (ReplayFast.packedGroup 2 0x16c43aa8bbf002e000466b80b5126624f449d8c61040a326405d867f189634a45b58931082e29cc2fd8011009d00260158933001a1cbc49a40059266000c002893b0fca282c0048937007a1682004c00301561f12002c933005600340028003007e1cbc49a4005805624cc1be800700fe000c0df801b000a) (ReplayFast.packedGroup 1 0x6001449e8009000200a44f1821d050a0e9a000c00100120122000c009001a26ac002893d004e32645dd800716f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082008840000000090005000000000000000044020001820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082008840000000090005000000000000000044020001820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008840000000090005000000000000000044020001820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 60, 77, 86, 90, 156, 158, 172, 175, 210, 215, 219, 229, 235, 250] 0x400082008840000000090005000000000000000044020001820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
