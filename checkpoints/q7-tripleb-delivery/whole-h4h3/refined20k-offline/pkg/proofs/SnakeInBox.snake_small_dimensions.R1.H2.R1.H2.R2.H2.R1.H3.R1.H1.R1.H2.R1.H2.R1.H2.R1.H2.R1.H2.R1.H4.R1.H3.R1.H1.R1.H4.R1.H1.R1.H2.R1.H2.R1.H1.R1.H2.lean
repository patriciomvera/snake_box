import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x19a324628c3)) (.fork (leaf 0xda1a432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2744a815) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1422741081d)) (.fork (leaf 0x1d62b45588b) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c54869)) (.fork (leaf 0x10f18d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x4f01e)) (.fork (leaf 0x1662ac51883) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d234464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021e43a869) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15623c45883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xda1942682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1c22844f899) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1a433863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1161ef)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba15426845)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe61ac31823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a228448889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61d439833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a432849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846e8a1)) (.fork (leaf 0x102a03) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239c638a7)) (.fork (leaf 0x19224444809) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21d439855) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1da2b45288d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10e1e9)) (.fork (leaf 0x11518f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c63897)) (.fork (leaf 0xf61dc3a873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0x12689c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744d895) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ea2d459895) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15a2744888d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e899) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xda19431845) (leaf 0x120890))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc31853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xda1341680d)) (.fork (leaf 0x1d22c454889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61b43582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1da39452865)) (.fork (leaf 0x2022043f879) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d855) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3a473867)) (.fork (leaf 0x18624c41803) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1111f7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca334628c3)) (.fork (leaf 0xd219422825) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1be36c698cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xde19c17827)) (.fork (leaf 0x17a2c4568ab) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xce19431823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23a472869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1b235c63857)) (.fork (leaf 0x1021c436869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6604c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1d636c668cb)) (.fork (leaf 0xd219c32829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0xc217c2d84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2444688b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea354698c5)) (.fork (leaf 0xe21bc3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e2744d893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc39867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xde19c27847)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b859)) (.fork (leaf 0xee1cc31833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x15222414809)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61bc3686b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21742681d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x11e23445883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43282d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x110a1f)) (.fork (leaf 0x1822844f89d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10e1c5)) (.fork (leaf 0x1ca1d432825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d439855) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c456891) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1a224447889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61d439863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d452825) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x116a2b)) (.fork (leaf 0xf61cc3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d452895) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021842f859) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744680d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1a232462889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12581a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19631c61883)) (.fork (leaf 0xca18c22825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2744c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be3746d8d3)) (.fork (leaf 0xe618c29833) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043e861) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ee2e45b897) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x18622c41803) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16e2644b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23a472869)) (.fork (leaf 0x13e23c4580f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be3646b8c7)) (.fork (leaf 0x108a0f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc214427849) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a433865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742681d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x10f1d3)) (.fork (leaf 0x1da1b42682d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1942a845)) (.fork (leaf 0x10e1b1) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d89f)) (.fork (leaf 0x103163) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d632c5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x202384688a1)) (.fork (leaf 0x1021f43a86d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21742a84d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d239c53867)) (.fork (leaf 0x19226444809) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e899) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ca33462845)) (.fork (leaf 0xea19422825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x14224447889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1d439833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744d88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2e45a895) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1be17c2b84f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023c460881)) (.fork (leaf 0x1822844e891) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62744d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1dc33857) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea19431825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xba1540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233464851)) (.fork (leaf 0x1d61b43584b) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043f841) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2e45b837) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1a432825) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239454869)) (.fork (leaf 0x11018f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021c434851) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x73066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a433849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744688b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1ac3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f821) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1101c7)) (.fork (leaf 0x1ce19c31827) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1a432863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61dc39853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b435863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba1542681d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de39c638a7)) (.fork (leaf 0x15623445883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43284d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x14227c4e821) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1101ef)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d432855) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e22c456891) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619c31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a224446889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc31833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d21c434865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61cc2d83b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2d452895) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842c821) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3544a855)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x87)) (.fork (leaf 0x15629451883) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238440861)) (.fork (leaf 0x1762dc598a3) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca19431825) (leaf 0x121812))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043c871) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1da394668c5)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21742d855) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14622c41803) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b435865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215422815) (leaf 0xda19416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b235c69857)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5702e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e434859) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee39c53867)) (.fork (leaf 0x15626c45883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfa1b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4c821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xda19426845)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc39863) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846c8d1)) (.fork (leaf 0x104a07) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c63867)) (.fork (leaf 0x15226444809) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e4748d9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1b432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2944682d) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45a89d)) (.fork (leaf 0xe619431823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c63857)) (.fork (leaf 0xee1d439863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21a433849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2744888d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023f460881)) (.fork (leaf 0x1422744c821) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762d459893) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ca1b432863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1ea39462865)) (.fork (leaf 0x2022043f861) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x18628c41803) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2b45588d) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac32863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239464869)) (.fork (leaf 0x10d18f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c436831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x6704e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21a433865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023e440879)) (.fork (leaf 0x1722d4598a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2f45d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2744688b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc2782f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844f821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10d1c7)) (.fork (leaf 0x1ce19c31847) (leaf 0x124818))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xee19c2b847)) (.fork (leaf 0x16e2d459893) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219431825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16626c49883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61dc39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x19222424809)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742a84d) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13623445883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f89d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10f1c5)) (.fork (leaf 0x1ca19422825) (leaf 0x123816))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x10d1ef)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d432855) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d45683d)) (.fork (leaf 0xe619c31843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1d21a433829) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842e851) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19a2744680d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3746a855)) (.fork (leaf 0xde19c2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7)) (.fork (leaf 0x14e29451883) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1b232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12589a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62d459893) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec35863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043e841) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2e45b837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee2dc53897)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14624c41803) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43582d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xced96242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xce19431843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c437851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5d03a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219c32849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10e1dd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45a899)) (.fork (leaf 0xc217c2d857) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2444688b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1111d3)) (.fork (leaf 0xe21bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f891) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xee19c31827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c4778d1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x10c163) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a625449883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc31853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x104169) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1922a444809) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca1d432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1422644b889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xea1cc32855) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3b47586b)) (.fork (leaf 0x16224447889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21e434867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10aa13) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1762744d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d459833) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d432863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a25449815) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61ec39833) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043e879) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1722dc53897) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2681d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3a473867)) (.fork (leaf 0x15224444809) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43584d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca334648c5)) (.fork (leaf 0xea1b432845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d439865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea15422815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619431823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x11218f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433829) (leaf 0x12681c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2cc52895) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe17c2d857) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35469855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844e899) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1111c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc33857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d459833) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xea1b432863) (leaf 0x120810))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61b43584b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3b472865)) (.fork (leaf 0x2022043f87d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1de39c53867)) (.fork (leaf 0x13623c45883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce324638c3)) (.fork (leaf 0xd219c31827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x103145) (leaf 0x1121ef)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac31843) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16228448889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a432849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13583a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x10218428821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c64869)) (.fork (leaf 0x10e18d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x4e01c)) (.fork (leaf 0x15629c51883) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x106a0b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc59893) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea1b434865) (leaf 0x121892))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf616c1d81b)) (.fork (leaf 0x1762b45582b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043c841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3946a8c5)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6d21c4caf110da2ca21c2c6d30db21c3a1c1c6a90cd90dfe2cb858486fb2d2c29a833286f70e6c5d2839c86f33dbc2658f7086ef3f240f28fca86cf0d9c5a043758f921f1c0c0436d96821b5c36e870e86cf1c245ef870a86c72bcc5ad43538f8a1f0c0c04345868a2cfa0dcc1b9168504ee09d8145030d0d163748bdf0dcd08fe11f8b46866b12ec5d584bc86571f0457b880c864b247c0c04323866a2d2a190c1e50b8909261248b46863b16145a7431b85aa0b3c0bf4319827a12d218bcad515790c560c7874b0ef21d0a121c2491732090a183c3c70786060a0d9c1b316850c165618b4e860711142c643018dda2cfa17ec95d05f90bfe4d689a516b50bf64b0818685f71bc459f42ef96920bac17782d902fd0bde2d9858085eb1604179c37306e205fa177cb49167e0bac20e817f05160c2a176c36306be05fa175cb3f083a0b2e03d80e485932cfc20e807f01c90b1e1b3836502fd0b1619d834103050b0e7f58ffa842f085c71642c1842e38aa15fc2171c510af610b8e268577085c71241ed83da350215cc1ed1a7d0ade0f68d3c856b07b469d42b383da34e20fdc1fb1a650a8e0fd8d30854307ec697429f83f634b214ec1fb1a5507fe0ff8d14852307fc689428983fe3442141c1ff1a1d0a060ff8d0c84ff002c682427d842a32d213dc215196509e610a8cb084ef0854657427583fa324a102c205190509ce1028c80840f081c63a4219840e31ca0fccc65043207e462b426f8432314a136cb3d115109ae59e864682472cdc09142658d8e20fa022cb3f008a039212ecb4b0a5a08d6158832c84671c943938b5a846301345a14227831a19d4486866c843f38fc720821d85662d2a10bce210002388a0d7c1af168500be5a4830b005e0c4a104cc8b191a080e3408b4483ff34240c78d0a83f7349c694813f968604fa0fbcd17170a34620f9cd431a8a07c60bd8b4283db34d40d68d36821333dc67a8ccf17023342005c00b19ca33ca005c21d0212085465b82111952082464c8205191207cc0f881f703f607fc0f6800b1ff23fdc60c400b8016309a0f6c1ed186907fe0ff8c3e83f707ec62641f783ee31720f8c1f118d907ce1018c7a8213085410881fd040a081c6658ccd197632d46528ca7193a32546418c75042e07e40f98c5518ae314462281091885085e632821718c1087610a821103fa33846718ccf19a2086c6638cb5194e324c6458b771919086e6688ccf19722df465d4219843231040c48c42843307cc62242178e022d0210accab032232b2108c1fd0412325a0fec211042a07f40fc81f318ce31a46308c5518ae31446228107188508561038c768423081464242098412081c1018c7884130814643420798de000c638420598fa063463f420383e207f463541f183ee07c462d41f783f607dc62541fb83fe07ec61e41ff83fe080c7fb8ff5182d080e0058c2483ff07b461941fd83e207e462c41f183ee07c462441f783f607dc61d41fb83f607f47fa8ff3182907f60058c2283f707b461841f983e207cc62341f183ee07c461c41f783ee07e47f98ff1182507e60058c2083ef07b461741f383e230dc0f981f71fde3fb460741f7801630720f9c1ed185507c60f881f31fe23fbc60841f38016307a0f8cc2d03db2cec614400b966e306a004c009179e002a0f5c009179a002a0f2c0091796002a0eec0091792002a0e9c009177a002a003c009173e002a002c00516d6001a0d6c00516d2001a0c8c00516ce001a001c00516ca001a000c00116c6000a0c7c00116c2000a0c6c00116be000a0c4c00116ba000a0c3cb3d16722d5a0c1cb3b166e2d520c0cb39167a2d4a0bfcb3716762d420aecb230015056e590800a82b32a94005415793c2002a0aac9dd0015054e461800682a322f4003414f9176001a0a6c8b7000d052e43d8002829321e4001414790ee000a0a2c76d000d050e3b4800682831d04001413b8d42001a098c697000d04be3358002824f196c00341258cae001a08ac655000d044e32980068223188c001410f8c42000a086c61f0005042e30e80028213186c00141078c32000a082c0070c2a0012070c0070c26001206fc0070c1e001206ec0030c16000206dc0030c0e000206bc0030c0a000206ac0030c060002069c5c1001103462a68008819f10fc00440cd887a0022065c439001103261658004818b0b2400240bd858e001205dc2c5000902e6161800481670b0400240a7857e0012052c2bb0009028e15c800481430a0c000409f8502000204ec27d0001026e13c800081330564002409782ae001204ac1550009024e0a9800481230544002408f829a0012046c14b0009020e08a80008103042c000407982120002039c107000101c6082800080df0294002406d81460012035c0a1000901a604f800480cf0274002406381360012030c0990009017e04b800480bb01cc000405b80e2000202cc06f0001015e036800080ab01ac000405380d20002028c0670001012603180048067017c002402f80ba0012016c057000900ae02a80048053014c0024027805e0002012c02b0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x128c79442c187563cda15fc2bf09463c9a15fc3ab1e690af615e84a31e450af61d58f30856f0adc15e821f1c950af62588e58856f12bc73342b5856a0adc10f8e48856f12c472b42b5895e3992150c2a1056a087c72342b589623952150c4af1cc50a7e14f82a1043e3912150c4b11ca50a7e2578e60842f085c14f84f51c210a7e2598e1e85070b0414184f51c1d0a0e2598e1c84ef0afc13b84f51c1909de2598e1a84e70af413984f51c1509ce2598e1884df09bc15b82071a3e0a82137c1f31a95086610c82b5053e0a0c68e421983e63522104c277091e0824139821904de131a2f0c7591689010e31c8043167d175e3a787b90ad90bd65a785af05e9139e2d784e68a7b29bc29e8b4a890300042404117831e112408e81168b1713a45a3437f969e0d642cb837f1732162a218c37f169d10be5188a33086210ba142c001051a111c14245d5831a01ec1ad80748713063c0b98139022d0e0e0c68382870b0e145a0400980120e222e6cb4f15a62af22e2c3b917560eea113c6cd0f66089a2e1c06b00be0eda2e0c06100da0eda17dcb3f0dd62f6417d43f393322f944d04245968e0fcc5c782448b0b2d3c2c58b990b0916262c48b4e8b0316045a745bf8b162d3a2dec7e7168916de3f28b44800f001c43a45b5800221fa0f2c1e5162907ae0f585e681d303a459f45ad8dd22cfa2d3c6eb167d168e41d8b468b3720dc5a3459983221a9a2c7c0010509161e0c781168883074c2204583835a1dd22bcc18d00e9038e0718b3e81db03b459f40e581ca2cfa073c0e7167d03ae0758b3e86170c2c5a44031831200c20dac1b516850c261848b48859b001416641b183622d0a032c00300c915b60c7874284e3001c138432f865e2d2a189c31316910c461888b48861b0c345a4456983d62c7a19bc33716950cb61968b4a8acf2b0c5a7455580122ca22a9cabb169d153e41e8b468a9b1f8c5a2454b958a2d3a2a4cabd169d151e2c18b4e848f091c5a3424384862d1a29cc70f168114de0c6866c8a671c4c5a045318e122d02294c7111681149e3868b408a2b20e45a344cd906a2d1a144c0090bd909e626684d316b1081e144827919fe34040848b4119ca33a466a8207080732e43658cba84f3339413c42e99dc6100c77242e385c60ba40bf45118b7204f410d4175968605d409b81ae8a1f25b44b98b5a898f131c631427984f233b224cc4991f7d142624c8fbc84130824647448f891e327a283cb49007e01241864505968a207c3f3450394ea29e41b143439d260d0c74a44ff9b92208c6e544fd93a22d0227ccb49061602cc18644f791a60b944cc44f59c0e132c70244f39bae37245cd8dca89e30ebc045880c861f0c3c5a444ef93622d24169830a89d31b1c41a44e7856212fa272cb4906262dbc187407380e601c40d744e385320e5a0dbc1b7168513864348b4089bb14d40b2850089ab1de43c08180899721c45a04351968e09441f94241968e0944120833383d2079c0bf427f8d221c2213dc333169509d63c187850301086e29d8470842b06243124211968a1fac5f587e683ff1d3c3f141fd921a24240c041fb878a0f045ac41f79d260d4474a41ed9336301c4cb400b83ee132c0f681fb040a34940ff827b04ea002c0fe8211042a3414683821b04fe32ec65c8cf719ea322c64680bf0da22cfa13fcc93194e09fc65d8cf7193a1bd45a0427f996a328c6598cc919ba3394677427584ea330c13f810919b109ee13f810904f63374678800b1a0d132e0f98d4e83ef35846af84cb03ee3542265c2051a420a8c15c829183e63532102c291099609e4678820504f6337a265cd0304f233946764279840a336c66c821b040f07e465f420583f209d466241f984f2132c26a8205040e131c0fc44d584123242265c48f1941131e5a58b4318c2013c62f44b39c26001c70a44b19c9a001472744af9cb6234c72e44a39e3a0e8478f449b96923e3c2928f9089333eec2368fb8892f3f6c0f58fdc84fb3f8c0048fe484f709d4664827d091e0844652427584f6125c1048274892f123c651420999163234104807f167d07ce6a181f3168e1e1c6a24493968a2b4c3ab87e2892304d40de81b686a72d3c1a983251575123e64d83af193912361ab828b073d120e5a78ad30f5a2b0a240c2ab05c60a1223fc7e9168911ee7b784d11ee111e64fd8bff13f911de3f08b4488eb02240c144738b0e2d3a238c2b1096911be0b78513032d07c60f8877f168d11b65728b4488d32d04386813108cf1c5c0c344658dde2cfa231c4c70992060a227c0a9015a05fa21fc46108be05fa21ec5070a222d6221dcb4b07420cda098cb410e1a04c43844439858a0c3221ac59708961632218c7350e6e2d6a217ca37146628c451a81870e5e1cc45ad44279ede28e47b8442392e225dc0c3441382c2090a206c4bf171212e21bfc35906fd102649086cd132d0c964908324880b2d1c43487c11075100e4b58967030d0ff65c381b486630cc45a543f99afa364a1c6c44507190d8e574836287e709045a343f1968606e45c481b287d714ec19943e79f4607747d243e39dc60f2477243b186b2161a1d7c69316810eb675b8eca87573cac0e98f2c874f3f141d343a9976e16221bbc3771f9d0e9e1bb8fcc874728cc5188b5a874310d45a543918d5e1baa1c6c5970b150e2e5a184ad094a) (ReplayFast.packedGroup 6 0x1c8601c8030866b118c19a4077810e01da38fc7210e3e2d6a3a1c13f03691bbe7598ec91db61bba3a0c69110310d1e1a38182810b021403b46f5968e098c37a473f910616d239ecf631ee907466bb81d11af11cee09a84c906691ce66b284b08b3b14742ce81ea8e6f3b0c10cced71dd907e6345880c821307e408482188e6b2b4c5a2473380fa1962398c1830e5f01f41ce472d9d3a1cae7398e868e4f35dc3cb8d788e4b058438747139ede29347b8437b80fa0f1c1bd47119aee07146bc43d99dc60f64772470f8306196401d86bc8e1b12e45d484bc8e173d3c7b1470985220ae2383cda11b51108e77184231dc9050e409814310191b9e7ae83790c663d9c7bc86e8898b1314373424f84aa093c5ac46ef8c4a19043148f050c5a0afc37746fb90361bea369c81d0da51c1603f867f01c91c0667b8cf501ea1bfe07d81828df720845ad45799db63bc203bc0770af11bde717829b1c611bd60bc823e82c701340b146f189aa29a2377c6331e861ba4376cf530dd73d9c7bc43e187c2060a29fcf990a7e3e6a374c63b0bfa0ddc3008291074e0ae2373c4c316b11b9640f81868dc7099c5ac46e1903e204a36fc6710a6d1b7634685368db72cfc33f88570b5902be5a3824f04be090a055c0ab015e05fa36ccb490a26010418546d7815602bc32d46d58b5e16ec2a946d38ebe20520e6c1e103991b461d785308d9f2cfc01d80fb01cd1af60cb8b8303391ade14b83c3073d1ace27c8659032d18c607f80fd16b105ae0b5817e85f72cfc217869b0c620bea358c77b0eee0602355c449088e05fa354c30d17460c42353cb3f0cf61c54180415193fa05444fb46a58eaa16da351c8450d431df441f469f8d0e207c34ec81717da204a0e6c0b10ca1071e0e381cd060d1a6e51a8a37030d1a6622a869795a6152234ac203167d1a4e26582630b450ff65a183fd03651a263be8a7d14e51a16130826916b11a06145858e82c700d40578163006119de157858e871b0e345a746738242066a03cc08100f21602336c49f036919ae434883e8cd32d2401c86568ccf132c13184cc8ccb219442085a28cc706f40e083068cc305840b384cc8cbf094412d85a28cbb04dc2c3465b88ba116c0bf419383262e2c0ca4659837a07040c1465796920a64290830a8cab114c329c5970b191946131825102c2092a327cb4f15a215220bec03702fa00c2326c6bf0a6d192646889968c8f107c5a44645936226bc5a48b3f0a260104186464187c63bc22d2c4c50b4a12fa31fcb3f01da2dd4073463d967e03d403e80e88c0f3d2c7b245fb9e963d7a15ecf3d1e260af22fccee91df917de1398ed88beb3afc76c45f39d7e3b4a2f8ce991d5d17be10f8e828bdb39bc74144b39cde3a22257c4b3095d17ae6e78de48bd3373c6f545e7853a36e22f2cda51b71178e6d28dbe85030a046c941df83be35ba2a2cd551add13d60ef8d68896335546b444a3894612c42fd8f3e8947128c7a644b185760af42fc8f1485770a7c2fb8efe853f0a7c2fa8eea853f09cc2f98ed484e709cc2f88ec084e709cc2f78eb084e709cc27a8e9a84e7087c2588e84843f087c139829f057638da10fc21f1ce109ce24d82730bda37f224dc49b0bd6379a24dc2b30bd23742159c29d0bce36ea14ec29d0bca369a14ec2810bc63652140c1f3056635fa0f9c1df053a35aa0efc28103e6355a03ac18d015201ec0ef807489332c6454e4497962e226221bcb17138d040e21b81028253151409441f983f2181a10cc1f919d2086424d8cfc850307e4140849719d50f9e1f384988bff17fc24c460387ce180a31dc5ff0c0518e67b68f7e8c6f3dac7bf46359eda3df2319cf6b1ef918be7a28f588c5b3d147ab46299e120b02312cee11ded188e76f8ef68c433b8477a461f9dbe3bd230eceb71d99186e7478ea48c333a4475246179d223a9a30ac2b71cf5085e6f882168c2737cc10b46119b8e376a307cdc51bb518366e38ddc8c17366c6d8400b8016362a304c00b1b11181e674828083f3181c0fc8cc08c0f32f466b427d9fa609f215ccfd104f90a8e7e98fd685233f447eb4205840a35ca137c2051ae1002e102800b1ae9081e1378d58840b181c14882b90546081c1028d228c0f09bc6ae460584de356a13ecfd504f90dde7e3837689333edc24c46039f6a1262284cfb30a1118067d8850887cf3e341f345ff9f160f9a263cf89098d17f67c384c6891f3e0c24744a38bf63cea160cf1b05810afe78c82be87573c5c1d584a31e490eae1d58f328bf717e42fd8f1109463c822fdc3ab1e5d17e677d85f79dce17d676885f39d7a17c675685ef9d2e13d674084b1843e39b215bce3d056d0ad671d82b4854338e415044af9c6a0a7a10fc2bb095e12c4719821f1c8512c62588e50895f12bc72f42179c06085a141ce01050509de6ff8276896737ec13942bb8bda0aec2598df909ea3822259c4b31c2d17b66f185eb9b9a17a66db85e79b4617966c885e39af60ace6b3829d83e6354a140ccfb043107ce24d81f305660a7468d8cf9050107ce0f98d468937339c24bccbd19a5082662882088587313c104427d858609f424b8fe084fb09f47f442c38586126c24b8fde893709f47f343e787ce3e8424d8f9687cf0f9c7d544c7898e3e7c24d8f94898f0f9c7d4448f891e3e7424d8f92891f0f9c7d342c18582))) (q (ReplayFast.packedGroup 6 0x13401847458cb61d12465c9051195236605b817e8087010c18548d78d361d544fc48d58e9e15b2466cb4f0bba11ca465cad50f5a21e2464c0db030103ae0758b7b01c51956228845302fd194e329865508a205fa23bcb4508ee1532314c6751125036e06d80d50f521daa1a7c6290c590d2e1a5834f16b1013e0278b42918f234446787bc918b3bb4461c7f51e020eaa45cc84d117123065228f70917f0b4c5a448bd967e0c045e884648f9f21a441f47bf8c8e26bc1ca829916911ef63df87bd03010086010801f0e022cfc3ed8b408f133d1c7a78f690c7218ec1bb8789074e18043e785fc91772b742b448b98a2a2fe42cd434f9d260d3c74a48b7910a16d245ac88b0b690d2e74a8e9306962d2a1a7c34f169517e62fc82bc91672d1c46788d1116206043de859a9163233c13a4589969e151c5dc8588915f06745b8819a915b22540c088cf132d1b7636e8cbb0ffd22a635a86710f56224a074c0e9167d229e3ab8a7d13ed11de5f98476898b131407980f908c5229605e8182913336d427f8dbd1ba51bb62fe87f30dd912462488b42897b26845f08996814f12d405384bc912b245448c818091272464347853686cb0d94447c28b059e1d123ebcad30fad13ce6ec84f31b6a36f2446cb4b05a6097211fc24716f608fa444cb4b04f62e9c198488782fe113c018488389ae2d62440c90b135e2662283c251032d0c365a4830f17420c32271cb490a1610e20edc647135e138c5a441d983b2076c5ac441988322d6227cc4f90a0e060a43fc7f31ea521f6149818290f72e841cd4297852e21d243ccaf9158d21de1dc8ba7076d0a6e14d8b48823f047408f89f890eb0e7c5ba8398816702cc1a4818283a7074c5ad487390d22032438cad110b121ae4238b448d2b211c33f85ac80ff01fc34a48658a26210a42ec77f0006060a42dc7b515aa2b1a42cc9f917d227fa42ac7c115ee2b1a429c9770d36214600183d30305212e3da8b44908701040ca443996920b4c21c483d827212d241dc8a30b6920e65698ac6906b228c41a48379692107436c4835914a12d2414c9970c92233c1ba481390262d12413c6c71681209657a8ac690332d1408f8ad30a992056422884b032d204e3da8492893b0484264849c8dbb1b2c5a046c18d821b72034c0e500d2039a17bcb4f03c20bda3b8c355016210b43b844678e2a119a408c1950126065a407cb410a4e2f6c294480b96920a4c189480986ae0abc34048058192060a400c08b0ba9013e0278b4a82db00e40b681948fff339408447fd872a2ed41cb47fb8d8e265a3c5cb43026a06f40da46e9835a061a161c2c31ed218e43e786e88ddf0b0c3c58f391d463ad474e86ee840f14fc6b28b431aa21c441038d6d1b011b9e16186e68ff30b0c37445ff858617fa314c78b0c510af679c878b0579123e161848e894714fc79c878b04121bdc2518f6487571e2c1d546058a7e1812257c6f7095d087e29f86f70412087c74442a18dee0a8215ac6f70569185637b861484df14fc13747f78a7e081a0efc2090a7e077a102c53f040909ce10486f70a7e09cc76945ef841214fc37b85ee8bcf14fc10485e6856714fc10482b289eb082429f84f4893714fc104849a850314fc104828083e714fc10481f2821314fc1048108853b14fc104829d1b7d182e005860a8bef14fc37b82090bed18ee161863a87cf0b0c1f346038586180a263c2c3098d17f616185fc8c5f3ce4317462d9e7218b215fc78b057d0b063c58f0b05811fd679c8f408fe73ce47a147ef8d8224844cb47ed82e605dc0bf47eb94ea29e45ad47e9874227445a582b107651f9e5a287a7103e0842074c0eb16da03a23f2c911122606021eac3cd0172060a1e6c3cd07aa2d623f1cb49068200f418842d785ae0b740bf47e1969e1f0457c85528fbf1f0436a47db99ee1c7467a47d99d760f8c39b47d78d3627f23eac88b14011f4e5a381790fa3098c12347cf9ef23dec2138f5d1ec51f367b7877f1ee11f2e104853f1aca0a023e4c647081e267a3e3c33d067e2d623e1c2c5054e0cda313c6430c4e08523d7cb4304c604f40db47a59cfe2d2c7508ea30f470d0c7438e691ce51e8674e8e9f068639a42f6479d86ee18041d387888f37203c5f9880c83f321a43df81f88f331ebc5a24797903e1a1c4084793885a0d541d947918d961abc31f478f87420cb23c6c8451689182644589f6801714fc304800b0e22358a005c26f001514fe68b85e11a310b0e29f8b4284132d24161804704111bde37b8b488f173c3c786841e8f133f6413e47878d821a2c29b416f82de14b629685008ecf05b43b3438d969e16bc1c6477f949a292c0c34421882e10845ac477b82f205ec5344673837a19ca35bc64708160fca1f5cb4b05620faa1bdc37b0d6e060a2e1c5c30b8203b23bbc3af0d220eda3bacaf7158d1dce1d089d107791dc620584008edf0ac421683bc8edb1b0436281808ed706043b083148ed32be458285be8ecf00d40184765967e105c07f80e88ec714e408a85308407080c33f839c8eb72be42dd83bc8eb32f5c2d346e18d0e1b823a9c68b0dbd1c6e38c871b16b51d4623f8bd70d491d36297850087071a2c1c146a5968a2074352447f968a20743aa847e8e970a3c3a24747968601345a1853b027a05dc0d741458a9a05142de4745855a163a20fc41f1691) (q (ReplayFast.packedGroup 6 0x306227818f0102246c4988b4910860304534484392a229f442149a195a62d1248dcb4f11a20c941438b4491e31f4c25b4285850a2b4c5a2487180be0e7242dc74f11ad19de4bf840309ea1c441fc464f8bca17a62f48276890b159c50d8a66811f01044c94029811e00a41ae828716890abe4a88a68850f2d3c56988de805302c40478b4f10b62d04364802915a20a1a014c23b045a2d0c42d80c3017e1b241ce802905162d22014c44f02722d24014853b169500a601481af009e12445a0895700c203d4478880e850f2d3c4858b4b0562193c142877310510a162de8936818320cc3c283250a91023e11d822d00522d0c42d80c3018202fc5a080b1015a02a411b823d04421b242d7865b1356023c32d8b4312c20d645a181390b5e1634242408f889e0bcc2c6846d136616bc17982af0ee6000448581ed169219244698b4b050a19dc29d829b050e268448d81831296023c507887093670e741458b489357196c2d783590b0112162f0846d0b5e2d2c5a482b10a76086c2608485147227f44fc895105360c2c4d3cbad06110ed61d089d10769268656880610f82073c43c82f310ed25565a48183058a0a1c188408f92162b444aa881112a2023a4c9c11d032b14840ca498f94fa29ba4c5c35d12160e72351c86900671e9c3514029805200cc1f8428988660a2242dc22d0476216c014803307e1216e25c83068eeb116422b844e89732d0c248853b1695023e4c48ad11216023c0ce85e1011a11e45a284b9141e216a047c08f09721f043ba49898132025c0ce49879692148418445bd8b5e1f045a744f39f8216ec7e141c99b8613ca0e3c1c7039207ea2a6c167168504ee2a6813b0b79260e08e865c92ff36343cc8d8e82e314940b8497d807e0d04186497b90fe3d9a0b8c521146a27fa0b5c17102d517ae2f584ae89c72d240c1803d09c501d6045835b00e925e62f985f892e70eec5bc83bc92e304840cc496f830222542da47ff8ffe100e2018b40876316cc1d8496d83fa0fca4b5c7f51d151bb646e86ec92d3022c1d949678f621ecc0c049658d2225624b1c7b7085a24d241ec65b056220f24b0c65b07111ba61e989710dd1257e13b8dd31bd125761d98bb5076924fe3ec88c28a0b26bc49f41458a0a05124adc39700d60e7a49fc67f127d09de3948276856f1ca415b44af8e5212ba141c7290505184e3948612842f1ca410b45ef8e5217ba1fac3ef07ea0eca38dcac90e35255e0c1830705260e724aac5bb0b5e152a4a9c5b901120eda374c6e9030525462928b488f7701fc29b87bb1689253e047808d0335200e40188070a711cce1cf839b05261cca4a6c5910b2a24724a5c2b109ce024425a49498b2a07aa37acb470bb61bd24a3cb3f007618fa4a2c3a10ee624ec4524879922e21e24a1c20f041606ba4a0c13d098124f602b805d076524ee1de8067076524de2d785bb0acd24d6203835508010c5e5a7890b062d24ce3568847107d1c1e6eb84f309fe1c1a498cad316891f4e26c84db03051bd65a387d316f61bd23cfcd770f3e35e242ecf471e9d0d1e26d885c83ef3a4c74a81f7068d1b6632386d890bb136442e47b9812212fa316c62d09610df65a582c506f910963dc87bb030110662128418925724ac2b6492f8f5a1dd2275c54309d629ba495c13f0ec22d0c29d84b4863314ec18c4929858a2d22493c35d0aa51c5623685970acd1a9e59f871517a21a9a0e7c1cf169d1ca66fb825b1be908161028d651ad91c8e755835d1d51150e2a18b4a82831c8c3948186825f04bc0a081808aaf11b42ab8566924b1a443b14923819202ec1ce42cb967e05fc05582ca8d8701f4071806d07390c662d883188d7f1afc3618180923b070c0df8b5892370dd4563491394e22fc45334911843614ec1588bbf096d241619986550b0d23fe6a885451b02360c3888d630961155657e855491fb2bdc3d68ad3158d05160a2818691f71b2c192899691f321a435685388d4321a435686a091ef09d443488f58d5a20fa38ccb4110ce1c642994715967e19ec38a846491b3115c22c87b6839f242c46c41c98392073c18348f3922e27444cb488d87422232478c3a113a20c1c2e248d995a218ba378c8690999184653e86f083cb2b640f2460d8c2218346e48dcb1b822e6c6da48d795a627da3f9c8d114d118be5a7854917f6152a316cb4119ca100c08442c1858218ba150c2c10c5909de13b82a084df09bc6c24205840a361a317c7f30c5d0eae3f98f5485770eac7748f02856f0af437b82090a7e0aea15ac2b50dee0adc73e485f856a39e23fac2b51ced0eae1d587f4857f3c1c15f47b7816a23622a1c54316851b2e3658b4084b72d1442f825b167d1b263648b408cd71edc3be88450cd522de06f88d68e8b00543a2474b913e22da1afc2e106be1d2a3a8c751168923be2168b4a839b17740e646658cca2d1a326c7b30cea19320bec2df02f9036e06e80da86cb116c1b248ed85b2115c40446c192321b02441cf6f1ee211ec441444d889a0d5c1478480847f08fc5a34767815a1d9a2cec41b0b39031605280c5096d1aa63548b48912f0a6c59c88968a8b18142a248eb899621a412148e986aa10b415883ba91cf26bc357899c91cb0d543b746298f5618a2471c8d1119e0602470caf50a95237e3da85488927215c24948dd9e0a0afa46dc1770063) (ReplayFast.packedGroup 6 0x18521bbc2170c290a8e1bb82a285230ddc148461d8f3a187251ec79d1d9120263ce8ec684df09bc4044205840a2022141cdef05051eee6c187ba824f049c59f496385a2258a4a2c9d112891afe35f8b46944f289c5a348a5914a2d1a274c4e9168d28ee4528b4692fb25f45a440ed967e00ec07d80ec87630ec45a748f991f22d0245bc0e1116d1c261e385b906aa10b404482b1077d07be3cc81ee8ceb1c245a344eb921a19d20f1c45303c507ae2e481ea870719c41c1435f92a213aa136c44706bd048e2f0812284d7013c135412f843a09b2088c111025d28b643f8788944733dc67a8a230e0121ce348887294571e9c41f4a298bc222ba48dcdd30bd11a5634a8b3e8d7327444ce46b58d6a1ae40c046eb8c661baa1fcc3f90bc5100e2fe848f080523fe4a884ea84330b3c2c7419b84320afa0ccc19b16da0662103c2070f75217647f87ba8e6f3a7c48d47098d5a21a445241698bba2172047c25102d2023a378c6cd11c5164e27f8dd2809301241de42d785ae1c8215bcef11d0e237474e82c10e6e0ada208c2b10e110d9e1de877707420d9a12ccb4b0a762d0a0f5c51f0b26104412c81ea8d7f1e9c35f86f0944f1aec452464d8d161932369c69f0da6061a512cae31435288e002814094371af40ce85e113ed286601f898683c7057c0f14a1180720c3a39bc91b0e6e230a02ac05501c913a643484e892ff06fc4bf49f987563d9a42ec42d05a22172497c7a9125d1eae7358b49169639fc1a185f0828b3d9c15f887e824f2d143d586b5028a049c2d649f59686359438882b293b735445a18d650e22276a4f9c251032927c65a3844f06a127be74389de87af1b2411e84cc879f3b8c77283cf07ae2d620cac041032927b607b84c493d73bc476188dd1dae0b0446282b693d337b414149e79ede1f4c7b848a58f4e211c2d140499276012445249e59b021eea4f1c95114dd1d1618d87448847108c46249e1860e0ef24b4c37312d119d633a87548e8b0bcc3a2817e93bf3a7448d49dd8082141a4edc4b107f11d563d5878683b33b8c772860107ae0f3c0ec42cd86760b322c1c75f146e1d5440e858293b3254423c49d787f236aa4eacb4119ca1f6c14e49cf87f217924e6c3550a130c1c23a43a7874e3dd424785088dd33b8c77283d90dd1272624789c78a120e9a4bbce751d0d1ba64bb86e8938717942f546ef9d3a246c76145ef8bde246a30ccb4b054a0cec19142779d9e37043838ded05061fd46de8dd30c323a2c6f48ea104ee1e74739861d1d0e1bba4dac87f1f5e26d223ac3bd07720a9423a49c19bd209da4dfc183058a0b324dec3f91b5636f2402c3bd127620124ddcb49007e0d0418749b7999e2cfc5a08ce50fb6179a4dacf671ef226ce2fe828486270c4c5a4458f8556163a384c93b058912be384891a86270c4c5b883108937126c25746eb8dd61fe2050cf6f01423dc24c1cec51dae0f8c776497f84ae065a497c76111a9078e0f1898291bf2b54497485d86d6103c058840090a30bfc4d148238d1a19323d0c3431cd117c62f685f08e7f1ea43d581808e5b2d3c56a88de8e5337244118dca8e47227c39f46a18f821a82282c4cb047d11de3ab847682a72b8c44881530a09049e093830083ff19fc57181fe8e1339fc5a58b491cd60d0c39646f786661602373c4c70509054e0a989fe88070f9c28484028c030f640c183d39dc60f4c77245ef9cfe2d2c73a8e870f41108e7718ee507b22144211453f8322061a123c247168d09362f785f0848f093412f824687071eac1c144f387c617e2201c377074e1c22161c601074d0af648089d111cd0ade27983ab05861b9c42e429f8e46100c4bf82b684131c8c201897f0e520af437b82090a7e0a7c77e478989e61e22377c72309e61bba3e5c97f08061f2a3fcc4f30ff1128e391897f08061ca425145f18e4617c210fc97f08061ca410f461d8e4618721d6c7230759077e20181de84e71c8c201897f0e5209ca2f7c40312fe17ba2f3c40312fe179a159c40312fe0aca27ac40309e9126e201897f09350a06201897f050107ce20181f28213100c08443f992fe0fe214ec97f08060a72305c97f0c15002e4bf800b1b3636ca2fbc72312fe100c39485f686ef13cc1bb43a789e60e9a48dc7231d6520264bf8d988f7725fc6cb479d8e463ad23a9ca65107d16fe5a785bf172e151a372c81d0dc90dd635d883e850b13cc301879c81431f4c0c8877e80531b24110823d046e00a405082851236234c5a088d1119e2d241ba8809089e063c4718325168a107434587530f7626ae02080e292372d3c2d783590b0121c62f089f8850b2d2c14280a1047a08ec5a482d30a2614b2421c359124d0a1611b80ad047a028411d8221045a02a45a58285089e2d2418d88088eeb29f43be8a68897325440cb4485860e1dda142c18f097201c45a184850f0a2d14142821b0eea2b4c19288548eeb26ac5a7448580e22d0c29d81b714d2299c4a881bf168a0a1410d8289141212144d58b45050a2d24020841d15a6215408f835d053616342c889490f8e0c22242cb4f15a61ed424244b987122d0a142c5bb0b5e120a060c8431691028605680a9044208ec32d8775169e030405680a90cb62d2c116823b1692010404f809b169210740508b4f1236242c48b87e3050a12e4183895510e221da48dc2871689)))) (q (q (ReplayFast.packedGroup 6 0xff40db804b1565019e0378067042500ae0db802b035d145628a8bf509992c5e5c581b0962b0f1c1cd4b1380822d22588c51313b91f865a789170fc1124e1ce807f09262d12587c07b0739204e03f8812961b1d5c56989fc961705fc3f6804d037509765a5842d04b92c2637d87a70d392c1e7bc8f6710fe23741f18ef096070d5c145839c94332d2c1d0843b16e60c8a2dfc46d15a616fa3dcc7b90969256e5a4834114311f163e28786860b2d3c3d68af70609253e03f839a91cf21ec5a442a7854e060a2c9c593168922fe56189c090731ed441c401380262d12405c90b11cd1b665a4833b054a10ec4cd8647101513de0fd877681730f0c15287728027004c5a540a3929e0c1a009cb430bb6004c48f89210171004e00985db0bb2028c5a0417595d614d40b286d90a120c1c194887702ea022c171415d8cc61cca05ccb4716821ed413a84e881472d1c3da86c7132e29942744013802627445a040139692057427b85750ab615942e385cf0bb62f1c5a082d30082144c1d08165168e1b1c0518013080a211440a897f0cb2070c03583cd10f6242c46f40a38172028c3b946d9837a2c0a0aec4f70bb62d1c3da85d9178e2cfc548815d123e248413a415d85362d1c3da8b4315221aec45f89b913522d2414c82d314ba29945698ac713fe12f40ae86d9168122fe5a387b515221aec53289988db319941d1801289ef13dc3238b4b0bb62d1c3da85750ab62f1c5a18535117e256c5a584f70db1256e59f89af1522256c5a48313058a1e0c3c288bd160b0c9447e48bf85a62d2236cc6d9117d13de5a085db09ee247c5a387b5124209d42744b03826606da27bc5db168e1ed42ec8b0313322c145818b4b09ee20da582cb3f14ca2a42581c5db168e1b1c5a04afd95a62b1a074c07b01d12bee265865e904b2b4c48b882495e321a43cd4aeb9686059429a88ba95cf2eb41974ae5969e16bc32d858495c305fc240c28b0636163a1dcc45f0901054e59f807d082e03cc07141278cfe26bc571890d02a6049a036cb3f083a01a2035c06b00be0ee2030c06d00c20ee24b6c8e312d9104e5a3825108252b760bf831b00631fb40184ab196860584558487b90f60e624a5c605168635946b6894a95b736a46e1870693572cfc12889aa95b3017c033839888ef2d1442b847686032cfc33f89af0601263e0f8898e8d731abc35c4ad7885a2b3e158893a95970b445a44ac9967e2d2402080690d652b1649b880495871ffc3028d6d13ca36ac14e859316892b0609a8199012e12da142c5fd050929de53e8a68948f070401d8a1a935b0acc53b47bf969e0c942a441d18f4e19820e5cd771af22d0c0e881ca87cb1f042a9439587320d741cc83950f7e0f944cc4971860e21d245dc1c100960ff241ec3070cc625c239ecf5d1079131e4d688ba82df144c0b74331898e1cf45238f76854f118c15384be814b0cc4052832c957f2afc5a04a2b90d228aa55fcb450d8e1a8a55ec6c70d451b46026817e86d31b442ea42e186d20b8255dc3ad0c3d2ade216836b08012ace0998182956324740db46e384be1b8a557c1490f792ab65a787b5062d1a26471868892832d3c3da8ad50a9123d62dc82b11281213642688f48673012c1a68338955705e42ef85008397072c0c1412d817604b2554c04b06612a9e53e89f68f3b135c2688b58825b028c25b411b823604b43ce46cd83060b140258338880302ac20784008c531b34314473d9eba0de439e494b8e22279245ec5af129519ee17d842f0cf622f2460c8c11edd2a9623689f69547189c0c04aa18b562d6207cc0f900c928b67628f4713063b5c4618ef311ba0a845164013874214d4009825c953f16ac1444a9d809e14c2009c04d009616bc1588013129610ec179894489bb144c26e47398a8a1ce43dd427f90d209fa386c5af0025132609a84c90e192a6e025834111112a5e21684008e931ed4422854e8b37367c6d487491689153e2cd8be30a9d2a4642386bb0b352a3e6e98282951b25445384a8b837a0122544c275125e0602543c6ad14752a1649788e314cd2a0e00d8019003a1c3a53fcea10c3913ce2f584ff168909ce13984f28bcf2d142f384ff0bd529ee0de88ae85c30b842c74a1180a203924f7cb4905aa284244ccda91131270e5a58e7f068627ba40bcdb513850a8e343881684fb0a8c13e4375908e0dd20a2c2a11dae18cc0a24a7789fe17a253ac283056929b64c182be94d7217c7454a6393a615523a4c5e30b2515b6445883a85731d242b6429185220ae213bcb4b1cfe0d0c13b49698b6625a2530c8991381297e67b814119e9296e5e2854683ff2d143d8884703fd033e0678b5894af04242584a559d422022527c36b149d1f465a381610fa127ae7458ea10c3a187c4f545b78dca16da0a2c7f91dda05147bc4a538f4e24ca528cb4b0a762d0a527c5af0b0127ae743880913be3b6c4f549c3968a367c27f89c2949b3d447b18f7b0bfa0f9c151827d138e123c7ba8f7706f2291e7a385fa948739a45214a459dba3bc2521c4b30e6e39fc2f64a4193a21b1c4ce4a3f9ef226ce7b783471ee1258657c8ac6920b0d94175817e907b0eac3c48f6706f23de431c89b28e67107439940138026003c41e46c38d862cfa3cec01700262412350c1e700262582309c84d0d410ad630982b4842f085c15a46158c26) (q (ReplayFast.packedGroup 6 0x19a40bf4047808e1e9c5a24047808e02dc08e80b50d5511f621689cc868b2d2c1688b1c82db16ec2ab40479682047411e823b046e08840b68b4f08a22f0c229844f167e2d24023811d02da2d3c2288453089e1b240858b44808f0d6414c859d08e621a42d085ab072a2d144238b430a8e21ec1cf807f083e10541a2891d008e1af21cac77d109905b611d811d00522cfc30984490d9208845a4852102da234c04f8881072a151c5a1416d9686088411d811d00522cfc3098b4b05621b2429d86730e2a088408e8029167e184c5a4847d02d91c56355818d1162294c5a24673969222042a383950d560094334878f083e266a04fc09f004e05fa2a3c5210f890e5602e805700a621ec38a8b4b0b7621da147c30710f504765a0811d168a1b24351411d846e0a3c5a1811c851f2d242908547051e2d2c46986c905a223cc167823b04420c6c227805d00ae014c59f888105322d143da8b430ce61ce41ca88770b761c523e2c6730e73198c183803f0d79151e11b823d169e0d642cb85468b132d3c11e82370b5e0d642c043038b2e0c0a147cb41047a08dc1478b4f0b2e1622147c28f16951ae623685970f891a5607a866f80fa038a147c28f167e195e5a4841d0082195a037c1c700dd169e28585350a01026648b86b8811b024c0468b34812302640488b3487132d24187804709ca169a1c1cb430382131208ec11d07110b865298b44851f0e0c11b828f0f6e047439c428f851e0b821c1c69504761b241108b490a420a644dd861307062d144238a2a870714844198b430ce62d0c29d87850f060c9414c866f0ffa0e0c45847fd91e6265c4cc83a10c8e0ac43ef895d0f86017c3fe438387062d12394c6710d811a565a082370d2a047439c469596aa1a5405a80b70e511ce61c48b428e532d242828b4a8d2b25043648b4502172cfc4d788470d2a28ac275810b0bd31e0c4b645e58f96367c2f287ff0e72166c5a287290bd12d565a7890b0e5a2d1250cc2ab143125065aa8b45169e242c4a04b55968202b40548b4916aa1b243518b4496ab2d2c047850496a713745a14b518996098c2c58b408cef35945a18b3f199e1f6c33b452d88aa14b239ec8dd11860b0439e4b4d9692144c169897c86f7165c1bd4b1580fa2c5201dc1830cb200ec283495b96920a644ad4b3d82ba065a12ac25504952cee1f4864707e5046e5a3877d02351ac6490891f0d612ce66cf85e30ffe276a59bc29306212bc633188ae8cab2d0c3318b348a0b19540bf82f3051b0a342c743038b5e0c0a061caf10a0a1e6a05fc0c3017e0e5a01bc0ad006e00c259acb43036e2dcc0dc4b339666233c5384b3389aa29ba598cb410d22274443486c70a711c9e393853f03951f3e3e087ce965f0ccc2c64b2d923e248419284d50fe52a7e2e98a9e913301fc3fe40d183c22d146cf8898819f03440674b2b82c22772174c2e900060f82296c5130a592ca62dd8af907512c1e5a28d9f0c9d14b6169852c8c9f36d427f864e95eb0d642a44ac395a61f12555c2db15551f9e00286588cf31b1c5a0419f968a19e43f34121837a04840cf4ab788da156c2b34aa194123d722a6c54d0a8622ea19ac443066905463ab8a7d02a11f0e3e181828ff33b0c76e8625069e18cc58387f8953712b40d748e195ea23845fb85529533230c1f18eec94b72d3c52d847294bf04fc09e880c87771ed44238692817b2d2c1528861017a0cae4b983bb075e21a419549ed808e2d22341c5a1154119be23685970f7d14de2d98474833304840de819884bb19bc3418536820b27b412e4019803e00641ae830710ed038608280e114be2d0221ac013086909be1378d77040a1fdc6a88b931af1271659f8b49083a27121f2cb4f077a16ec1f248a591622292037c06f1685074643481d0935b26b45a2496185a22ada47bc7c111ed0a061408ac28063004401848bf850222fa409c91712c11e363c68812917722ec5a148f5908a2d123a4c53b11e9046e3a48b46801f003c08d427f84fe2d02548ca91168d137616984dc951b144c5464a6395362d2a436c86d14c5293e5278b4e94a721a452949e38a26278a483c54315310ea65a783a90b011f165a78567181a152228ac515168d0dce1b981e9015201da1dcc9210f890b9e1b883b882c70b9c0b1454f8a9e2d1a411c90710451a8600786a087c30f8477148e191c22d3a593c01d0032072a592c023003e072a591cb470f6a211c2a74ae196920b445a548b3968605843d748a58f0a09d43c181fd11690efe15484b701920efa004c9d3152a0022413c8270d251fc65698b44805b0cdc016832c86a72d3c57b835284232cfc4c886cb15c22d1c5a287a7108e229445986df0ce21fc41084ae1967e0fdc05b80b516922c8c59288e3031e2b845a54b2396962d2459188e3031e1edc14582e0964b19c45a24b23968226443aa8b44964306b41744b1f963e2d2a38dcacd0e352c7e20882b1066d19ee33d8b3e963b0b14430cb4b06462dcc19b483790c215a221ccb4b11a613745a4416b9692144c020841d08720b4c4088837051605aa373cf751f5a1b9a58dc29b072d0f8677283d907c12c6638b852891b31ed456985668e9b05e42ef88d90e9927b61728b4a898b012c0d940f1898a27b4078846295672d0c0bc853504c601ba543ca87168d084e19d83110612234c4a88a6880df) (ReplayFast.packedGroup 6 0xa2170c67f0de507fe1ec83d30dd2196401f88af032e17844ec4149969e02445a18071043a026411e823b046e08b42d785570b7a117425284ad009e00940db82f3168221a43318366812308f411b809103fe1b240148b3f029202440388b410f8221a42c98997029616fc5a241ff969e11542ab4149968602442978099047608b43648b4110d22d2c082842d00962a741aa83af09220c1c2e2409181321b2411b823d03fe155c0a48b4110d21f04048835d168601c410e823b045a2d2c216853b07061244183875b11d20ebc195409183fe01c410e8b43046e08f404c85570fbe10340a4823b045a0d545a58b43085a14ec0488383100905263648237047a00a459f81ff0aae01c45a282e1029216fc5a042e1932e052c2df8b4083ff3e0404c8029167e01c4767823d047608b436481ff00522cfc03886c906de026411d822d168221a436482e116950dbe5a08409029216fc5a241ff969e117422d87b7168207fc4348a7d0efa1dd41ca87f3155d01c65a0809900e208ec11686c910d20dbc5a582e1968614ec1c18491060e239447484a7075e0b821b7c6c906de00a459f8409119e2d142dfc84711ee0ee633883b8881310244cb891f04ea294c5a245938ea6211c5a2436f81320dbc0148b3f00e23b3c11e823b045a1b245a7845508ba116c7c087b7168221a40ff8775118e0e520ffcb41167e39ac66787ff0c0a0814005894b1b5e183467286771b56072430a8b491df23ebc6b28b431aa21c444ea859305061fd45a58e7f0a760d0c1c184910c3618042df8e7313d63aec0ff857a8b7f2d0c3888d51167e1f6c6b28ccf1b3e26b22dec4a51535167604480188957071c262436f96822d0c03884ad045a08ec04c807106de2d3c5e28869005212942558b3f036e06bc1ac804f0cc60d9a2bdc1ed135e23440fe899c8a4f198c43b44a989d61124471436f86de28d451b8071047608b43648029167e2d0423384a5095a06bc027852688d32b44485857a86df01c411d822d08d2167457b8a2f094a12a42568a93152a1aac1b7459d88d216f4116823b00e22a5454986c915ee00a42568b3f0d56149c5a0871b0af6248448f827500522cfc2ce8b448b7b2bdc5174587860e0a4c166457b90522b1a2a9c90b0b0d11a62bd8553013208ec11686c9169604fc59a8b4303b61384027846915a62d122bdcb3f0051152e14d836c88d314c41d7875f10aa11a400c87e686df1b245a08b4b045a08ec0db8b43013202c459f836f10d214c41d7866310ed149e5a088690a4d0dbe2bd836f0a95154e03885bb0ad623645a2454b9682152c2a9871b105e149a038c0711685161e4d7899c896b234c1698a66824f16f449b407180e2049c11e82370b0e1b244cb8409123e09d425a4587969e0ea42d74557969e16bc1d444b5968a00a43ae8b3e86a702645a2823d0d92265c1ae87a7169208ec11b822d05ee16fc204891f106609d426e8a6714d2150c4a887c307060c1c284887700ae02240c186d906360ca4039c0730cb9049e03888cf01320f8c73f86dd0c0a08140058d9f1b5a18345a28b4b16920d0c7358ef91d9e011c11e8237096a20b43c1877d12962d4c52c827513b62b6c7c0859b0c2a0a0c30d87f5024e23444678b4506a62c141d485ae824f14440148b07167e049c5a08e730ce23aec4f583b91f5d12d65a08b4514a62cfc01442f7969e0bdc5dc83a880e301c45a4432b94be0b8654e81da80e301c40588b3f16821b2410889af13462434484827514a62d12038c2e1169608f416880b1013208ec11b822d04420d5434087b7149e101c1aa8b41167e10b415887c1096a1f0457b8557027e01c4578832a896b14ec09c84b50b76155e32a8587077a21ac40c8557129d1a061558680906716ec2d985668f8704cc0de8b3485c32d040588b3f0efa0b820c9c5e103251d765298b40830b04dc32e8185036d0c2e589895106162d220ddc04b038206ea276c03f0382065a247c8e1169d014e73f885f1d16185c3d283ad10123b6c312834f0c663bc446e887f1ece3de42fe83e70522271c2478f751ec63d3c4618eed00a63b5a1b6c87110b227fc4a8819285db25442898a6e83b71d745a14099969600a459f87c316821a44434823b045a1b244e8827f009e1e5404c81db016e1edc1768b48813313b441f836d01322d3c11e823703b616bc1d447fd908e067a3e2c8a904ea0dd23e1c7a71689050e434869102851e565a181390ebb14ec0d7430b934e0c2a3a0c8690e811b065a785b107510bb6176888e89db2d043c286c085731d7415c42af89da0aba39ccb4b058a14ec55487c28057150c015472986762cda360c9d1106220cc3c188ad112a1a34360838514810c2e4a88b1306151c5653c884f13722b342b446b9969639fc0fb861a83b72d143d381da8d57013c2a181ae8ce727fc5f589fa80a739cc02946139336302c4cc45ab8eae1e52109cb490526084a0edc1db167e02a4056805d0cb516765298b40823b0b1408e41db83b62d02224c783125d076e0ed86c913a21ca45298783088f1e1445641db816a02dc32d805c823b0a4c189405d95862d3a029c9c31d85011e08e8047169e1112023c0470d92111c054805d016a014c59f8b41122e27444ce81db10961ae2223c11d088e02dc35544479682011c48b811d0d922744479899d0c8e112408e88d3088e))) (q (q (ReplayFast.packedGroup 6 0x238c6b284ff1b3e36d40f487db1df215fc3cc8d5102c210e43888f8104e63d447b48639149a3d7429d876102da19c45a5853b15ee20342d782b114c61212344c13f043519c6026878a84232d1c45882108cab2d04345892116821abc3cc86df1689119629d823486332cfc23281130a5108465918b44802315dc5a4821103ce0c640088962863308440f381e902fe2d241b24211919e23445a086010f3215f42bf857704222d242078b41168a2d1c4678991132a158452c8275080a1e1c18c87dd05360a6446b4319924213ac44c8754855b0ab418c42119692234c1088407152d193e46788d1168e22c43008b408c2f05fc01c8adc8b0f2d1c3be85868c272c044b243df95a6296a1dbc659010f021c1db43db87be0f6c48e4601968e1ef427445c585b617642804593804a2a5a2c4c2d302f2169a2c3cb470d7622e2295c5df0ee111963ac84648a4728645a544cd8d92009426642e39cfe0b8a25ac7990afa1a5a0d7cb17035d12c673f8b4b085e186c3d087f485c7217c74587a4806b113c018c17f05c600d40184235969610b411a44ad86ba0f0c4b944a795b627a224bcb4302c21f0a17ac473178e0c7211dc08d14f507fe7718ee507b21804429800303fd08b62d983590a11049e3e18b42804b009429d8b42804b049c01280990476002411682b1074212441c1835713c1049e2d785bb09062d12013c01700222d3c22d82f4804b0264158800907422d0c29d8027168614ec04c82b100120e84093802502fe24f42dd85af11b22d12013cb4f0b5e24f4013845d0b11009e1d0817f004b009c0124127845a08ec04c8009168604e41588655024e0d741ac82871689049e1d083bd1262049a237cb2107c1094e12985cb0a462522234c4eb135e25b2217c6171cfe3a2a20bcce5021221744ed836688130d641e1877687bb367c56d43d393962c221cac7ff09610e4609e81da871b01f41ee841707390e262e1818281a32d1c6f080d113810dfe6b689e486df27a414180d11bbd0d9e5a28d9f0b36270432781e11bbd0d4e0fd8874864f2b4c41940bb83060c1c154839f01761032191c90f06d60fca00ec023003a161a18fc1e10fa10ae61b38b4084af2cfc2338390844307ec183825701ee251a0fccb4710d2168a0dcc53b0e1905d65a785af088a0dfa0b6c8e316962d240c7836502fd05ae44e888512dd052e6e08dd6805b00b44024149969e16bc1ac8584825f184c4ce891911c5047e5a7835915c9032e5a7835907190096012832c818f2d2c191832f0a8612d2048c42b078225ca004c009169501c6431883e801305243e0809115ee05b402381490122002457b812f167e02c45a080a9015a032c5a18071047a08ec11080c7078e052c50e8a0503f21b2414d8b49051605fc0c788e311f61e143e7811f11ea05aa08fc7f301821fc408f414b808e0524048800915ee04bc59f80b1044208f40388b43019602b40548b41018e0f1c5a4828b02fe063c0ba814b124209d434488e302d6299a0bac839168905b61ac8926818f21a43648af708d20a6c3e0817515ee087450e8a05101a1ddc0b68b490e6a21ec063836c82eb2d24145873502fe2b1c2b3818f02962484471827514ce10fc26e412f829202440388b4515ee20e40a585bf1681032e0a480cb15a62d12065cb410292024457b87c1158e0524038814b01962cfc2df8b44819705240488071047a1b2405680b10152032c5a589a10f822bdc563814b124205d457b87c10ace2d0c21f812e82eb09d44718a691336191c185412f89ba2d22065c09108922d1205ec79f0e4d002655f800880af070401f846e80132d0c038821d013208f411d822d16961f0c05e85b300122bac1ac8307076e015c04481831692144c26e82c5052627bc21f4009817a0d645a08091029201c405e817500122d0c5a580990b6608b411d87c3008e0874364822101960edc1d7808903720884364804700e22d0c0488149169608b411d87c3017a05d404c821d0b66032c1db8089072a0ebc0a58ab9156a248413a812f168605245a580bd008e01c404881750296248413a8b4904421b24116823b0f86026410e85b301960edc04483950c8e2604533854307060d4c0c1855f063d04be4cd88d311c60ae4097838311fe25f2097cb4b16920b145a0821d03060014149812f137e0c4c4558a39083a125c59f889708ce0db429c8b7110560e220dcc99d132e191c5a488d3058a0c4c14d82930516060c32c8383009600fc4be81b9115e25441af81370bc2286c418844f13f62b3429c842f167d0c7e149839e81970f1c5a18b4b0f862d0410e836f019610cc1838663078a0e0c02585430a560c9c18f8b4912fa00fc4f18523151a01944588b5901ee2cfc38e868b11f10dbe4b4836e872b2b44485855303da11a44ce8b49167e234c5058647058a01042a5831286df2d0c5a587c30caa04dc5a482c5063621820bacb43169602642d9822d04761f0c10e842d06d624ec1a28b48817b08b411d8b4316961f0c5a08091029201c410e80990d920e5429a8aeb168a1ed4569828711b220cc0a5835d144205d45a58b4305ca10b4430893b017a01245594175924216740c181751692144c13a88d506de1b621cacb450292024403887b515a60a1c46c8a1714420e543c2878306490e5653388d506df23443df432b837a20120a4c149167e) (ReplayFast.packedGroup 6 0x89e5a487cf12b60c1a083c7e70f622d0435d857b135e1bf438182e1044e041c4b6401786b2005c22884809063367c6d447b18f621e0c1ba482f93be1b22214c429129920ae339846d1635132626482a690272b4c409482989ca206620e807b072d205e53586dc901b39cc39b480982d6061a3ffc9d707f117b62dc85ec8ffb04f429d81ae8ff3242c46f47378d3e1cda3facd9f139d1fc675d87f88fcf21a45a047df80ea13923aac8dd0d3e1d523eec35906ba0a1a3e5c1670f951f3e14c8597073d1f2e0b08a908277045409d40a389da028a1cbc2990b2e0e5a3e2cb4302c2198c1f847c39bc200946ef47a392162b1a36eca550f461b723e0c9c3148516b66ef8b430e22081c4eb8b390dd10e661cf887507322cfc03f841f108e16b23dec50d03311c763c18a6887db234c1d083ed132d03ee38e80fb167d1eee5a5832f0a762d0a3dbc1c1009601922d0c5a10b2216123d2c14b1b422b6a344ce730d110b8642382e08a571ff45a2444b889614aa12ac5cb04a91e862368ad302911e7e73a84b28f0f165c59747759d8a17c473544bb896e2f1425d45d98bb2265a3b8c647080e267a394c72916911dae5a089d10d8e21a44924555952a15521efc46d07bd1a5e34b8b4e8ed33dbc5248f708b8b144c2e2475d8b5e2b3a3adcb4906862d2a0fbc1f716951d6639a861c8eab3bc476d87378dba1cd673f8e8689cb00dc0bf444196920cec272430f96921f1c18740f381e6110219bcb4b067a10ac19b472791161db2207c9b1081e0fca38dca0f11e11c3653e8b0c83e307c40da45458a8a1eec6b2839481f3196407c81828e0f096c40a8951144906be0d78b428dd31ba45a246f7939e246a379c9cf1aca295a374c4ff12bd01be0378b428dbf2d0467287db09e90f0e38889e480df0f1c1e1806e88fb1c444e7411d9692107408e43d1838206f423e40939622024c43243cb8cb20f2c1e8891c89fb13f454e467f8be228b2305cb450cfe2b8c23b4405968e1b1c202405b852a0b3202ac05b00a9042608487bb1aca295a139c27313ad129e30584a68cab19dc340860d02961952110c221167d077e31281de8dbb3a8c40446c99d4628f230ecea30c391aae7508a3c885f217c217469f90be3a32345c7f5085d1a263fa8e8c85073754141426f84de36ba005c26f001508161028dac8d0308146d74677840a002a2f1c7cb0bc518163e58daa8a8b1ffc2a245a78ffe1812084c1090a8906160c28b4282d705ac0c040e98f4e1f1201dc1610075005600a80e889030054240423b84762d0a295c2d30b4d141618d850485030a044d642e585ca14aa2fbc90b11bd12b648b84ac863f0c7c5a3459d922e1672181c8d9169d0a36167828c82bf0d64181403785aa00da00cc9170031045e0af811681d703ac59f441b89960ebc29942538836094a00ec2a50039166e54089b9106d15b6481856c801f05cc007457f8cee1ffc302820510ba15fc4ed85f70b3629d233bcabd168115de4e888951345085e0fd887683af377c6b2826f1b6a075c3ff8217129615da338c6711bc235941378ce50212252c2bf8daf042e27a46cf8ada8ce319c455e8b408ce3359413782070afe19c453a87ff13b6166a338c2071aca09bc2fb87ff13b508d65a582d10469129e30684a68cab27a410b44a7894e085a2bbc57713d1189608486048bef36bc6d581c88bdb04f4488414b9b6a13fc0a544e5852a1392234c78508d115fe0058daf0c19048629081208aef36bc6e087068a9f1ffc30282050016367c6d6860d0c2a252c56d435786ae1a021e7cb4703b321a454341d79b6a002c307860d09fe36846d640ab84da02aa0eac1d903aa075c1e740c5818a04b418444f384b609442a741178272045a159c2b309e515be20e8ad3072e0a6c14c88a6890b1b1c5a0429787860a5a238c8d50e9e28344fe443986b225c21b3cecf0fb10bd62d7847085c71bdc5a740e9967e02ac07440718f4e2104038428b8f4e21a434f42738e222d0a108cb4f06d623320b6c2f5002611542c6405f8e6e39fc2f6401180222cfc2bf856f0afa15844698b4900be24845a18b4502da107447e853b162a22f453180ba82db13ac5a0405f8f32017c5a388b109d22d0202fc011167e15dc2bf856f0afa158446981e91692017c59780371685017e5a4828b0afe15f4469858e80232d0c008857f0afa234c02f8b45119e16fc5a0405f968e07a40f38b49006e1a040bf4011890a333c3ff8605040a002c6728b410fb6252c6d7860d0caa08446cf8adb06de0ad45a281e109fe36d40f480111df215dc2bf856f0afa15843cc88d31686359433b88d106ce233c4718b491cd60b8c2578e7f096216fc1a1861d147a378440b87ab1d8a3b7431286711aa2058421c87111f0217dc77988dd0582017c48b876915f9017e767898304e6230c7a883ab1ed218e45268f5d0a761d8457b8a63101a132c2488b1f0742202c0b68307009a21dc43d83eb00be0b12338c3150ed604fc10d4485999e1ffc3028205001633945a0894b1b5e183432a82111b3e2b6c1b782b5168a07840088ef90ade15f43cc869117b63b3c5a1867711a20d9c46788e305c612bc25885bf0c3a28f46f08edb102e189432087ab11ba260c16088c30756121418a876b0d11121610881e100222d142be857711a62d0c46785bf1bc22d241a18e7f1cd6)) (q (ReplayFast.packedGroup 6 0x2b8c02787a709d621a432f80850516112434d88e306da0a6c49c888b125a0c2c0c08275133216f417284e8810b21a43638b4b0a7608d415880850372234c458864f099a236c482408583da0e843c78bad0f75014e5a5804f027a14ec3fe82b10996213428a878b036a043c3c188530cc607f41f68953058a0faa019cb4b167e00cc3638009104627440ab8b490082107402785b1027a14ec3fe84cb109a14540da810f0f06229413a88ad106a0d840b182d10dae196c39480850cb100ce4e8800912021b1c5718b49167e013c3d388690d2201040a7865f00a6274448088230d8e2b8c57f8b2915de00cc0f6899d11c622c44d289390e9e01c43f589f680a7050c37082fd030e2564448814d06d900260298b3f1692013c5a582ed0ed60022176cb410d8e0572029cb4100a600240928d7905da3e0408982d71aa20ff42a289d7169213fc2d38681029636d43b583591696100422486770c1e1e9c02786430d8e2c140e8803307160f7c77c83b709d110065a08053001211243218b050aad0ff66b2839485af29f416b42ed969210ca135c29b06a506be3da8449160a043c2744157804a19420a7cb490082107414c8657175a261a07acb0108921e9c59f804105162af44e881430d36061c00288a101ea254428985210b7a053a004cb41167e2d2402786c705da10a4176805309022cfc4e880090d8e04f402786c1094a06bc26585150f06043c44a884d07fa09a45a48b4b04d6192c21b8401115a265c3d98156885305745a544018d82117422d8ae106c210042148a5a85db2d2402986c7167e057c02085a70cee36d414584ff0f4e11244348abd0d36183c32f8d510a8a1a040a5847f157a21a43d38b3f0082274458086d310e600144508a1f01ea0bb44a8810f029d11fe1ac83df06da0a6c55e8d510a8a0d6459f8b49083a367c6d483df0d8e0744434805308921e9c27f84331f02013c5a5853b061608d42de8ef9160a0edc1c58514829f19cc44a814f0c2510ce19f8b4a80a7014c5a0433f88aa1372029c053169614ec001804f0d8e16bc1ac82b110d207443c583070ee61ddc3b140539682057c0298b4a856f213440a410788aa041a029cf47167e2d2420e8053167e2d2420e82b712a229f41858b13052603d215bcb4908fe0adc08787f2856f149c5a4847f13a21b1c29d804f0b5e0ac41ac85ab11a6233c1f5832d12ce10cc19f86c70a762cfc20e82b710d2074459884730cbe1e2c2ca859100820b14318866e80a716bc15886c700a6254453e830b16260a4c2e24053969211fc02785bd16921b1c59f815d0b4e35946b6871113ca1a04363835907be14ec2bf8db5029613fc3d38abd03a235443c585a71aca35b438889e5072a275c6de8a8f0cee1a043068b3f169201041b281b912c23be47c083590b5e3b3c29d885319ca014c46983ed0e3a29a419283b680a72d2459f83650372258477c83e30a763d7420e8ebb1cd63344531872901421c042f280528b8b0d6459f87a710d2074432f881109da065c1838183077a1ccc0a98433129916f608787f282bb0d64158853b0ffa02442658269109a0ff44a6815c81eb1b1c59f841d0f4e21a40e8865f032e196403e80e301ea2cc20abc9d10d8e1ff426588270cce21243c188b1025e1a344e281570a7116ae4cb871d1129149e0278b4905a2119223fc45509b9107e41b8dbc88230ff44a185268013002432843b7969614ec0b3878b0e2233446b283951cfe057c7a3835907c63b3c75d8b3f1f5e296c6cf85950b220fe454782b509620eb430f834f076e36d44e7891b14d61b7476d8ef111ba21fc3c488c306ce17bc2f58ddf105a2d04672847f1446126a1dbc2b10a7602442de40079082218c40d8006821b043c086883e85af21143be85aa856f1e9c569887884df39cc30d83ad12d61b7430f8edb056d041e0b285c480672cfc02088690f4e1b5c22e81d10cbe0bac16b865a8017041c5a587e70f4e0dd40878685076e06e46b286bb0066081c1378593029636d451d817b009e14ec3c584ff0f623d7420f8f470d26104422a8f8108b60d641f18ebb0b5e3b3c5a5853b0f16009473f8d650016081c137860d1df22d2473583431062185c30a861b1b7a07a41d68a8f0c3e25ac1a78a551db63bc446e887f10a60e842158433132e0c947d78a5b0dd625343368f6e88231f9c3d38375021e1a145a583b703721aec51d817b009e14ec3c587b116921a4c1ac82b10b5e009402783650c2e00341718325097a0e8420887ba90a72d2c1588411065d1a4e4298b48883f0d643d886bb02ea057c00884a1083e089a342c7b101d2225446784bd13a22d022dec39107fa070c34245938d76211c34986bb0fce211c02785a306ea05ec1c8446588ca2d2a250c32513310ede5a487e70f62164c02787a7144e0dd4087817b160a2d2c1c5c5af06b201e4129802506ca0ac430b800d05c612842de838b003a099c0e383b690a7238c5a5818d004a1bf61b2861680f301e435045938d761bf45a488470f4e1f9c2d1859316951bf645487a70d761f9c3d88375021e22b45a086fd1661213e1318251004a0784125462d8c5a275a1e9c9d30e060f4a02fc05f1d850f0e6b683c2909b05840b38514909704fc0d748378e22275a412c1650895164e2ee840706c20b442c9457b864a2b4c42a44818f6a2092170c4ff151d) (ReplayFast.packedGroup 6 0x14456e831b0e8a148c17c8ac882633aec1f18b410d8e2cfc12880251cfe0ac429d8f5d1d9e2d247358343008219c4175861b00da367c01b83ad1b52187c6de834f151e25ac52a8edb1de2237443f8f670c720b947d682851ef2279c4d9804b010a04c2172c1b912090a8e77c8e7f1eba35443fb85450d02052c59f871116961ed47c08ecf1bbe19544f484b11682339427484051aca21041ca89d714c229ac1518b4b029d0a8e7a3826d1d760f8c1d686dd0c3e3b6c1a78ef111ba21fc7b3863907c63aec6688db51d9e12bc3ec88c31e9e29347b185f91ef617cc2fe87ab07ce0a8c2f3426d8f061e1419287b515a62b1c5798ae90c9a22c44b68275134a0bfc445850313fe056453841eb86ba2bd2055c26d167e058c21682b10a7606e422281eb0b5e22f427380ab02fe23944ae84c300b208842e8815e85af2b4c3df42a38042038413e89b3074d0a4e25c8a1a846b39d44e1412184a2010409041f583ea2d22100c3bb072107d61008b41009e08d442387b50fce043402781f516922d2c29d82b1010a16fc46784bc84b3010459e42378a6e0f341e542018402013c5a48235969614ec11a420196822af45a086c703a20a4c4858b3f04b208044908b4101260d740278b4916961ed42798af709d22a1455b822f0a8608ec1c1823703650a4e47e82008427084c0c1425984021e0c3c2832511f908de183873284031ed45a08b3f0402247c490827509e60d74363804f10d20744274802915a6024c49b822f16920fc43e28041059207040de806d0c7e1a940c18005055205043bb87730a7108065a086c7167e013c3da8093169614ec43482590f6a2cfc5a086c710d2197c027820102ce2d2c29d878b0f060a1c11b8b4884b3197c1eb82930f6a2cfc3638b4b10d2197c158853b1692010404281ed083a234c396806907d615cc12c4293850e15cc17a8b49117a04fc46a823684b322f4162423796960ac429d86c7167e01040428259132e0634471420196960ac429d81ee83eb1ec419241ef8d8e19344588b49010a265a049c09316821b1c0e84093800e2d3c3da8093064e2b4c02787e1169614ec2a4835d0821024e5a58093056214ec216804f065a2b2a049c00716822d2c0f78b4f05621ed459f86c710d2197c0278287157a247c49082750b1613345a48b3f05a60104049806d06f907be003812916961c443f08ecf1df22d0427f8db51f5a169c7c08abd039e354475d854507c61a045a48e6b029615fc1a18d9f1b5236f45478e7f04de246c1fe89ce835f2d3c3da805c82532d3c57b8302821f10e414981ca80133aec1f18978800f2d2c0048007009e08043fe4007800e2d2207acfaf06ce230c1d582d68107367c24d40079696001c168804f08c9015636381f8800f2d044348b3f00822d2c0048799009e2af436381d10cbe001c28984dd05a6112c43288110106117c091812903ea107402a888703dd001e2d3800916822af46a8854505461e6459f88690d8e197c020810f1696001c20e8055035e1dac07a41af9f023be41f18abd082e15fc2178ebb075a3b3c30f8e7f14d61b7476d8ef111ba0b04020814f095e3d1c1b3887f11861e241b28faf035e079c11b8adc82870d6420e80410a421f3c541883c800f043c59f800702850b5e065878885471a041ee836e85173dbc7b888c10f9a292438f425d86b20c1c43b410f821e2d2208ac81f0545043e0048b3f16962d043638365083a01043cc88690cbe015414581151d7639fc004804f167e15fc5a583430c360eb45a086c70cd6105c6a885450b4e1a041ee836f14d61b74020841d0f3221a432f805503a20cfc7c0853b1eba043c3c1878b04b208d44098faf112a274459f86c716963be445684af029e09747a387f10ed61f32145c4e9099a079c56e4259969614ec59f841d0b5e0d640dc82b10636222419d82c50b8a0be436141938d2a2cfa08acb49169614ec027823500122d040278799167e21a4363865f09d62d2c29d80410b5e06e415880c7010a240452081ed0c8e234c47188b10c9e01543a78115125504961b284e4822b1d9c32d4033909229e4263400980122d2459f80331682001c0c94113823222ba003c6c70c86013c2248171095207f445a821d04b22d2c2548643089207f40b888b5043a15b4445800110d2049408982d70d8e1e9c32f84eb022a001c0e8804115c6013c477836b02d20b444b081f9065a05344c988490a8616cc1b6886d146228cc1e9885084b307b40428258832700cc5a48b410012013c5a581b90ed6031a0b8c4eb1511053642685150b4609d4452888b043a1c1c545886082872d2c3638041009e1e9c275886903a22af4254865f028607b44e589d30e06053442784e9114a08740428a50829b21a43d38ae305161a7434d86e51042206c44881710fd6064c50041438f4e1b1c434865f157a07442758b4b00822b8c1688169085a07e4274861904ea2294000888b113e258438389930cb222dc29f40c7969614ec11a86c7056202140f684eb11621e9c59f86c710d2197c0e88b4b0a7608d415884e9099a031c5a582b10a7616bc59f804111a60fac3b38a630f160cec1798388818f07b41d0878f175a031a042cb4b07422b9c3c740538cb61b5c400403396822cfc5a58b4900121b1c0198359010a055c2d98052810b1b1c59f8b4b029e2d24020841d0012))))) (q (q (q (ReplayFast.packedGroup 6 0x36f4547896b14fe187c3888d5119a215146b2839513ae36f40b08251047601040128faf0592367c35289cf1446339448d849b02b908066a887f7199e1514340814b16822cfc3ed801702262d2c33b84ff1b6a183c3888045042a359475d839513ae36f454782b5040235443fb85450d02052c33b84ff1b6a183c3888017168235941ca89d71b7a2a3c15a821507c63aec7a38113008a2d3c76785dd1df239ac34583ad0c3e0d3c151891b1b3e273a151ce6b008a0f8c75d8f471f5e3e04767880d1db63bc446e887f0f12230c25787d884032d24735868b075a080448d8d9f139d08067a38025046a3be41f18ecf0c3e0d3c6b287111aa20a8c6cf820085470f8c75d8f811d9e39d439b8edb1de223744e180f48403339424d40838e223544547862d1b79005e00b8b4b029d005e27f8db50e2235446678545167e35941ca89d71b7a2d2c5a08215002e01141008b490546246c1a18ef90fee1a040a586770c1e2a3c15a83e31d761f6c7c08ecf1cfe12c41d6861f14d6295476d8ef111ba0b0407a85ef19ca020a151c7111b3e273a100c0171696044c01282351691005e0228113168208545a7859706b21b1c0b08b4b004a172c1118b49002e0a642a3839f073221ec20a89ed13261af430b81c3037e0144100428590d2294c3d88468846b10b41688934842b2cfc529878510d21ec442386c70f4e13ac18081fd135e22c413a871713461c8c37286f90d3905c632081711db5084e76783e30c3d05c639a86c8822735443fb8ddf0a8a1954340814b13d239ac3458b4b16920d0c1098f471b6a1c447678d65072a275c5308e730d3e1d640898d511aca0e546ef84ff0e22277c25985eb1b3e273a089c6ab02263b6c31186410541044e6ef87111aa22d040ec85450f4e35941ca89d714c21fdc340814b13d239ac739869f167e21a4363865f109a2d240208b4b0686084c7a380451f5e2d3c7c08ecf0d563b6c320811316922d040ec87a7167e21a4363865f09d2010410980d509d62b8c0b888a511160db450941138fb20d6420e82bf10fe14ec15885af06ca1e244618ef9085a058c168876f15ae0b2c394866302261b3206ac0d501ae1e1435f42139682076459f8b4b029d08063418876836f253439940e190f6146c0fd4021850a00840708a3e82bb39cc7438ecf046a1b2476d867f0eb5055643487a700aa1b1c15b41459d9e3b0c320814481830944060411b82c209440a140899ede3dc446089b31492207c33e86870a1e1c7c2cc405381120f1c43b400f806e10741ac8505001e0dea022c053008a294c5a0404580a6211c3da8045104e1aec3e58b4b0f061e1409383250236144429d85b9040205541c18b4a82ab0134143825d0116196a08dc7830f0a2c12029c05316821b1c0e8405380a601143da8b5102aa2d2c59f8b4109e62b4c4198b49029e1074020815d02361e3401280e482bb057414383030b3a248415188e311a611c44a886b282bb2cfc5a48041083a2d042798b49024e055c12e80890425055e45d835f09d905565a580450b72014c59f8b410f6a1b1c5a88b4902aa2d040dc83650fbe13a20aac287060616740e887b50bda2b4c0f5813d0a7616e415884b7168213cc0dd871b0e1a2d240208989169201042dc813d0a761ff40db88bb0cb21424194811c80a72d243c187851696011459f8053160a059c3be8b410f6a14ec158813d0b72055c21683d10e12055459a86c715f5055e569851105621e143c18b410f6a1b1c19287bf03720d940ae81f5009a085432d83a1031a22c44cb40538f0a1e0c3f287f9169601142888157096a058c029828685db0b143db81828547299c5348a0304db152c1854157808a2d2c5a08511056217b43da8aad12161b1c0dc845b0ae615f40ab8b490cca07d410a83a103da1924467826d0c010856158853b065a25a436841f586360fb44b441b7832e06dc2a189e283bb0d1c32c8a2913f904c60f182f2808b011455e8b40808b1ed40228131168221a449987830f0a15ea098c045169604c43da81dd15a62d0443489330b7e1ec43c280010f7e06e42ee89631691077633a8b4082632d2c158853b008a07d43da86bb0f962b4c38a81eb126e2d0443489330cea16fc3d882b90f0a233c48f83c1078a12843df84bd10722d244d482530fd202141d7804b0e320c1c1b1849103ba1b8a055c0510c2d01163da80ab15ee1fe44218b3f169607d4098802502c209442248b05090a1e1446882150fe62d244a8841d008a09641c7830a826302ac3da8449160a1e142748b4081572cfc5a587b50a760ac4098842d015605841288ad306aa24dc56b8b4902ab01041a28989026a12da055cb4b026210b415881f50f6a0d545a080ab15a624dc47283b30cc60ebc56988690f6a13a420286c70f061e140b3825b108221242998531064a05544c68ac706c6140c538815913fa17844578b4881571ed45a58b41167e04c41aa80ab085a0ac427484050f061e140b3825b064a2a0c36a83e5060e04d44884131969635443fb85450d02052c27f8db503ea3e0477c82a3168221a40988b3f1696053a098cf4702621ed456989370d8e21a459f825102c20094158853b121619340e787a3169206e402080c7009a012c17982ed1162238c2eb813f100e12dc54e898907422b12176c2f3167e2d24020825102c207b420e87e901ca) (q (ReplayFast.packedGroup 6 0x1c3c0cc81270a32147c13082690416085a038cb3f03b22d02024cecf02e100ce5a485210882066402082ed058a1c3c06c86a8804b118c3a44021869203e200bc045169e0d645a0800b002e01145a78b4b0042073414286c710d21e9c32f8263004a07442d9808916821b1c5a5803309520052019cb49008a2d3c00b8b4b00162d0436381d10042213c2e981e1004a098c12a88690f4e197c0e684eb0b6600cc25481ed092e274c4e58049043a22940388a8514d2055c1d18a930fd611d437d8082811314440dc853b056204f422d81bb09762d2402084e50226170c0458183019221da041caed12ea0792024c973076624ec10783cb166900865a780830041005e0228b4f06b22d2c5a086c709d61e9c27488b1002a1e0c0fc825b03b22cfc06a81d1008a2d3c00585b3002e2d0436381d909d61e9c27482750f0603540fe88b103f2212412d8b3f0cca21a40228b4f001616cc5a58b49008201245a081d9167e2d2402084eb0f4e1b1c4348045169e002c2d98b4b085a2b840a6404987e6265c4d283a113a62b8c0a6888b116a0e8c10e836d03c607d200bc53b056204f445d84bb065603d200ac3a1085a07b2005cb4b002e0ac429d8045169e06e45a088690f4e1b1c33080150156197c02483590112031c0128b49008210741b280cf02262b7400581e906e601ec1b4895700960212063c0891df2011402483e31d7600545a580171aa21fdc3888faf1f023b3c6ef8d6503ae081c1ca868113ae052c53089e916920d0c7358e7f04dd02260228b4f01562d2c0448169169102265a58045169e005c2d7804906b21dbc3318ad707c63aec00a8b4110d21e9c363866101ca3d1c29d8f5d09fe36d46a887f70e223ebc7c08ecf1bbe35940eb82071b3e0e543408adb139e16b44f485eb085e39d41d687370c3e3b6c04485ef028902264d989e7022a012c3a1404996821b1c43487a70156197c0228b4f002e2d2c0dc80c7009200945a4804101f901265a080491df235443fb8045169e2d2c00b80e50a8a1a0401984eb002a1b1c7a382b10a7606e47ae87a709fe36d43888faf1f02377c274866501aa193c32a87831aca07f40f6839503de0e844e98b491cd6275c026827705e61d740444113826a262425d4049808a2d3c5a580ab009205a45a44049802e2d2c0228b4f06d616bc2168b410d8e21a43d380ab0cbe1984158853b09d203543c180f5038206f402488050f76068c25b40c78cea0a140b48b48815700545a0886901ca3d1c0228b4f002e16bc5a582b11eba35443fb867709fe36d430787111f5e3e047678b3f199e211c3ed86750a8a00946b28681072a052c4eb8dbd151e0ad40108ebb07c60d646cf819f139e246c21783ad0c3e02ac3888d510a8a35941ca89d71b7a273c48d83e31d9e08d456b8e6913663394739880d09363b6c521814481573be4005834f05720f1c4d98ce50dd6126c43f8e750ea9008659f8675004a0a1411a8b48802b2d045a58017008a2d3c0dc80ab018e00542e9822f008a2d3c1ac88690f4e1b1c33085af16960ac429d83830922097418383af077a1dcc54e842b036606dc5a44015818e0f8c75d80151df22d0400b8045169603947a38f5d1b6a35443fb87111f5e3e047678ddf03b233446b281d7040e0e5434089d7029629844f4842f075a187c1a78b491cd60d0c739880d19ca3b6c778873d11ba1f6443f89df1ece12cc31c80210bcd033e02082e5009a0b5439040c7802a2d0436388690f4e005c0228b4f169606e4055865f0cc216bc158853b09d60a1406780250ba6172c1178b490082031c026804b05e6170c0ae88d311c622c419b849111aa060c09f81130975057602080250d8e0ac429d81ed07421fa43b983cb0a0e042c24887388227134c558410b86360bc450840fd86ca0bac27240cf968213ac00a86c710d21e9c00b8045169e2d2c0dc80ab0cbe19842d782b10a7613a406a864f0f0607b407a81fd074207040de81ef009a068c1798805097500565a086c710d21e9c00b8045169e2d2c0dc80ab0cc216bc158853b085a0dac3b785c90bba0fa41ff85d107f60fd40b181d9075e0f1408587b90f16124409a865b009e2a7420d84bb002a10ec07e80ce82170ac429d822106720c1a07ac4eb15c60604445829300822d22055c8690f4e1b1c3308045169e16bc5a582b10a762cfc0418675004a174c11783590706124412e830705720ef4027842b03662d244a6836501560a3a072cb41008a039459f81750ce903960a78b4a81071b1c59f810b0bba19d200bc0e507c63aec0228b4f0402044c5a58b4902d23be42bf83431cd6057400b8f4709fe36d46a887f70e223e047678d65040e39fc41886810c3607246de83ad0106187c4b5834f14aa3b6c77888dd19ca03d46cf8a570dee12ba072c045169e08040898b4b169205a45a08025050a2d240208251083a0bac07280370726047a0aec113002e3d1c5a584ff1b6a35443fb8711008a3ebc5a78f811d9e177477c8b491cd60d0c2bf815d1d760f8c2a28e7f1b3e1a0430d8adb1b520eb46de861f151e0d3c4b58a551db63bc446e887f0f12230c3ec84af1236273c6b2839482bb08045a4857f16960d0c7358113008a2d3c2ee8ef9045e2d04128801702c21e9c27f8db51aa21fdc3888f811d9e0a145718e7f0a8a186c6b2823b0d020e540ff814b13ae) (ReplayFast.packedGroup 6 0x117c01a419f8d961db447587610f3505760ae8b4880af2d2420e805682e71d5c0038b4702f205cc3f6898f058e01ec504805680db01b41a341999e8e1c2a0cac76d1545064e5a3817303ce08fa0c0c8e30c2105f6236847682e3063403d8b331542015a0a9c6331d86038c5228152828b0d3c0a240218306012c010416b801a0b1c414414381ea050a0b3c71106fd059606a827c82c710741cb415d807a0d0418440458e2201120abc96b0c3e29541a785790c6623744da41559ef209f42fe80d482a7054c13e41458af205120a9c6ed01a905367a78106828b18cc46e80f512f6050e13e8f79027717f407241299dda0aea090c5fb1eed04761d58634822f0eac7b4410d90fe18d2083c87f1ed103fe76e8ef281fb3b6c31140f98cee183207acfad0c7503b67d6860281cb3eb416140e39f5e18ea06ccfaf0c0503567d782c2808f0c6c023405788f2015a064c5bb0e3501e603c8b4e818f058409040a58f5a204a051c3590b410266044829c812702242f14037859e0d5a006c00d006d022e40b8b4a81131514302407f888614bc04540718a761322022c1df13c900a61d68620800f2d2c0228007000a1e9c4098b4103b200a45a44045968221a45a586c7000a1a4427e81d100e2274429d800708161e2c0228b3101260fec1f783ff014a022203bc7d3097501b61c6879c80b323043b481d31105008e011811c8063196c156817e800f001400380311681001e003878302ce2d2402087a7000a016446988b10de2224c3478b4b00fe14ec20e872916822cc44e8886900e2064c54e80e30f161bfa02cc0070f0600143c28895168227443fd40078f4e001c2708374800f1e9c00281af00b218a45a089d10d8e13a402281ed1696013c00388e30a7608bc42588d480b301645a480410f4e00140d78b411662274436384e900e2011404c825300da013c003863f0ba608bc07f83f10cb225341ed83590e6501663d3816109d22d0202bc82b13f901165a086c704fd00c64e886bb10d2294c45487b1088d00a65a78365169e17741b0800513a21ab442387a70d2221a4014827f11522cc451587b106660434458857707be0e140b5813a8053058404c82dd0e42013c13f400b83ce045a002c00b008a2d040028869108a11545a787b504ca1ac434c4005969601dc02b80050016011422a8b4f0f6a00a422b84590062028c0bc8b4115a624dc34c835d060a21a404982b1018e19e4297807b06ba0944125805910ee1fa440780ed09220c1a063c07b04a200a433c852f02f208a4133825f0baa0da420d877301da1d941e28663060e10f456040a3801613ec02240778016011422a8b4f0f6a1a6448f89211682211c47b4057808a002c22a8b4f0f6a2d0459f8699123e16fa023c35709c90116022800b169213745a54045800a002c2ed8b4f008e01142888b4a808f011c55e8b40808f002c00285db008e16ec2414047801600142ed8b4f008a03245a4800b000a176c5a788ed1682144c11180570bbe08f411c8179026a04e40238b11008210740d1817d0fba22340bf82ef101601dc0634047968221a400580050bb62d3c3da813f022a2d2428981790446028c022813915a6177c11e8047167e211c5298b4b169223b428986790a5e05e415882d30c2e10343a98a5d0db20d6c04381dc8193086c5a540c780f6255a044c6cf0c7a060a023c0050016022400282390016176c094822f0f4e2d2c5a08869001614bc39d80c9000a011c0bc8383018d032600580050a1a05e406a80c90a0214d45a540c9800a1e843d3817501aa002c59f893703d62d2416c82df0f0e032206ac00b000a2cfc2ed8b4f050e247c2df8b4081930a1c48f85bf1681031e08b852f089a00c41ad85d500ee0ebc15383350b76297a055c33302bd022e2858aaa81132d242c48b4a80c70aa4256405591821da4119828a800b0224005800516922d0402a80628113002c00280131682018e3da88690b1603543c182d680ab0cfc5a54045802604a2002c0050f4e2d044228054800b2d3c0058165169201145a086c700c619d403888650bc2022400285cf0a5a2d2a002c00b02ca144c363807106b209642368041102213b4183841d10ca17840cb88690f4e16bc4a681530cb2255c00282a9081201fc3b987630b6d02263d384e909d62b8c52e860904e9018e005852f020e1b1c0b2804500e2050c0318b4a810704e426040718f4e21a432f406389d61b1c0058165008a1434020897f10d21e9c3de8535104a0b4c2e785c700e205542748a630cbe191c2778c070c8a070c27c8a6504ea065414d83d50bb216d419e87c70912125410e86830642018c1da407189d61e9c27480d50bd1011659f86751681002e0058abd1681005e01b85048017002c00b8045169e01c45a58161109e174c03a8359169200dc29d82b10f5e02444a6811e80e301145a780171692094c59f800b16962d040b0826306b216cc3d388690b2614ec1588a9f00de0ae200bcb410d8e07440418ef91aca35441ca85ad00e23d1c00b83e31d9e3aec2bf8e6b1bbe35443fb82070d021c446b2839513ae07244f4868b075a187c1a780451f5e3e044068edb1de2237443f8789118612bc3ec4083969601145a7800b0b660f44158813d0f26082c59a407180e22d2c0058b41008a2d3c00b86c706b2165c14b85b300a61e9c43481d10cbe))) (q (ReplayFast.packedGroup 6 0x283c1d780c2801f001c5a3803d04c6078437a8075001e1d5c00e8ad3154e0a6c5a58065003a003c0038b47007a07845a5875715a62a9c14d807504c62d2401b80470fda04dc32e8193005602342ad843880cb01444898b49047e234c20e80470ab61f8c32e808d0871015e5968ac6803b003c53e87570062001c5a3803d00ea078437a85b304c60d6417b831d03b2174c23688a713fa0a6c51c8b4b00ae00c40078a7d007a001c5a381e105ee2d2c3ab83590b660c7423689fd1472229c14d85d303b201d413185431692107401b801d008e1fb409b865d00de00ac046873080af244c02888d31692107400e80470fc604dc32e8b35011a071c398400f800e2d1c01e807503c21bd45a58057007a001c5a381e1169601d413183590a862d24007828d008e012c3f6807280af244c4698b49001e107414c87e2807b00c45a080db007a2bdc3d6805706b2001c5a38597052e2d2c5a481631032003c20e8299051a01f400d815d0fc61f3c3f684e30a2e147446983c1078a244c3718543153e06a202bc75714fa2c3458286c511a21e043138a7300ae1f5a01ec031000e2d1c5a580790bb600f43ab8a7d00ca00c40038b47169600f453e80790bb639fc6b28757084e3d1c2ee8ef91f020f8c75d81b71bc22d2473583430a9e186c1d6814908da05444fe8d9f14722a84102801d029602f44f4837f12d636a452a8a610c4212bc1a7815280cb2ccc5a4818d008e0524236855113fa28e429d82b1010500f60038b4700f2172c2e98b4b06b2165c5a48819001e107414c804b068200f40ae87cf0a2e071c1a980f700c901e62ab8007168e2d2c0f381e9008e2d22036c86f13a6155202bca070f2d01460bc898e80632d2c0dc8057035e001c5a3803108b615cc2278251048900c603c8057168200c44858007168e17745a484eb119615d42e585d30bb62d2c2d7821b027e1eb456a831511c62cec1f989af00a201b203ccb4b0b5e086c09f8031168213ac02b87ad15aa06bc0038b47062a238c03c8179047e06ac0828b490b122234453872703d901e60188b4109d62d2c2d7821b027e015c3d6831511c62b5403681af02bd0146006853b09ce0ac40dc85af0b4a130c078850501520dcc038803d01ce03ac127805108560eca036c8a71116184202bc007168e16bc0d7835900ae176c0ba803114fa2b8c3ab8609168213ac26a8007168e11e40c086110a7a2d240c787a9062a234c5a5813f14c60ac409281d30975015e0038b47004e01e42278251048900c60d78007168e01b422e845b089e00c42b98251048900c6036845d000e2d1c5a5805704c601d43a3803080af001c5a385af035e0d640ec8b4b0a7601b42228a7d0eae117422d844f0176127c0ab806d000e2d1c2d781af06b207645a582b10a76111453e875708ba116c227846d07be174c059800700da111422a8b4708ba116c3ab8b4b0b5e06bc1ac81d9093e0f7c2e9853b14fa071c0b681c7078a0f0429d8007168e0d6426784db0dc62c2c03d805682db0c1c02581f114d2234c0f140b390ea0a6c4fd84d709b6134405987ed00f6239a059c0af0f3a10842158b150fa602cc025832e82af27f445384d709b6134414d815707820c1c371804b153e071c0d8415790ea156412882448177001c5a381af06b201b4222845d08b6113c75d81b71bc2075c453829b1aca0f0c3408655029627a425883ad01762d2c29d82b10976001c0d7806d168e16bc1ac81d9026a115422d844514fa05b4453829b03a206ac133845d089e02bc7c08f471d763d7418381fb069a0cbc2168156817721d42ac80ba83c7298c5a441df88560ef20e8cb470a760d6411f8a9f03a2156443a41d98b96165423941d7800e2d1c0368455088a3dbc7a383e31d7606bc2d78f5d036e378423682111df235941e186810caa052c4f484b1075a39fc7c08d9f1b5229840458621069e18cc071827d01aa17f47bc897b11ba291476184ae82af39fc77c8f6f056214ec1f183c703f60c1c0fb834d065e0e947358ecf02ad074629d81c7098a0c1a0d4c35910ea12ac21c416d826a1dec3f681a911a60dcc49483ea828f099c14440bb968e0944122406d8b5e075c5a581b9043604fc3d6806d000e2d1c18a81d880db075c5a585110f5a16bc10d813f0a76139c0038b470f420d640d78b41017605e42ed843502da29f411f85950996099c12f81150eae27dc0368b0c8177075c5a587ad0b5e086c09f853b09ce22f41588007168e1e841ac8b4114fa0c5459686b703a217742e985cb0ab62c5405d804b028e02145a4414794fa29a43c08007168e1dec0dc875706b22d0447d87ef015e18440ef8aa7161a13440a341d194fa075c0038b470ef62d2c29d84e70b5e1e843ab8359035e057c2c6823f154e2c342ca826703a1077e24584c306a501b614d806c83b3238c5a4818d008d075e5a5853b09ce16bc0dc8007168e06bc1ac85810bb629f42e585d308621e843ab88a713fa0a6c0e888d30b1e2d242728a6303a70dcc3e941d189a206e453e8b41000e2d1c3bd8a69028e13540c681251691051e14d8359168e00040a3844f16921adc05784e503f62c3a00bc1e903ce005a087c359083a2c545938b25021d06be0038b4703d2079c0d7845b169613945a441b799ca18920d7c007168e07a40f38b4b008e2d220d1cf810bf906564718194806b) (q (ReplayFast.packedGroup 6 0x96458285250a3609ac42d4027801e001c5a381611696009c22f8461006a27c2013c001008e234c0038b470cae3d1c5a48b4b02d23be475d8de1036e3544672810904a20c7c32a8681029627a425883ad07c60d0c7358e7f12d62954310834f0042109c3888f811b3e0142007c359000e2d1c02388d3000209440b0805716922d2c020841d006e1ca40078ad30ab6096458a85250cb2009c0ce8a1b089e046414d80bf05d9003e75d8359000e2d1c02388d300ae176c5a48b4b068639ac2a78e7f0c360eb401080010cae109c01b8f47083a177477c8f810ba62e641f181b71aa23394084868102c21c446f080a300e6113c0a4846d1b3e2b6c4f4896b14aa18841a780510cba178408c800f13ee0a6c18987e3058a0c1c3974073800e2d1c2ed800116922d2c1a18e7f1cd6177477c8f811d7606dc6a88ce502121a046f0841304c6052c4f4896b14aa020a02bc007168e011c0108161169223445a5800d006e00ac120818f160a01ea023c359000e2d1c000825102c22d241298041008e2b4c02b8b47083a094c1ac825102c2176c2e9855b04b22c544a88a71004e150c0468b4a80af015c2be855f047e091c12c82670a3607ec1a9873300e5015e5a4805709ba2d2a02bc007168e00045a4804702362b4c010805701623be41f18ebb1cd6153c6f081b71aa23394084868104a20c7c0a589e90d160eb40528ecf0c3e13fc6da84271e8e1c447c08d6514ae275c530880d1ce615e415088dd021a367c4e785eb0f823b0c76b88c51e9e045c7bc84031eea181c2fc87ab0be501ce14d829280af0d645a3825102c20d442b0805704b1011e0238b49083a001c5a3800104a60d640b08e6b1d7606dc6a88ce502121a0412887111bc201cc2ed85dd0ba615647c08ef904b22c544a88a71169639fc2a18d650686295c4eb81c913d225ac52a808d010501ce0238073000e0d645a3800102c22d24128841d0082094c057841306a2099c0f381e90aba096428d81fb091a2b745a5408d845608ec1c1887d0351020e0038b4700022d2408d8f471d7639ac2a7861b075a0f8c310834f0042109c67287111aa2378420982631b3e0142039c007168e02a4056865a808f001c5a380a300022d2408d841d0082094c1ac816100e602a403d85db1732174c11580830b6616142368b4b008e04dc32e85e10232003c53889f70a860614558829b067a0c22041c007168e01cc03d85db1f0202c477c80011692008408d84271e8e39ac2a783e31d7606dc6a88ce502121a043888de1029627a434583ad1b3e36a4530880d0c420d3c5a583431cfe0142007c41d0082094c1ac825102c2254418584ed13ba25fc1c0838f129a1f1c007895680f7001c5a38b4906b202b45a5803705c616ba039c021000e2d1c0008b490236028c2138f471cd6153c129816107c63aec0db8d5119ca042434087111bc202bc209826304ce052c1a589e90d160eb403985db0bba3e0477c8d9f1b5229844068621069e39fc028c1091b5229847398e8713be3b0c522805111ba01e6462810d1e9e038c08b815480e72d240038b4704a209140f3802b169501be04a8270806b07a40f3803480cb132c54e405189fe36d42fa85f10de617aa010c007168e01442e585d306b2000412881610042156422e845b089e02bc5a58b49024a096403d80e08043001c5a38b4b0372008405481251691008602880210ab62d2c2d7821b000e2d1c5cc800104a2058412481a10f422d24595805792a2009a010c00700022d2c0dc8b4700a2172c2e98b99004202a40928b48804316bc5a380a30a76139c45e821b03720d641288161015e09240d08b49008210740238b2b06e601ec28d892300422d62028c007168e05845a48b4b001a0d940dc8031889e0902015cb4702c2011c01b800d01520902013c359168e058412882590a36010412980af0826099c1a981fb05361ccc50d401d883a07ec03d839d07360a6c5524001803a00c40008b41000e2d1c3ab8ae314fa2d2430488a7053613ac4648189004e05e42ed8b4b0a6a0b4c173833313e2144c2308500804f13ac06d8180803b001c5a38b4b003a05e42ed844b1691007601880db00022d0427588e30eae2b8c53e8611111628044898909140a16d2007c42b01e500060188007168e0d64007801d04c607842d986f500ea009c2b9823f02f605dc3f68653000226843ab8a7d00a227f43f98a07140610942eb8056804f001c1ac800f003a2d1c03a81e10b66098c0ec8b4b004e174c2ac8b49083a00340158161168d00ae0158b49038e1cca015cb35026e04cc0bf831b01361f8c21c4027800e00745a381e104c6058411f401d801e0d640188007168e036c00e855f169215bc03d8b4b001a10fc53e8b2d11f90076007835907c63aec0188007036e37845a38b4b1cfe00ac7a384270eae29f45a48e6b068605a420e854f0c363be41d6801d0bb615647c0810f1aca0dfc340814b13d225ac52a8621069e009c75d8a451d8612bc5308d9f1b51009e46e810d01c609f406a85fd1ef225ec22e8171024900765a48b4b000e2d1c20e800d005629f400780650aba001c5a3802708ba113c00e4065800e2d1c5a58b49001a0d6452d8b4703d2047a01ec541028d00762ac855d0eae00c45a08173003900ae0078007168e2d2c229845102d62d2200ec35907be196c4fe85d5142a) (ReplayFast.packedGroup 6 0x2d1c00e8b4a80072d2400b800f000e2d1c000825102c22d04020800304c607842d986f5039a0c7c12185d30b9615c405486cb03da0e844e88b4b0042065c0ce8525055e0204538854d09ca027c093809d128a148a001c007168e005c5a5800d000602a432d4003800e37840db80011aa2339408486550d02052c4f48b4716821c440b0800f002e36d40138037169600ec2ed85730006094401885d30b963b3c01981c503aa06f42c18a23096239fc2138f810ae2158c1a18ef91e8e104c0d381a51aca295c4eb8a6114d629fc30f834f002a1abc6688e6b095e179c73980490f5600d200ac04104a207b400a8085054a1964030806b083a03ba019cae30082065c0ce85250bc229c44fe8a088007005c01d85710ac6001c5a385cb0ba62d2c0068037001e05840208251168206e422d853b0562196c2278373015e104c00181c30cb20f2c0d0812d059a1dcc269827903da00cc20c842b0d5e031408583be80072d2c00080410a76001c5a3825102c20ac4089800d002e196c1b982c5168206e422d844f11d6104c0578037001e009c5718197033a0a4c29282af0bc2224444589fd083a1c14001853b009606ac03b4003836a0214197813f03da10ac357811101ce04543528123030e050409580030206040201dcb4b000e2d1c0068017007602a432d403b800e2d1c0b08b4b001a005c120845a806f001c5a381691695009e0038001168e058400b845308a227cc2358b4b168e113c209826704a2058402086bd0a42031c00684e500560dcc2e5803b07960a9402d4021838206f40e181bf046d005e0038b4700020084469801716960074013800f15c62d2400685cb0ba605845a084eb0bee238c0c7874f125e0bcc52c89f70536086422780af014600ce5a480410f8e0c3c189851b0831009e0078007168e000401088d3169600745718b49001a23444678b41037216bc29d821b14c6139c275873f027e238c3a788d514b227dc4fe829b0fa60dcc3a2401d969200340b0803306e60072010cb49000e2d1c00b85dd1682003c000816104a2008413182430d9607b44e88b9915c62d2c01381bd074207041164027815a098c020825102c2065c5288027030a0bca013c263008209440b08293166a0a6c09b8219089d008600b8021004e39ac2a78001084e003c5718f47000e2d1c2ee8ef90bb63e042e585d3036e354467281090d0209440b08711168237846da814b09fe17dc4f4868b006e26bc66880311d9e2d2c73f834312d629fc02381bd038a07542c1861f14460d3c04481f314c239cc257804911ba0434071827d01aa17f47bc81071e9e231476b87750fea17aa01bce6b0a9e001c6f081b70002354467281090d02052c4f4868b001e2d1c00b85dd0bb600842fb8b41004e16bc02084271e8e3be47c085d304a20584388832307e616144808d6514ae275c5308e730d3e1d64109834f169612bc02488dd021a038c13e80d50bfa3de44bd82b1006e25341c381de808f010449c829280632c040184037832e067429285e108f22a8453840359d8a237476b807880632744348856d033e07b2013cb491696001c5a3800102c2094400b85cb0ba6031c29089dd001a0074054837308261c9416283cb034e06941528295059a137c48e842b065d00860038b47002e003c2d780370aea2d245a581b90a7622f4052802101521b2c18d8034804300dc0038b470002005c2ee800f12162d0459d8b4907e626bc0108b4b0a2202943d6853b05ea04fc15884e700822b542ba85af04a20584209806911d600c4013811509a614940ee402180422d2a01bc5af000e2d1c00b85dd001e00045a08b4b037214ec17a84e7117a2d2400682f30b0a034c01b8c07135e011c05486cb0636265c00a89d1163d011e0038b4704a205840674037968e003417982b10a7616bc2ee83f3120200c405486cb063600d600a8b1e806301045a385dd0b96174c1288161015e104c0d081ab032e021428d81ed0dc61064357842b01ce03341de4027808209440b089dd102200ec0d381a1014d005e0038b47001e05845a08017169213ac46788d111c62d2c39f818f001a0bcc015828d0556086414d8ae30e9e27dc52c85af1255005e0038b4704a2003c0b08b411692010400b890b0bee103c2d78b4b02d200340dc82b10a76086c46583f30f7226bc01882f30a7616bc5a481e906660c6c58f8a63002a009c4aa4031847e09140d586cb010a265a015c031168d009e3658068804306e400685af04a20584541807106e6141200bc00700022d1c128816116920104007801715c62d2c0068021004e08fc0158bb905e600d4158853b02721a8404284c10bc2069451c84b913f900d60038b471692005c5a58021004e003401582f31772003c4878251048a1b2c57180410f920ac429d81390d4213042f08a3904da27f2015c0270b0216ba013cb49000e2d1c0f3802a8043001c5a48b4b037200aa00bcb49000e2d1c0008251011e2d2c00b800d048a02a4282401d811e1412007c007168e0004128816106b2011c469800f0042174c2e585591692195c5a58041083a09643948b150a4a146c32c819d0bc2020400e822b089e026c05f835300de0bb200ec41d06b22d1c05781fb003a123456e4021801e0d640038b47008e234c010800104a2058446880271692195c5a580110ad6157c1298247007a)))) (q (q (ReplayFast.packedGroup 6 0xacc73a821e811f08247a884a2811b3dec0d140899ef20362043cf790345020e7a88f6281033d3c303407f9cea1a7a03ecf81139101ee7c080e280f33e042ff4077875a03f203aca7f0c3d01ce53f862080e31874310406981120722032c9d70391018e4ef8ec480ab03a401740158bb60052028cb0100a1014e00b8d6509ea09cc5a1871107f101164dc8a790ad1010e09e853b0375006600c8b3e802b115400a402f800a2d0a013cb47000a2d0a011c005168500765a1853b0f1601942484003968a000c5a78af90905006631586da802f01145a1401585a605ba006ce7f0115000e0018b43000a2d12001cb45169e1eb418b83e3199e169c5a18d6502ce1a0407c8de11cd60ddc672802b167e2d043ed8273039227a43458ecf1eba3aec1d6861f001a3be40018d510e2222fc4068e7300c200541bc8019002a2d0c5a48299169e2b4c34b893703d6005c5a540199f02018c49f8d9f00862d2a00ac003001a3d1c77c8e6b1bc2333c2d38b431aca059c3408ce500562cfc5a087db04e607244f48ebb1aa21c4445f880d00c223747ae897b07c63b3c07c83770d160eb430f82c1095e24fc01180090f56367c15940039bc200340018b4300322d0c6f0800d00062d245a7801515a61a5c49b81eb002e2d2a00ccb4f15a629f434b8937165a0c545a5813f1221005e221852f05622d3403884bf0032121c56c40039df20f8c76785a7168635940b3868101f239ac1bb802b04e607244f4868b1d760eb430f8b4f1e8e2b4c53e869700060d3c0a888a70ace2c34490889709aa226c24c8b4b004e29bc2978003169e1a5c49084d5167e2b4c2cd81eb126e159c5a086af1df23aec7358ecf1eba2d241a182b1169a39fc4b58a5500c223744bd801714c22bcc257893f1e9e3d8c00e8f6f0142015426d8805032a0e844018314804f056c0ac8906802f0ac409e8053019100365a483e31d9e333c2d38b431aca059c34080f91bc239ac1bb8ce500562cfc5a087db04e607244f4868b1d760eb430f8b471eba005c6a880690e2222fc73987c1001a0de403f8f810f56009a006ce6b1bc2333c2d38b431aca059c3408ce500562cfc5a087db04e607244f48ebb1aa21c4445f880d00c20f8c76780f906ee1a2c1d6861f00d239cc3e08ec3008e0b0476b8f47001a2d0c1aa8b49080e2d1c16d85df0a261d3454b8b4a801b3e0400681290f5617ca00bcb4116922d0c0178b4700fe005a021cb4316920d0c2f689df1b6a12cc27f80350bd500be5a78b49002a2cfc42b840715a61a5c0398151002e2d2420382db0a26010c0178307035a261412b40178d2e264400b407395a607ac249406f9b6a13fc126406b9b3e126a034cb430e22359459f8b410fb633946a88de1199e367c15940619d9e0f8c2bc40359aca00d45a1405b86f20662004cecf001100ce158805b0065009e7628ecf101a15e453685f30bea0b04030400d9e9e045c0068007084e03d47ae802680c304a4030406391ba0b04030c9f9001901760448dbc80b7082c10683b280af2d3c569830480672d0c09e85b9006501463d3881d0ebe1d02024cd9f15b5011e76783e30335010613a8a52807f0de47a3403b8bea2a6201bc3e3148900d6015847c80670f4459a4031807e1eda015cccf0dbe2cfa011cf51004500767bc801c80473d7431b8f631ef603b413e833101c900867a88116801b04740a14007821a18dc2138f5c80072d3c48f85cc800300040018b4b000e2d3c2dc87ad0b3a1a5a003c001169e001c5698304800f001c5a381611696000c09e82630a7606ec00685b9056212dc3e9807500022d3c56982511692010420e836d05360c2c58689890306008c18d87950652018c317400d9696053a001c001169e000c5698304800700040e78b4b0a7600045a787ad000e2d1c12882b10006064403e83c716820084569805d0d2e24dc0f585c1010e1ddc3b98b490082003420e87911606262c4d5817f0536063c09c836d0f7e12dc3bf86431631009e7b1827d1ef604ea010cb4b029d000e5a582b11cfe3aec7ae8001169e1eb40038de100563d1c569805d090624dc01081f700623be45a48e6b004e19c446982d30d7233947c08017075a18946a881090d02052c4f4896b14aa000c7b78f7109b2001c6f087f70d02052c4f48d650a763d740008b4f0f5a2d1c0b087110cb2060c5a0804b070633940da84cb14ae04fc4eb811514c226cc045800280632d2c158842d068a2d22010c001169e1eb40158ad3126e120c5a582b10a7600840208b4880572d2c0a7402796921074020872900022d3c569853b000e2d1c128816100420b140c1830d0622149414d8015148d00860008b4f000e2d1c1288161003604d425b80c9012e26240608b0c803b043437340039d9e0f8c001401794ee1e045a78ad314ee1de43df401585360a643ab8ad3154d003e5a78917091d000e30f81448003001c5a3801716922d2c00680010152196a000c00f000e000400b8003002a2b8c5a38161168213ac471874f11a62d2400e85d30b96063c010892f14b227f43b08b4b11a2233c39f8b99001a09444758a0f0cb613c42ea4021968e2d2c006804104a2058422d853b0cb60ac42278a6306e6044c19b80af08260b140c1827b04f206ac25d401d8006001c5a3816116922d2c006800f002e2d0427588e3031e00ac22d401591a6) (q (ReplayFast.packedGroup 6 0x154c75d8e6b001a00b2017c017083d00b639580610dde237476b897b118a021c385803e804f2d140138a7d1696002c00185650ae62d0c10d813f0a7622f4158840d0aea00745a08b49167e1eb456983b9062a2cb447184bd074202140258ac4804f39fc6678b3f16821f6c67280170b4e1a045a5800b000615cc5a185110f4a36d46b28b4906860f8c767801d0d5e3be407c8f5d1aa21c4402e89b705060ad42588b451b3e016427f802f14d6126c6f0807512ee01bc417806300c2011c76b82c1118a27e431b802d11a62204013402d9eba2d245a58343199e2cfc5a087db19ca005c2d386810016000c2b98b430a221e9407c8db51aa201746b28711136e0a0c15a84b11d9e0f8c73f801d0d5e00e42b285750ba6172c158840d0a7622f402c8a6b00ea367c5a284ff093625dc4178061005e37840378063008e0b0477c8ed7118a27e431b816114c600b412e83a1075e154c735804f1d760152013c0090106023403c802704f90156043808f007f01e47ba807d04f900e659f8b41079e2d12018c083011a01e4148802780fa3dd401f8120803b2d240018b4b003a17740448b42803b2d0459f83cf1689006e1b285dd046a02dc055400b80162d2400d8b4b0006115426e8b4280172d0459f802700d60af475d8ef91aca00ac66787db19ca005c2d3868116861c4403280f900aa2d2c348805b13a21abc0b0801d168a2af46f089e9056a22a427f8b490a7600c400183650686002c3cc81e101a207a40f383331b3e36d421786fd063606241188035044a17ac0ed807f027e295418a802911c622543b88e6b0cd21e7c7a386ef069e025a005c05516822d2c00d805b168605845a28abd1692000c12982470122165c14c84450a42002c52d83a9058e16a42cf82d500720c3a048cb4b0036009c5a0869100b601545a189d1167e1abc0b0801d168a3d1c0358ef91aca00ac66787db19ca005c2d386810e22019407c8abd1bc227a415a84ff1b3e1ffc4af842f169214ec01882bd1d760d0c0388db5006a17ac03f8a5500520d3c00182531eba16bc01e804f0c6601ec14880d5010e25ec46e8a450dde39fc4bb4071968622cc0c587d080d72d0c5a5801b00b62d24044800280ab333c2d38b3f16821f6c67280170d02354403480f9168a2d0c3888d6501320b8415a8d9f050210bc5a48b4b0d5e14ec013869100b605844e8801d006213fc04882bd1d763be41a1800300aa07840f481e71b6a1bf403587c3044a01fc04a8a5500e21bbc01b88dd0582025c0ba8f4680ab000c1ac80030036296c2cb8f4701223be466785a7167e2d043ed8ce5002e1a046a8806901f22d145a187111aca026417082b51b3e0a042178b4916961abc29d80270d22016c0b089d1003a00c415e8ebb06860f7c02a8de1056601fc52a8029069e094c7ae85af007a013c319807b05220354043897b11ba2914377879f1cd5025e01b88dd16962d0c29d805b02c2009c5a089d11692000c129869100363d744bd863700f60a4406a8087153e013a048c0031692016c5a5801b168602261b281b912c501565a288a9168221a402a87a70ed614ac06e80d7119e1d44404405b967e2d041e78b44804f006c59f8b491696009c2c3800306ca2d0c0dc89631df20f8c767860b1d76367c66785a716821f6c67280170d022d140178de1094e01244f484ff00a6257c2178abb06863d740458db5006a17ac73f805a804f006c00180271b3e333c2d38b3f16821f6c67280170d022d245a58b45005e378425384ff1aa201a40498a8f12be10bc0448ef901963d1c1f18ecf06863d745a18d650e220acc03f8075069e022c6da8095105e018446e897b0c6e01ec14880d5011a1c2c4628ed700c639fc037408b8b5e2d0c01e853b05620d640f083b1116602444a64027804e2d12044c00306b216bc5a48b4b06ca006c11a808912c602dc22e82e28113009c5a2405b80fe29542bc88dd058225dc3778ed7118a27e431b807b00b60a4200dcb4100062cfc00d85db0cea2d12039c689105e39fc395401b8006026c2ee8b3f16821abc00d8e6b057a3aec4e886911cfe35940158b4b16863be42e585d316920d0c66785a70fb6339400b868101f2058438880650c2a186c5a28d9f09fe014c547896b14aa013c02c872b0dde00dc46e807280b3367c5a286e9050237843518d50809f2d0c29d8b3f16821abc7b78f710e26292c23385390a52132c4378867009e0e0c0d980a1037e0c644dc805880632d0c5a082e907c2037c1c18031099603ec29c401b813605d47a380030bba3be45a48b4b06863b3c1f18ccf0b4e2cfc5a087db19ca005c3408d9f15b603e40298b4509fe2a3c15a84b11cfe2d0c0028de112be29ac03a834f1eba02245a18711013605d47a380030bba3be45a48b4b06863b3c1f18ccf0b4e2cfc5a087db19ca005c3408d9f15b603e40298b4509fe2a3c15a84b11cfe00146f0895f14d601d41a78d651eba182c6a882b312ee20bc00d80630f55022675d808b00c2237404b88c51dae1bbc3958e6a80e73d741f1817500e63d1c160808880630f6423782c50061026e59f8b410cea2d1204bc9f90c6e01ec13e805b81aa021c02d808c803f012c042401b9dae025c07f801b003e23744f3808992f60434044808702c9025e76b80ff11ba25ec31b807b04fa0354043808d0e26108c38540958502) (ReplayFast.packedGroup 5 0x1abc5a38003003602ac158844502be05d424e80110bee2d0c29d804d010a266c3238226804f000c0168d6500562d0c388875714fa2cfc42b800b16821abc03680271d76333c2d38ce50fb6005c3408033009203e46f089e9056a109c7a38b4916960d0c1f18ecf09fe2d1c009808b1df236d46cf802f139e257c2f5842f00fe2aec52a834f00c22374086807b04fa0354043814d118a3b5c3778e7f12ed00b666785a719ca2cfc5a087db002e1a04019804901f237844f482b5096239fc6a88003084e3d1c5a48b4b06860f8c76784ff168e367c049895f14d601d40098ef9069e2d0c3888d6501160acc037897700c620bc01640138b5e0d9411a896303ce004a019cb4100062cfc1dc88fd123e00c46a88b4700062d0c0b085f716960d6427f8de11b3e001a018c0db0301001e73f8ebb16861c446678ce5167e2d043ed80170b4e1a046b2802b00ca27a445f8a6b0dba01845a483431cd61cac37780471d9e3b5c1f180f9056a12c455d8f470542000c15987ab0be604a40038009053e3be46da842d006500b60308ed7008e2314011c10d029a008a013c003167e26bc33d8478804701ec04380d504f9001e0108f47084e001c0114025880e191c0974023810e020401f401f88a20dc4146401d8b662d0c13181610e8e1114158813d00860094098806712a5006600180db167e26bc35a80191191004e2ee83f7016e02d432d858080172b7c022400396862d2c0058003003a004c5a4845509b90076005801d014a2d1200ecb43000616bc013803916960ac45a4836506863594015853b06b20f8c767801d1df2333c2d38b3f16821f6c67280170d0203e47ae8e7f168a13fc0118de1005a0e8405c801f010a1d740e58183009a279c03288bd0cb602ac4f489691e8e0ad42588db5005e367c4af803514d617ac03a8977069e20bc319806111ba25ec0438079052201f47ba870b118a3b5c03187aa805b009c0058003168a008c6f08b3f1682007427f8e7f168616bc01c8b4b007a2d241a18d65005614ec1f18ecf0d5e3be466785a70fb6339400b868101f23d742a98ebb1cd60ddc30d8abb006211142be8f47069e094c0b08711048e01944f4896b14aa018446e897b0c6e00b4158800306b216bc5a0847b09ee013a016c02d12be22fc4de8d5100e236d2018cb3f16820074357800b0aa63aec1f18ecf1cfe2d245a58343199e169c3ed8ce5002e1a0407c8027168a008c6f08e6b06ee186c55d84ff16863be47ae85111b3e36d43d28053006a27a44af85eb0e5600343d5805f00c2002401d804713f20b0431b8030804f002c01380a51689007e29d801e805b0f8c76786af1df2))) (q (q (ReplayFast.packedGroup 4 0xee400d4009968e001c0ba8d51167e2d043ed8ce51bc2333c5a18d650e2222fc5a380110bba378400185f7000e2d2c00c8b9909fe109c77c8b41167e1f6c6728ccf0b4e005c3408d5100d227a475d800d00c2237476780f9056a10bc03b82c107c62d241a18e7f12ee1bbc76b88c5023a2d0c3888d651cd61eac0048021010e01e400e827d1b6a01f47ba8d9f011d00665a187111aca354459f8b410fb633946678d9f0565001e5a380110bba3be41f18ecf199e169c6728b3f16821f6c00b868101f2000c27f8de116923d1c2138007003e002c5a58e7f1686359475d8343005639ac1bb861b15760d3c00c89e912d6295403088dd0046231476b86ef0e56257c6cf8052803f354459f8b410fb633946f08ccf1686359438888bf168200445a385dd1df23d1c7678b491bc213fc0038b4b06862cfc3ed8ce5199e169c00b86811aa201a407c89e9056a12c41f18e7f000639ac4b58075069e109c039872b00c22374086807b04fa0354043814d118a3b5c03187ab0bd6367c4fa40198b4e005c340871100c9001e5a38359167e2d0427f8de1000617dc1dc801b168635440b08b4b1b3e001a005cb3f10ae002c3ab8a7d000601b435789af15c613ac00c86a705f61f5200dc8fd123e00c2008cb4b004e2d045a48521003e165c14c8359167e) (ReplayFast.packedGroup 3 0x1c5a48b43168a00145a38b4b0029001e5a280070012002e59f88a9000611244718b41166201440208467122a1d2a004c007000a2d0a003cb410012002c0018b3f000e22a406d88e313a2003c3578b49006200941ac8915114620ec309829b0792080c0be839e8013001c0528009168e05d2004c007014a000c2138f47167e2d043ed8ce5199e169c00b86811aa201a407c8de113d20ad45a483e31686359438888bf085e2d2c1a1800916922d2c5a380070006003c05285dd0025002677c82bd1cd63aec4068029069e39fc39586ef006e2374011803b0f56367c15940078006015c5a3800702ea000c0048b3f1682)) (q (ReplayFast.packedGroup 1 0x12000c0011685000e002800700062d1400485db001d00260018009168a003c00240098012001c22a40099692001c5a584dd168500165a2800300ae) (ReplayFast.packedGroup 0 0x5a28001000a000c5a340058016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800500000804000000000000000008000a000000010200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800500000804000000000000000008000a000000010200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800500000804000000000000000008000a000000010200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 85, 87, 103, 174, 183, 204, 206, 219, 226, 229, 235, 250] 0x40008240800500000804000000000000000008000a000000010200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
