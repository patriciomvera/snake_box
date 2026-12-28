import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x63e)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xea15429815) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1131c7)) (.fork (leaf 0xea1b432845) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c4778d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x4f01e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2d44a835)) (.fork (leaf 0xb215c2a819) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3446788f)) (.fork (leaf 0xe21a433865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3545a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1021842c821) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2344580d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437869) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(finish h)⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1762d4598a3)) (.fork (leaf 0xb215c29847) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf21dc33857) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da374668c5)) (.fork (leaf 0xd219c23827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x18624c41803) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf61742d84b) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61b43584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844f899) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11018f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xda19426845)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1622bc48831)) (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1d432855) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12789e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ba1742681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x2022043e879) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b21e42c857) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023846f8d1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1be2844f81f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023045c8b1)) (.fork (leaf 0xd619431843) (leaf 0x123816))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf61d439853) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2b44682d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce19c23827) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x11e23445883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1541a815)) (.fork (leaf 0x1d62ec568ab) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822e45b899)) (.fork (leaf 0x1b616c2984b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e639c718a3)) (.fork (leaf 0x102a03) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023fc60881)) (.fork (leaf 0x1c62ac51883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1a432845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1622bc54831)) (.fork (leaf 0xea1642a845) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x107145) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1aa25449815) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f22e45a839)) (.fork (leaf 0xba1542681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x105139) (leaf 0x1d239c71867)) (.fork (leaf 0x2022043f87d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x16e2cc53897)) (.fork (leaf 0x1b21842c857) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x116a2b)) (.fork (leaf 0x1021e42c839) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x118a2f)) (.fork (leaf 0xce19431843) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2444788b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be3646b857)) (.fork (leaf 0x1021c428831) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x620bc1682b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e62d459893)) (.fork (leaf 0xee15c29817) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee1cc33857) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13225c4a889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19224444809) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1722dc5a899)) (.fork (leaf 0xf617c2d84b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1aa33462845)) (.fork (leaf 0xea1b432863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a224447889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61cc31833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa1742a815) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ea1d432835) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1a433847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc217c2d857) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c63867)) (.fork (leaf 0x12622c41803) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c634c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61dc39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2fc588af) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16a2cc52835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d638c5586b)) (.fork (leaf 0x15626c45883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x131832))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc5588b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742d81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021f43d85d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233448851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x85)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c678af)) (.fork (leaf 0x16625c49883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b23544c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822c4578a9)) (.fork (leaf 0x1aa15429815) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be36c4d85b)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1b432845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742a81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc3783f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21642b849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e43a839) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3446784f)) (.fork (leaf 0xd219c32849) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c32863) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c437831) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39867) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3346284d)) (.fork (leaf 0xee1bc33863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x114197) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239c728c9)) (.fork (leaf 0x13224444809) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61b43584b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4c821) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23bc758af)) (.fork (leaf 0x14224447889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622b454831)) (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xea1942a835) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xde1a433863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1762ac4d83b)) (.fork (leaf 0x10215d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ce38c63867)) (.fork (leaf 0x2022043c861) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1942682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1622a453889) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee2dc53837)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x18e31461883)) (.fork (leaf 0xe619431843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2c4578ab) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13623c45883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1de1bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10817b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023c460881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13625449883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134838))) (.fork (.fork (leaf 0x109153) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822c457831)) (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d432855) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x2022043f861) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635469853)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b21642b849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21a433829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10f19b) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023045e8b9)) (.fork (leaf 0x1c619c32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c63857)) (.fork (leaf 0xf61dc3a873) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2b44682d) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc2b837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1bc33827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722644b889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1822fc5b89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19226444809) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3746a895)) (.fork (leaf 0xde1ac2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc214427849) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d639c718a3)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc778df)) (.fork (leaf 0x1c629c51883) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ce324638c3)) (.fork (leaf 0xca18c22825) (leaf 0x12581a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16228448889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1d42a815) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21dc39857) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2d81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee39c63867)) (.fork (leaf 0x18622c41803) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1d22c454889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf61742d853) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619c31823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xb215c2a849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e43b869) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c6384f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842e859) (leaf 0xce595242))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2444688b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x105603262))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda19416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f22e45b839)) (.fork (leaf 0xba16c2a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea39471865)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1101d1)) (.fork (leaf 0xe21b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x87)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xd219422825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x114a27)) (.fork (leaf 0x16626c49883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1101d9)) (.fork (leaf 0xf21d439835) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1622bc56831)) (.fork (leaf 0x1aa1d42a853) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be36c6985b)) (.fork (leaf 0xfa1d439835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1151c7)) (.fork (leaf 0xda19422825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4768d1)) (.fork (leaf 0x16a2644a893) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5b036)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x16a2944a835)) (.fork (leaf 0x1b21642b855) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a859) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be3446784f)) (.fork (leaf 0xf21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021c437851) (leaf 0x106605262))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1762d459893)) (.fork (leaf 0xb215c29817) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3346288d)) (.fork (leaf 0x1ce1a433827) (leaf 0x128820))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x110197) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x18628c41803) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x19222424809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b61742d84b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844f899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ca354628c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12223c46889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc29833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea1942a845)) (.fork (leaf 0x15e29c4782f) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c457831)) (.fork (leaf 0x1aa1642a815) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d432835) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d234464889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1762cc4d83b)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee39c71867)) (.fork (leaf 0x2022043e861) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1161a7) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642b819) (leaf 0x11a804))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3585b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619431823) (leaf 0x123896))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xae15429813) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc558a7) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee19c2b837) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722644a889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13623445883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea35462855)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822e45b839)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x104a07) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1a432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x12e25449883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xb215c2a853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822c457891)) (.fork (leaf 0xb215422815) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xea1cc2a835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x2022043f879) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21642b849) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1181df)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21a433849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023045f8b1)) (.fork (leaf 0xce19431823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15e2444788b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1328b4))) (.fork (.fork (leaf 0x107151) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2b45282d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae17c2b847) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce19c31827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15226444809) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba35462895)) (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844f821) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19e324638c3)) (.fork (leaf 0xda19431845) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1de3ac738af)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1aa15422815) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1a433827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc217c2d84f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de39c53867)) (.fork (leaf 0x14622c41803) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2984b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61dc39833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21642b855) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x106a0b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be344678c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10aa13) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10716f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1722dc4c839)) (.fork (leaf 0xfa1742d855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da39471865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xe21b435865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca1d434865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a625c49883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf21d439865) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1b235c2c857)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e22c4578a9)) (.fork (leaf 0xea1742c855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b634c4d85b)) (.fork (leaf 0xea1cc32835) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742681d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1d239c718a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x79072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722dc598a7)) (.fork (leaf 0xc21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1021e434839) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be33c6388f)) (.fork (leaf 0xd219c32829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c32863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x10f18d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c434851) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2b45582d) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc39857) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3746688d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x117197) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe17c2d857) (leaf 0x120810))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c728a9)) (.fork (leaf 0x15224444809) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3646a855)) (.fork (leaf 0xde1ac3384f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x15e2b45588b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b617c2d853) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61b43582b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ca354668c5)) (.fork (leaf 0xe61ac31823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1622b448831)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da374688cd)) (.fork (leaf 0xee1bc34867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x10915d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ce38c53867)) (.fork (leaf 0x20220430841) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b42682d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12620c09803)) (.fork (leaf 0x1722a453889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x102159) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c631c61883)) (.fork (leaf 0xe619431823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfe17c2b81f) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15623c45883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1722dc54839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e63ac71863)) (.fork (leaf 0x10a17b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1a432845) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13625c49883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba15429845) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e22c457891)) (.fork (leaf 0xea1642a815) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x720d419815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21d432835) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12781e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16e2644b893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1762cc5589b)) (.fork (leaf 0xfa1742681d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x2022043f841) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2bc53827) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf21642b819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21a433849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2844f89b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023045e8b1)) (.fork (leaf 0xe61ac32863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10613f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2f45682d) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc33857) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde19c23827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22644b889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c64869)) (.fork (leaf 0x1922a444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf616c2984b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718c3)) (.fork (leaf 0x10117b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec35863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1662ac51883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1b434865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a228448889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c23646a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3446684d)) (.fork (leaf 0xee1a433827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x14624c41803) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e636c69893)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1322240c809)) (.fork (leaf 0x1d22e454889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b61742d853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61b435863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc31853) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429813) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc5582f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2e45a835)) (.fork (leaf 0xf21642b855) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e43b839) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1021842c851) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c43786d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe214426849) (leaf 0x15a29416825)) (.fork (leaf 0x1d62bc5588b) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822e45a8a9)) (.fork (leaf 0xba16c2681d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x4e01c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1ca1a432845) (leaf 0x12689c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4778e9)) (.fork (leaf 0x1a62cc49883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc56891) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x245c4ab43ed96a22e4a1f5c83310620a2a1f4cb8310c230b442c43e392c625945c943df968a2d3c5c943dd8a1a2f8c28743db8a722fa429d43d9932a28c450843d1933a0a2a1e5cad70f520f265788abe878f20bc5c343c5857e0aa21e1c5090a22025c2a2829c873f0d241cf43c197062d5c42b43bf83d60aa21dec441087a0a721ddc1d303ca1fba1dccb2b15be2da21dbc87f07610ed65bf809101a90ec64b38961053d0ebe5148a3317250e8e4f183a2874f286c50a8b92874b08d44dd83a393ce0a7a1cfc34304ed0e763868b7f01ae0e6e07e80ff053908d64db823513750e665bf848901120342194c97f06510e5e1d183a905390e567f8900085e30bc472a438f85e2394a1c6c2f11ca10e2e1788e4e870b0bc472642d785ae35ba1c0c2d71ad90dfe16b8d6a86fb0b5c6b4437985ae359a16ec2dd1ac10dae16e8d5e86d30b746ae436785ba356a1b2c2dd1ab10b8e1718d4286c30b8c6a0435f85c634fa1aec2e31a790d6e1718d3a86130c2467443598612339a19fc30919c90ce61848ce285cb0b9466542eb85d632ea19ac2eb19710bb61768cac85c30bb465542db993a0b6c1708c8e86670b6c645433196fa23fa197cb7d0f210cb65bc86c4815b2dec056432b9702029c25980f0865328c450443278fee304c3fa43258e8a225a191c3e504ed0c76157870713161c02188c0f317010bc672480011c950ba64b88975172500a65c080f1005203d2173ca7314ea0a2a055c71f01562e0a171cd37056634e216ecd551aae05363c7814d17050b666a28bbf1a8d05f66b8817d1ae50b5e6b182c11ac9002e676800b05fa0c2468f82d719b633a467c800b1a4233fc68442d79a22343c6688bb719a5002e188831d061233ac17e8cdd05e2333c1758cc105d20b6416e82e305ce0b5c0058fff1ffa3142005c00b18bd0b5e16b8c6c85cf0b9c63b42e385c6321216ec2dd19290b6616c8ca485d30ba4659431d99da33f2188ccff1a190b6e16d8c79054e31ea16dc2db18f90c2666f82bb19c10bf617282f119990b9617e830905ca0b8416d8c9f194232646468c8f191231f40b18c7a86130bb465742fd85d632f2178c2f105da0ba465842f185d632fa176cca7000632a2175ccb5055e32da174c2d905ca328a16cc2dd05b2324a16ec2e305ba320a171c2e705c631d2173c2e705d23ff47fd8c4e85d3002c62e42e785ae31aa172c2d905c2324216cc2dd05b2320216ec2e305ba31ca171c2e305ca3fec7fc8c4c85cb002c62d42e385ae31a2170c2d905b631fa16cc2dd05b231c216ec2dd05c23fe47fb8c4a85c3002c62c42dd85ae319a16dc2d918de0b6c16e8ff51fe6311a16ec00b18a90b6e16b8c6285b30b6416d8ff71fea312216dc00b18ad0b6663282d796f63182005cb7718a500260048c0d00150b560048c0b00150b4e0048c0900150b2e0048c0700150b260048bfd0015001e0048bdf001500160028ba3000d0b060028ba1000d0aee0028b9f000d000e0028b9d000d00060008b9b00050ace0008b9900050abe0008b9700050a9e0008b9500050a7e5be8b79171d0a765bd8b7717190a2e5bc8b7d171509de5bb8b7b171109ce0058b71001109865b6800a84a72dac005425196c2002a125cb030015090e580800a84832944005423f949e002a11ec911000d08d64868006845b241c003422591ae000a111c8cf00150886466800a843b232c005421b8f3a001a106c79b000d082e3cc800684131e5c00342078f2a001a101c771000507f63b7800283f71ce400341f78e6e001a0f8c735000d07b6398800683971cbc00341c98e5a001a0e3c72b000d0716394800683871bf400141c18df6000a0dec6f9000506ee37b800283731bd400141b78de6000a0d9c6f1000d06b6377800683571bb4003419b8dd6001a0cbc6e9000d0656372800683071ae400141678d6a000a0b2c6b30005058e358800282c3001c357800482bf001c356800482bb001c355800482b7001c354800482b3001c353800482af001c352800482ab000c351800082a7000c350800082a3000c34f8000829f000c34e8000828b000c34d8000827f000c34c800082770024346800a824f1a1400441218d02002208fc67d001104763208008823718fc00441198c7a002208bc5c5001103b62e0800881d716fc00440e989820022073c4bd0011039619a800481c70ccc00240e18662001206ec32f0009036e1968004819b0cac00240c9864e0012063c32500090316191800481870bac00040c185ca000205fc2e3000102f6170800081770b7400440b985b6002205bc2d7001102ce0b380048163059400240af82c6001204bc161000902560af8004810b0574002407d82b6001203dc159000901e60ab800480ef05540024073823e0002038c0c9000901be063800480db0314002406b81860012034c0c10009019e05f800480cb02f4002406381760012030c0b90009017e05b800480bb01f4000405b80ee000202cc0730009015e038800480ab01bc002404b80d60012020c069000900ae03280048053018c002402780c20012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3e72165c2cb1f6114fe29f8fa50b0a3e6a29fc2cb1f5d0e3e1c785871e850e3e2128f4e871b0e342c38f40871b10947a6438b87160e342bd8e72871b162c740438b9d063a321bfc37f071615ec738438b8b1639fa1bfce831d150df61be837f0af639ba1bfc58b1cf90df67418e8886d30da41be857b1cd90df62c58e7a86d33a0c74342f185e20da42eb8e3886d3163c7234367871e0d9c2eb8e3686cf163c722435d871a0d742eb8e3486bb163c721433987160ce42eb8e328673163c7204335866a0dfc1768d4d06d10cd60be8d7886670ccc1be836706ba352a199c17d1aed0b8619c85730afa0cd417083330b21136601f8b7e8973291425c8b8089af27944f084d707450cc64fb84d8865f05345508321065e14fc198459d8c321672318c137046117467848f0b0a2a1742316c17b054118ae15787050e01048e15984cb025a048a050c2af014201fa01dc03b0a2518a615780a500fd13e615784f889ab151c26a4181856606040a38122801300245b742cd857a0b32313cb8714c9189640481db1a4a348c3b285d9021e2dfa311c43317d210d22b0c2af01460f4c0fa85608c3f018403784308c3b10dc5da843081c7282c60c8a10819b0334071850c82d30b042a38141039a04cc0b440ab815603da065c2bb0195186e42f8b828c17216c5c1460990ba2e0a169c2d316c9181e16a867a81ab03545bf460585761cea056c0a901590bbe00082ee85930b2452946038566048a261c2c909851806157807e81af035c5bf40d181a22dfa069c0d316fd00b6153802c866f001419b45ff858205a203ac00300e9096e12d8b8284bb09745c1425984b22e0a16fc00705bd097e12f8b828bfb0b545b445fb80122dba2fccb1d170d03c60788b808bef0abc38045f58eba2e022f9c7571701153e3ac8b808a971d6c5c0435f8a96153c5c8433f9706219c1f442ed86be0cfc6968d2f1a4a348c67f8b7f020a343c68a8d0319da0bb219fc33f19fe340c67682ec8be307ac1a9c2b905550d361a6835304ed17be6d188031b49107e1e683bd083d17b6269827681eb03d45c045eb854e1b5c35d45e996fe040c06945918b22326a25ac4b51f89179e25a8fc2867f0cfc68d457d8afa331a2b9c57319a917961178bc10465178e2d7859f17210eae75c83ab1d7517866fa886d1bed177e78489e91e1517766fa88731bed176e014829c8bb320440f1829f000a0a722ebce2f057a38b22eace031c0a37d46fb8de917ba37822e9ceb912d23aea2e8c9ef1725173e42b8b828b9b03445bf45cb863e14f2246c47d091a17261e88a0a8aa30ec42a8829e8b8f2cac5938b928b8b2e1c1f68b93164e2c722e1c3030c2a14222e0c9e513c22e4a2dfc2ff0a8a14322dac70d0b5b2dfc06b8ba501a9168e5c180a70c66095a2cec9831639166635f892e858b1eb43d9828a857b0af41628b83118a2e022cbc78d0fd914163e187c505150bf62d9850485cb0a9c35d42e38f7e1edc14542dd9316261c14540f997020c445da80f885b310fc21d8b9085af283461b8a0880170b642cb82d705ba0bac6a982e3001633b41728cf519fe341a005ccff05fa342468e800b1a69165e0be8d7c85b3363c6c6859705b235fa2cbc2eb1a9e0dac1c0836182fa35ea175c3610b2e0cfc68e82eb05fa342a2cbcd33067e34646878d111a6234945dd8d22867f0bac67f8d0685db0b6c67842eb85b60b9467b42db867e165c2cc82eb05da164416d45998afa33222cbc57319ad164664b86dd1931163e71d80071c79162e73a80051ced161e2c38b811e7612e479c45879e72291479d45859f2a2b647cb44b5896a2e1a1accfe105aa3f8a184cfe900123faa17ec2e519f60c242b982fd19b50b961ac85850afa0b922c2c57319b115f66618b7f012633122bdce690642399a12bc257170515de26283c28ae733440548cd28acb3acc7638ec91d723aec7568bf11d451586045807e8aa3239449b454d90d2219c1d8454980020d0417b82ee8a7f1e4c52489028a631fc410381b3053d14ae4da8c39137907de5c081cb03ee1d62294c52311020f8a0f2c1e51721081e3f682070fe1148e44188850761145678489f71e15144e0f1819e86470f8419140c9885a03242194505863e14ca27fc131039a069227dc14904ad13e60f7807e89ef160c268850889eb1324279c50b09df15142a3829c89db25bc4bc829e89d7239c50c8989165a26da273c9bb186226f20e3cb810eb6071c3ab44e584d20a72271c09101a113861d1842f09bf27cc4fc829e89b327cc4f789f9053e135e4058b9289ab04cc1ee44cf8a8e04cc28644c78a8e04cc28744c1862a151425fc53d178a14da25ec2c10a8e04cc0ed8168896f28ac51b8b9287a3267c1e8402f805e2dfa25acfbf16663f02258c7f518221fca255c8791725128e6d48dbe893f37d41368df6893728e450940f781ee2e021f6cb4707d912561f1893085973ea41658faa892307140f6875e890b2f5c15044439e12110c785446781f22e0222dc29f08af23944df4455917a230418840f3968e2d441f140ab97022ecc07940a9815202ac5c0442b9dba3bc2213c7a915e22afa212cf4505923d1a207cfcb081d10664308b8288230ec449a43f187e23f52207c3f11fa5102e5788abe88131ff44008b92880f3dec2a48f7c88072574609895a87e33f3c1698fd087df) (ReplayFast.packedGroup 6 0x1fec3c083268e9b0ec43a6472b9db23bbc780872a8e971d2c49b4773969e1dca3e7c7fb053d1df6048877c83db07b40e2854e8f973dbc7bf47c98282151c1ed47c38b262e423decdf510ee37da3dcc6110c0d1ed677487b39dfa3c421acc7170b9d0b6e67f82da85c30d6401f82e08f5b3a5c75647ab82da1e6a3d1c0d501a2187c020829c8f43035402080d08f3f368c0ea8da48f3b3c242298f0a8f370a7434e8799806e1b6a37fc9670dfd135e319831f085a2fec21c42c989ae0b245c947978a6e2f9c29d479584ee02fc2844793814e03c23c8c08d09dd0c164748b7706091e3e56c87748f17023413c85e48f130d841c047859b4620446d247838c6a17e23bfcdcb1ba50cfe19f8b828efb04dc11546f992ce1be23bdcdf510f637da26fcf0909be3c2a3bcc915136d1dde0e581c513751dd609b850e8ee72bb4004477197061e0420c820d0fdd07c64df81f1136d1dbe18d8532867f1e0419f476d85620b0c39146218c42150c29b476b91d2066a137c2590a76150c277854104de2e423b4c351069609da3b1c1ff040209da3b0c2b105451d7e0f981f504ed1d764ab8c3312b11b3e36789568eb705b4151442795ae109a3accda3101236923abcf6d080e1a047b98f810e4d1d567968a271e5d1d4e3d487f48ea3395c4748e588e47150c391472b8cf61a4433e8f250cfe0e34395474f91ca24dc11e89be8e9b0a7c2a888e50e97303c49a473b897212a44ab87398db22e0239bc1f713751cd601b829c8e1b1c340684115873603ea087cd251a46043c08a829c8e670c6c25f473197020afc07845319e023c52040c0810c01065e0ad8157032e14c2028c0510d511cbe0768b908e5b0ec414f88ef12b91cae3408f590e4e1ca67b28f731f011c9e320858707e2179c1b0840f07011c9657785fa8e4715045c8472190d20a7a38fc2b917011c263d187a705151c066e98de88dff1bd461986fa8df31b0c37c46fd95ae24c237dc6d115e2256237ccad70def24c461789328deb1b4457889568de721a430446f18e162702377c5410b4214ea376c6bd05c9116e5c1878110ce186a0cdc92f033624da1d2c3a507461c2c22d46eb8e3217da374c7c105411b9e5c082b901e11b965c1861b0c121e0438883b08dc72bb42fd424b8a6610b40a680a907d1090e121824b157d1b8644e86df8f4a225a36dc1a3177a069a349c3b110ea1a4a362c7b90f6a0a2a35dc17704ed1ae625484768d6f0adc15546b592aa255c11685308d671afc17246b18996132413b46af8062138a356ca77170d13e61f284f88d572e0c134809f04b5185e44e87b1112d17b630b85f889a313442f644e389c62dfa17ac2f505dd1aa6018816f00591a9e18d82ee8d4b2dfc04380d08d470be417746a18b2a04dc34fc19f1792068234ec1cd03a20a7234dc4a908ed13e6052808709f11a665c38a5c831300cc0c4802c8d2f1cf42fb469586aa0d5c13b469387c621bc1d846919e2a3c5c2218efd1dc23ba217dc2f905f61a3e50c89b68d1b0a0c11443b98a86188429e42d5943e0b5445183b88d172dfc06b8baf01a51a2631981490a651a1e14e84ef027a14e2339cee51dfd18fe7728ef88c7b3afc76a463b9d263aa22c7ce931d5d162e2c7858a8c7337ec70746379bf638522ecc4bb1bc9175e6e78de48b7b373c6f5437986f236fa0bec17d1b3516ee6c18d9a8b2305f46ca457b9b0636521c2c3690c7e3b021b4c3390bae3aaa19cc57b06720da41c28e5e8af715ec74a43398b0a0ce431e8e248b0b15f431c8e108afb15cc31b8dfc8ae712ec2c88de6897712ec2c28dd089770de42be8dc086f30d941bc8daa86cb05f41b28d9682fb0d6c0be8d8480ff0abc044820100fd12d640481db0bb1125e5b389fc87eb12ec24b439589760fd205ac4bb01690cce2de85ba851318ec14441e98ce607a216dc2db1a2a0ccc2b98d2a86b70b6c1ad83951a2d0b2e16584b48c83190425a46859eee3e1a341cf791f091a067bb8f848cff3d6c7b4467d9e520e3a33dcf071e3519e67828f1a8ce33c1c78c466f9e0a3c62334cedd1de5199e76f8ef08ccb3ad4765465d9d6e3b2a32dceb71d9919661c58e9e85e3386c17846519c3a0bc2327cdf31c0d19366f88e068c9737cc70446499b8e376a323cdc91bb9002e0058db68c8b002c6da42db8c8a0b6c679464599de3412184cfd906110e067eb830886d73f647ee43619fae3f72175c2eb1b3d0cd61758d9c80170bac0058da085db0cd46c342eb8c8a0d841c0836b05da0bac6a84645866a362a321c3351b110c267ed830887e33f341f844b59f7612d22f3cfb70bcd0b2e7c982ca8c833e44165453f9f1e14fa2c3cf8d0a7d0e3e79b838e871b3cd41c644259e6610942c38f3e884b10947a5463f9d4e175e2bd8e90871739941c5437f9cc60dfa1bece6106f9162e72e83688af70e142eb858b1cb615ec735458b8b1639e22ebce831d090bc671582f086cf38a41b3435d9c4e0d722c7ce2306710e1631e83850b1e38842eb8e308b1f163c71f463d9c1a18e66fc86379bc616466e685859b7a15f66d383799b260d960be8d8086b734a4199417d8ae605f41bc83651a92349c1ad417d82fa35d22b9cd13072b33bc68042e199120b821accc8705c10c261ca830906b23f9a184c3091fdd0e561ca857306b23f922b9c3091fd90b2e1658fa70b0a))) (q (ReplayFast.packedGroup 6 0xd240c444db89920c6c35143b596fe11f41da4343809a270a17ac34309b60bd227dc6bf09f51c0e40e87030e1e17da314c20107ca18a21acc35917051dce51e87728a9313241f0831b0a9116ee32185ba941f0f34252831f086927fe5c0809b01e927f61e6883a93eb007c00c83bc93e32cc42fc49ed96ae17e24f5c4db09ba09da4f4cf2511ed27965c38a7493c71b643f649e18b1a150428849d593aa2e1a4ecc6d70d6927564c18b31103e205a4e9ca69170d20063f188f5100127463ff87f28bfb2cf42fe49c7970203d45d480f6910b221447c49c382de206a4e0c36511f6128c3cf8d9088cf2e0407a8bab08cd26c65bf808d0b5923ce788842591e63c8421247cf8ffe1f3a416c8b3112d20ae416882b051526b6010801f021e2dfa4d5ca39141126a64a78ea2933b3ae45f88eba933328e44cbc6d912ad264e5c08a390be5263e0d38ba7034926065c1871510f6182e3048c1b0c1525f62a381430f2d25ee5c082b901e925e60ba817904ed0436391810d022613ba070c0e1053901a61158069046123c65c18ddf0bc237a46ff435b96fe33fc1ad472991e21ca24bbc03703a206a2004c8c70011139613384e48ff71fec3c087f487832e0c38d8833078115de6fa8df70bba21f45c94033831a00341a4803312e10d7e30a83010aed0406080810306be0e6a2eace050baa377c6f44975862e0f3c35148a1931222824b9c4db0d4d25c601682768f7b1ef43bd829e89f71e9c2f541e1970618cc27d41dd83ba07845c8496f814618024b6c8f11ec9257e18f861c92b716a429d49538e921d1c145494d8122252e049868e92930c8430e494786020a724a2ca21141502ae02480aa84bf097c14e409381262dfa49cc589127124f6001844d053924e601e81a0926727cc14f425f80060a7a12dcb8304be2ecc12d493180922e02496c0390539249e08082de924322740d1491f921e00a4064829c9233174c7614913809213ba488c937033608f414f490f970203f404e80f4921b034403380d2921719ac3eb4909879a129441f49079b4636940ed81e305392416053842c9207068404281a2845f08ac04a822e920305343c6853691171b642a548898202040c5c84883827a180a17ac3cf06360bd2072c0e505391ebe45b86e08eaf3db4340864107e23dcc7c085870bce103c44147558a8a0bfc283467f80da019c114467d826e00d601a859182f206821adc2db06b6210c68744598e821ebc36a86b286f3288425c845914210b86160829e827304e46c88b7f05c233fc2c884a310ca0de21c6c8890eaa222c759865b085619bc33e867f0eae3d947ac838d1e4a3c547808eed1db61592395c8890eaa222c7648edb1d861caa393c8890e4d22163aa867c884b1d5421246438272190a2c5c7510b150ce609c8751110a0ce4757437d8ea20df22bec139110a15f470a437f8ea20dfa32cc7510cb10cd609c833485db04e4176417d910a04e40be42eb82720baa1b4c1390ea222141b445d9827222142ec4573827222142b94385910a04e43a883851da923fe44281390b21161609c88850b0923f644281390afa383a47dc139110a0de21b2c139110a0d921adc139110a0d6a16dc139110a0b6a25dc139110a12ec6f5464980161922323c00b0c8d1906444864085972224165453f911214fa2c3c8890b0d23e6445867e91ef1d541c6438f8eaa3cac1c748f391163d5a478c88b1eb123be5bf847901a923b65bf80ff006e035a475c2b9077d159e2b38ad9157d239e39f899f1411238e13b8323063610b2470c29d09de0c0428548dd8342012c0d248db8ace2b6455f48d98316063413b48d7893e380a46ac17b0341234e45b87bb112d23464dc8c2f1375233e4c7899105151a8601e86a0919b37d41418df69197111c2278b9086830d041a38276919305d415048c585720a92460c17b055122ee5188a12916b024404989b6914328645054269811a09a4119489b826e226a3bec6150ef9226e01e85950351081640f88251706081415b82a8911f0eac7568e8f1d2d19161f885e7081e220a1acc8b3105a0d62005c1390c8a002c3cf8d9080170cd4005488b9ea21ab209ccd450272351a444caf11f4122161708b7e91073f7c18448818e7e1c5c2fb475b857e1d6a43fc06100be03520d7c5330a6e049c3914185830a06bc3ad487982f220d243ac17b10e7169c2bc486f8e861b4c359486b96fe00c406848658bde35fa431c31f10c3169c299485f8062160c42ec1370341216e3c088090fe921660bc881a880b10141fd80d0808b0114017802c8b6f16dc2d48abe90af126423b484b86420c7c37dc9670df51abe5bf86af0ebd21264ac82070761211614582e30e861b4c172443d862a10f430e48439a4a0414691484196fe151c2a284ef073600bc345483f88fa11da41ec1b902ca0a2a41dc31f094a10da41ccb81106f1cfc3a1828a835f206c01881af0db51dae50c876a906b013c40d483195e2255220bc417083a0352410cb87132a205a40dc0310059205e5c38b570bf120565ab8635086d1bce5c187110de5200657886d905c61ad23fec5a90af11e3e567878e8fdf061c3f3c2bf05451f9617c87e08fc72bc436c89548fc30c6417747df806a00b2104c2090fdd1f6627783da81030264040473783da1cda3ebc17b05451f56299853b062a1f4e058829c8fa3) (q (ReplayFast.packedGroup 6 0x246477685e6966712dc509493d9e123c2c3ce893d09bd20464048811053d2cbe6fa82831bed179e7808b2b1e2a3ba42f341ab8256180a0cac19503561fc23c9c4a90f251fee42d87fb03492bd609b898c945f28bc4ab4209841a0822400c6d9147e071c400402f903e2d542fc402d805e00b254fc12d11a91e262218ee08bcf3bf44f48f1112da10947b98f611f023dbc1658f7f07e214fc3c4840f8bce103a4c6c619165a14221adcced06b5199e4c68a9f0ccd270657a8ced13811d5e54f87568e57263454f872a871b263454f838c827333b457a81388c7b263431e433995ea33b470f83388afb33b457a857c8cd32634334442b931a10aa0becced02f90da66768af506d117666768af50bb115ce6768af50ae523fe67688fe8b0b33b457a858491fb33b457a88fc91f733b457a88fa86cb33b41b242db99da0b6a251caf5094512ee57a8ced0975192657a864880172bd40058dc71bb90fc654f83f0881f2a7c2074b2b931a3b62591caf51b892c8657a8dc2963f263476d40998132020c3004b1d8a1a012c28d86aa9637073c0d2452987621d721dbc529076e0f8a016c04300592c6636989c28e43219c3904b17947e1f8a397c50d0e5e0476284811d0a190e1657a898d19da0da431e899d0709191654f82cb0c892c5635687fc950b127c6ef46cd8d9a20445424b139c02372c2eb4b118db2071c35a4b0f94722832585c6d915e21fc2364c6c90dd918de31b835c960700f45814b07897228d42174b03825a2c062ca81a0911704bc5374431863610c230bcb811472222a070c8b31032185a02bc06f00ae038257bcafd15ed08ce0578232812f02c404b81a695ff071c5404125827a04943014afd970e26244f84af7970e26242fc8619026e08aa4cecea313392a7e7e386351f91191e57a8dc50c8d17566f785d490db053431a8a9f0f2d09d6436827517050a0e141827f05392bd66dc81f91b75235e5c18de11bda235a579c6d70eb92bb62888bc10a192bae27285e495d319ac3164ae780aa0a7256fc96d1ee51aee2448ade82ff05fc35d4ae18c72162a03fc0a507a601fa56fc03906ed2b7621a8bb9086d2b6e15c82a494772dfc047848901a91c9651d872495a333b45c08d1110860d92566cced06b52b1e6ea8de914c5119e0538466958b21bc75847758b061dd2561c277014a10b24dac9b5186e26e2560ca19137d1646018859085c311344f982e0957b00dc015819e957718cc3c183eb17052abe01f803d12692ab614e83010785251e5bf80ff0e4d24163198904866f251c1de833705392aae220809d0c450cde2778336955300ec14e4aa7814e2a72552c35d1bfe384a551c3cf04ed26ae41b89aa953b2a742164aa189aa2a6254ecbf3085d136626c893495372dfc06980d7144222d254cc3bd087a10cc04e829c952f0ae40f582a8952b015c07b4a938292048a1aece1f06b9162e70f858a86cf387c1b346519c3e1942178ce1f05e10da670f8368870b387c1c24a918c2a04dc2838bff0a112a3e18f8402951b024c4dbcb31136d07860f081ff17052a2e13b812d150d2a26319809f08610b86170829c950f1ac427783dc950b1eec45b87f0820b2e0408280f4861b0c34177407780f201dc0d24a8194721ad24bdcb810e53029c4bd472796fe00dc3454065886e019421646679d2e3acc2b2865b1db6199c776866f1e02221478a868113d21ca439347319702014c398408b826e1d7c045822a82ab05540a886d9138529f609a85470a1d29e62ef8ef48eff380c2ea85e10efd29de5c0805301f129c63ce84df000613ba361cb87105e2d442fc45518762154436186f694df18541154a6d95b229ec356850893a31b444e84a6b8db222dc1034a63893e37fa530c6d712a9297e50c8a108a3b14747b647ff8da21ffc3f84a5b800a0a7a3d7c8250f5d296604680d884bb2e0c15c825d00f6095a38cc8610b4e01f603e853c8be71c642f944678572095a132c26b04ca2e4204dc09b08cd295e50c80e284cf2e0c133814304b5209e4138829051513b675c84ed1d7529565bf80fd1361294e0538a51895210b21c5cb8714b90bae1c582eb149e3662175c2eb1b61293e6d18da517a236424c6ced1131a3b3a3b3c17b0be107f63b28767053d070e0e181fd05152936048822b17a608a2525c03f034d292650c8936928b11f44a24a4788ee2916240847917210c3e18782ee8e832dfc244803d0b991cf639e8741051528f60e981cf172128a63358187055514d65c084a900510bf617e85b3063e2ffc29a4a259afe16ec6d68daf0f3e36442bd4485890a0a8a511ca1d1375287e3af82a093870b8c3f645978db2165a4bacf111e26177c77a863e8b2f22f42cb48f984622ec4119464f9bea09fc6fb464b8c9e192c6fa8df71bda37845ee8dde87ab0f541e68a088ea328644c48a128bb71cf43a082e6830304bc0c0426f84de2e0a1c7cb81064612a406485da809714340d281a1009613ba1bec38f11f10d761ae837c866b0cd46d8438b85d636ca1bfc37f0ea20e2c75048f786fe3a72437c37f1d35203e79388f69017137c407880b0ba120e64a982a3057e20e23f2c34d04ee13444ba46b78cd6061c35b43d786960f5c3f2400995de00223d3c7a710dd1b0636080d08e77129439d46e98f761ba2351c8e9150204dc30c85088d2f208c38386968313) (ReplayFast.packedGroup 6 0x3ecc5c384851bbe0a8c7058ef51afe0bb41758b230c8e3e2478e8a5707162e046888f5d14d20afc16d8407026e3db45128b211bb22dfc3258ded10860bc43bf81391c2e2c4c1b38e1306fe0d7447b83731d1e3a5c2b28eb3163e196c33483951f123c7402d82a107163d745c38a691c1635fc17682eb0c8e2c8c52b8d1105b628945908dd90c960bc42428ddf1bda1dfc70b836706fe2bec356813705462e0415f8b7f108604e45898e1306ba23dc1b98e8f1d2e3ecc5398a191422228409382bd03f23bd41c48951128620d450f86a707e60f3c56c8ab31dc214343fd8a7107190fce09b8b7f06e63d7477a8afb1f122afc1718183037611143b886f7149600fc20281a11dc2164c1c68a71071e2e521cacea30ba61caa1c7c0790f2d0dce01e8b008667151428c8323026e047c5bf83330d4e09dc04380810f4613bc23c8037067307740cf433396fe047c23084690f222f44148c1110219080e1a88878824b2b64576411d821a040623c879081d7128c4e086251b45020e5dc898e80b7047c57d8a190d5a0e2c09b805b08e6038c5088b810972020c7058d7f05da0bac3238b2314322e1c23980e31a220b6c5128b211bb2192c1788a0b17023c7409b84071eba3ecc08f8ef515f63e2456c859501d6164c55f8a691d1e19b43e0818314e60b9c7b686590cee2dfc67f82af072a0fd447588431382377c6ea8b130baa3864709836706ba21bc74b85651d662c7c32d866916d22cac22281011e3a3e241fd8ee109263bb40738f011e1214ba080cabb0a16185408083f30e663642080cb7f108633fc2ca8e8f0b26382c6bf860f11120354069821f044e06746fa8dcb1b460ce2041c5090a1a0474292861301da146433686750cee2dfc55d833307ea2224041816d052216e4487891301f1020e09b85090c262a445b38373013a124c073842e80b70e2c5c386ad023e2bec080865708da119423a86a701061a9c1c5813700b62e1c57d8ad9157e080c5398837100228e202dc50d0a4a133c5e185190a8a10b44bc805b0f45020e5c08083026e05e4016811717a2142c3078b7f00622f4a041cbbf024a1f040ba829112f2159c4b780a30a4a133c041838e82030e2c09b86ad1432047c0718a11170212e40808e0b1afe0bb417586471646038c68882db144a2c846ec864b05e2284425c8b811e3a04dc2038f5d1f662e1c08f8ef515f63e2456c859501d6164c55f8a691d1e19b43e086590cee2dfc67f83f511d6210c4e08dd51626175470c8e1306ce0d744378e970aca3acc58f865b0cd213cc7708eed1e0219ec442875712da27a478a8f091e1611442248889092603543c8850b042a2f145c841018a12143429284cf1786184c28c80e505222dfc0808bca95772dfc2a381010f2114be33d8f15110a27a44b68756888b145c55d86190a15049609b8afb022e2f0c1548ad905622afc3df82e7055e09dc0d581250a5a14bc28d8065086e142c16c86190c1e2e44224844511a20a7404988ec97a722240694bd18a32145c2a380e497972af407c4bc585620aa2279c1370c2a251c55584f2978704dc28688dd0a4a133c28c80e4806b165401a4bb982f205d41918bb912f12f0670b8366977f07cc3af83230d4d232e465842e8a4f146c576451d9eda14742938aec85c3114c1704bbb9b5a2c825d8cabf187d263e2ca81370a1a146c28c85090c26133c33e85490ebe149415488dd131e2ec409380e5016e12643974bb986821a9a5dbc6ad15e92ed60ba8a9295870c8c5614bb18a922ebe1918bad8ebe06aa292c5250a2e2bb25d5cb8714b92ea604e8453085d1f8618f83230fc22b0a5d3c4b51b492076383881c974b3b0c5954ba3807a068a5d0c08d045118ae387862a973f2e043cd839b0e792e7650c89531415107e048841e973712e42368a1097332864071466790de0d743334b97807e00f4497481d903a22025cacf091e162ce4228844903b92e3e051842c971b2f4c12c45598ab23df25c5c4a31ba92e265368abe86d304ac0d3433986720da476240c9819213925c2c8b713c52df625185d696f73c24785879d05c12de65348b8696ef3a6475642e193f20b825bac5d715c12dce7618b2b1dd1045e075811703490dce2ca837303412dc659780050f7920466d18da5120e0aec408472b9d5a1caa589cdd51bbe23c46f48b1296d33bd47778b6896df3bf44794b6d9c260d725b5c4a31baa37a2072c43700ca039212ec0a704b92da6780867b0d2222144f4868112da3dcc7c085870c8916163098b9084d707ac307826b0c610c5e18b82ee8ab716142c545598ab2156c14e4b67826e012a5b2c8b10fa11e460698b7f006e1e4406a432992a60ca23c4ceeb1dfa25d43c48f108427084c5b1c2150a112d863a28a3910011cf604e89c6831301340c445238e7a0a2c36a82e4876f148c1db4b5f814e03c2063cb81097228c407a839b00ae031a5adc6dd01f1031e063842e96b3254c50548019432284a1d5c3ab1d1d17ce5c088010db228fc2f94b538902181a5a6c63b0c792d2e4f388d096932e1c5aa8af50bf10e9e1d38b3284eb37d413a8df6968704bc3014b418a36168a59fcb250bf12cf64588896966b364459a46f583f220bc1504197832e1bd259ac8ff16692cee36b82e496731e7414e8b379e1211347854b35894621944e045e79d463a642b28ead163e)))) (q (q (ReplayFast.packedGroup 6 0x2e021b0c3610701116e24b89fa832b065414f44198832305c22d480791e22db2402cd2503fa348a3f0c805100e2e4a392c5d715c2233439241af82da06ba3e1c2db0af51ed675887b39d8e1b2a230c4611dd11e8e01e847f01a11126229844903b91de605180f6815b372c6e985bd01591dc644480d48ecf3c0c78a4757808e13ba0efcda303be369231ccdcb0ae62b8454286388e5728645608c1513791c966bf8ae10c721dec376cba71b45194630c8ac087330e6413b408b802a00340454181899607cc0c040338022003c019437f8ca20dfa178c2f106fd1966328865887e30bc432c436b87e20daa1b0c3f106c119a658f86688d9b2c7c77746cb963e3bb219ac33516450bae1758b2286cf38641b346c39b5e2c82087c543021d09ee13d8b7e818f28e4063441f88fa107a017c02f170d1ade33587668d571d143d7467b888218cc1e684a5013e0c7c21c435f804200741af4677898a05c42c187fc8ceb07ac35b466d93162072333c8c70e490f5e26483d689b70f3c26d43f387e62c4a2c5cac71625070e0c181c28a37146c2c54647943222ea1c6c505157d02ae5c080ff01550c2e36586ec8143021c050427b850a09ec444838c85df0c2c177463991fa162a2acc5591ef51896458861f9032225a2becdff0c6d0fce1f98ac686bb15f41ae45b98c32096a2d0ca35100115964958abe8a5f128c2de451b8bb2127c31c428f94322842091c04b0a1a243c28d828f0245149e38688d080872e04487891f01f20a74051804304ed14963d9880e8a3b251c1de4511922e1de2279ca251641124e7628b2a88db0e6c4e34469970e0b9a233c1751605118674b80e8880b1eec59e43f3821237fa1bbc20103fe238a199c633063e12943f0834b15850aae0b684c10f35015e02b82ab07350ab62ca847f007a0cec267839706ed0aae18a861c85330c5414e429394721f8a0aac8bd02a9099e038842e81d7128c0758da484cb23944f98ac084b714445de850a843f28545158a1083bb077414e41bf8e1627e446841af857e0aaa0b7c7170d2d05ae472896112690476390861a821317846f040eb9afe03aa076cb5f1701039e5318b8281072cac48c405b81ce05ac14c816b01ce2e1c52e8afb023a1ab41c4813700b6020c5c1863301da039c5b040ed9702099c5c488db15da03b428d854516821aac12d829d024e099410f810911dd05ae02d8b8303d62e1c52e805b170604dc57d811d0d5a18cc58e8ad9157d04763dd80e681d33ab45d2408381061d1c3a48b8705cd039e57d816f037e2e1c02d8b8302d605d40bc86ad11b60c8c0f5863314d229741c48aed0a32146c073817502f22e0c3198a5d15da133c09b811d071207ac19940e7854a0ab40d7849915ba039c0748790837f016c5c3816f0d5a2e0c0f5863315f6297409b8b1d15b22afa0b5cb8303d618cc57d8a5702d62e0446d8bb1099a149c233416f80b62e0c3e08b87152e1edc5c08a73072905ae52b8b8102030ae41df405b80b62e1c52e81370d5a04741c483f314ea29cc1fa81010b4216c42db8ad90a1a149428c8b7f021e05ac0b781bf17920c8c0cf803717a213bc24c861f172209e416f410180b62e1c1f98a7514e60fd4202810107ca0f844bc4101905e2dfc57d8a7314ea297409b86ad0712047455f8b8911b62b4c56486190a1a133c36185f90202254c2a28afb11b620bc4588897052611845c084a907362f2c5e8440580b62e1c1f98a7514e60fd452e86ad080a2dfc57d846915b22afa234c3e1026e14342c8851b175d10164588a5d026e2bec2028b81157e2b645b381a517861fec15d86cd0e76258414f4461968e2c2c36c822307da0f8c51744458ebe0aaa202c4a915f62f0c56c8abe87eb254c45043f38f76016a1c6c8ef17210e2609b85930c26142208ec60f0a86142a087cb7f026e069458d811d147902b6589849f1bfd020e50c8a0a80b7382c02d8083015a2e1c356810f16fe05d40bc8323026e1f0457d88db0a1a14942678a7514e614642a283951702045c1cd89790f22118c353410196fe04dc2d784a517a200dc0cf81dd00aa0402087c1371eba05b43e08ef51afe0bb41758b230c8e2bec7c48f1d14ae28645c08d1111b628445c482db1522143428e84cf0972184c5128fb31dc215145bf8b21021e0e6c6ec81390f22192c6ea82f10baa385c1b3837f06b6101c15c876d1626121c0738e131d1e3c24333435b81f2243c55e84ee82ab1e1c0aa411789522e3a056cb8714b9020e02d8e0b1afe0bb41758b230d5a0a8424282a303ea377c09383890716020c09b8e8f022e0e340568ea30ba60d6c5128b211bb237b43bf8e1706ce21bc7588ec7163e0fcc5c38a390ea229d422243f39c1635fc17682eb0c8e2c8c1ad8a251642376432582f10cb219943348b7f080e3d747d984851dea3e245c08d110ec2210c1f98ee107ea1f9c09c8eed0cde2c4c7808e131e2a0d741be8e970eae3ab4202444594e620da202c96d07f73b0c4078b2b0f690fd67848f0b0f3a112422887c316cd0fce25483cd09e50e5651c88370ea10b467848f0b016b11242288b90815b1ab402d82a103f20e2c09b838903ea2e1c151812703e6121418f85b3094a1da45df82a716fe080c0188b810db602dc16682d114e60b9c05a84451102024c06880d708be187c056842c871b2e1c534438980b6) (q (ReplayFast.packedGroup 6 0x3692086c8dd0fa5042e0868291021613ba0ccc19901a121d6262866b069e21d2294caf10a51246636b8af112a90ad64bf8918820f0ad408382de84e30e6c1388888965704dc42e8bc9033d2c8e6218abe964316245d147cb970e26543e58c40963f1ab4534807d80fa14ca58ecb810206128407a431386260a721e1c29d05fe0f0a58dcb7f007203fc0694b0387e62db2580c35d15c22334483495b853a13bc4ad44259e261092026cb8104ee013407c490396fe240c1cd868a88a3023c06a444988a21122489cb8101fa244a54fc08901a9180605186008b9b2dfc01b85cc83d3229c45c85c083cf07a40f344f7826e13da219c583153d01be037806108652bfe6e988d71bde1dfa567c28b106e1aca1e7c3cf06361872065c441013a03f40654ac78db2264a4fbc63308712416191890490472b6456b81a48977129418f80648237183c08d43f3959a190c6cc8bbb1baa12ec1f980ac8ef30c6c48245f7904617da398cb81095a1cc22b9c9ef016a27dc3bc41098ae60422560c3670be22c4a39ecb8101fa1cf251ec087045512be257849d14792a5e5c08d11108623fa542c4c509de1dd2438c8710d2522fe74788be8907120c5bf4a7b8db6240c5734a7180f202bc12c47b98b261ee231cc6570cc62e422e3c2b90ec60a92140c5c7050118de0f588c486bb33fc5bf8b811a22210c31c40ad959a190c6cc8bbb0af6128c0568dcb0ae60d74542863690eb160c43a48d991b217c230fc7450c3d0c4e27783130a79298e09a85470a15155e04380d686d715fc329836a845704dc11545538aa6155c444427f826a09fc114468d811a1a3230fc8b30c3d03863a280e091ab0f8446a4a5b8f462dfa1bac42b0cdd0dc61b883750b99268e4d189a50e95292e59883a493e32e1c412850396622082118c5030a0208c24f6c0cf04511f2e5c3882f13d917fe5c3882513e1046e08d822885a73db420387ca85030b4c5c9427d86da0dbc069411b850209f414e41198232046c2ff4a358206130a4adc14112b528ce04680d6945316ec2f78bba81372e0407e809a93ff129423b48ef81ba1392410c5f918891ed65c080fd13fd1e6e254891e899b37fc1b3428390ee296c141438d94e60e32194c86f0f6905ce01e847f01a5048e452861a821f13345c3898915f6043c5c38b83105e048c02d8bab0b62275440b86190d5a29cc53a813704b60e2419485470a8a2e240b98b7f0f3619fc046822904f223bc39144cd8b52048a08fc75f1451043e26681230b5216c408f816d170e2afc56c8acf026e208432b86ad021e1432410c989143228d2266cb87024616a408f816d1706262455f84cd00b62b6457a86f51041262e5bf8cff15a1261e00d8019003a1e6a3f3cec70cd1060e770863e823f2e0c3f3811f0ad2261c2328657170e0e2c4c4805b0c8e060c1738b8716ae20cc39f859d17021ab455d825a930f1f9c50c8a351316261c17145d98c7217645194a358ad2016c5c383d88fcf1f9c4c3898b05c528ce2f08ae08fcf28cc091816d00b628c45c388010fce060c5c0873f05cd28ce2d48122945f26245c3497394f624ba46ac34b062d22fe75185d31699216e09b81a48f131dec392c8cd0dd919165c087450db221e231ec6d70bd624744ab45e988f217a2316c4790e4517ee2c1813711a9179e566857a8247048c4c48b868b570af415242f594662d7445f85fa82472e0c2f382f502461c945c185e70716048c17a86ad15f62e1c2d58b57071218f456c8abf07321f0441982a30b3a049c12d862d0c8918f61c48b8715da2edc41081f910660b9c15281270c5a18f45c0472587161ab457d8b870cae119408f8b570e4a2b641cc88330b3a096c55d86448e4b195c232811f170e2bb45db8abb10422e04419863d05cd19165c0873f0b4118f63a185a08c5b2dfc3b684791575179e17a81231706300c5c3866b02f61bd42c18af510410bd609182f48b5720bc5ab85f90d5a186457a81370b061eec5c44399957e1efc17342f5970e28641ec412380b615a402d85ab1dea169c60181230ad6157417a817b16fe0a8442f8bbe85eb174c7518d7f05da36446cc8cff159a15ec3618b831bbe0bac6ec8ded0efe002c3258e0b17820dfc3328b7f02f63ecc5c38f1d14ae0e2c5c08d110c5a1f5c37a8f5d099e210c09c82bd1692101c2c58f6d15722db442f88f71d623b1c33487251d323ab45d286cd1e0219e4348888513d21a044b68f731f02191429f8f7f1ede3d8421287890c7a18ec747803d08ce068c42d893d0bce3b8417a83988e4b36446ef8b830ebe04dc39284f70432372a39cc75f054115b639c899282472e0c02d8b87105e2dfc601855d14ba2bd45398a75173a1e0c2b6856b16c22e04254812310be0c8c4b98277022e14645764a25806e067a50ac7bd00062cba4fcc0a30c45048e09681228c0b1d94302436b8c262d4a075cb811a1e03aa184c36b0611263e36e839b08a924663a285a09227027407b485788f2215a3cccb39172a1e62084c63702120d7247ec36706fd236e36c81c6918f1c2c5a5444d83e224444df42098412186a224c44d0891126e3a2849a91033c444074879970222dc51c8afe90cf05ec242483591ee3ac240ecf13101d10665c1878110ce1062378c9e70de106ae1d8872d0da21d720bbc177035508ce119819e8ef3001c5c943818ef2) (ReplayFast.packedGroup 6 0x17264a985eb0b912ff65c18de1093e1932514c2db0c850a466ec8dd50ba903ae68782db19fe28a42bd8dd5052203aa5fdcb831bbe17845dc4bf9801637643254ac78b2a2b1a3bfcdd91bda1dfa5fbcb9505720efa5cacddf1706002c326864b0bc2372c6eb41d9972a075c0ec82d090930aec4244a27944e03525fac58302fe15e25f9c80507352fc65a4885f04ed2fbe5f6810c8d7311f435c44578582006c14f82e108ad247e5c18b81014e0ae412e891e97db0374284495d87c612dc4ae4beb93122e1a272c0210032139404681eb0bc9026e5c082b901352a7e3a2887a91332dfc010801f07361a2a449c8931415206654f8b7e8e6b206444c8734861f13141aa82f3061d29be5c382e6902f07e40f58817170518ee0488a6e89272e94249899d0c752fa617b850897cf2e0439f87170ad9296e5bf808714b5048e5c1827302460f8a5f2c2eb159a190a5efcb87188a2bf2549c1430a8e14da3b1c763152609da4e8c66b05411ffe3ff8c1b13a12d6653a8a7316b121de5c084a901e909b643b826d17052f7678489ef1e152f6e5c389830bfd2f665d886ad0b85171e5c485c6962b05c42c18b14823f0afc08f4bd784ee0abc1734bd58a5626ec4748af497a705b41e24b3f968e2cfa5e7c66b0fdd296607e8a589797036c02d461d82f6121221ac4350c3a02a431a85ce979336442f78a1c978f2bfc5e0421b91ae1dfc6f685f11bbd082e10d820b0fe51d5e5c085450a8e0e6c25480f9121e1d5a2cdc59b0b4a2e4259ac4c5099d239e51c88e6834712e451c80f0804f009c01581a295f32cd42eb4a95952a0e82349c0e50a7904e66888b8116fe210c09c465d86f2035232dc65b0cba2674758459795f2165a255cacd0af509ce4b2896304e612ac3494bc389e213f40d240fb81fa027407d47f983f624420eac1d50ff1039e0738b6c818b031406d8436943b36645dd49b98af633fc075425d84ba2e0a265c4cb02511ae603786b88dbf22c436f469f937e28744dc41db8d3e067c0ed8b0a8c5b12043164a2583c62892225c44b13ed1ca65c084a90e512efe18d853694f7034c4868a7a909b1fc442687f2977b2bc455f4bb99bda380a5bacb3516e903a675185d301d12ede6d18da5101a204c5c94b2795e2278a39ac8a5112d0d6644c873484ab18d40a6825506b1025604a80af03492c8e03c81a894d704dc1b9499b964e2d142fc48798db221e2441cad7164504a609488828dd7266c37542ef85e60bba186c2f3061922a630c8782910f016c29e473591520c920caca6b0329152e05480a704eb2e0445b87450ad9071e6d28da31bea37dc13a8887096906b60e3854b035a0a7a27fc4ff0e6a068a5d9c8e911a92ebe2328a2101c52e9e17b84f6974718cc4714a0d906e2832228c4d516c200842284b8f89820a720e4c61b0392173a0fbcb810db207da5c6c75f05412b9e30c89891041279e0588ae693bf1c544f389de96471ec4591482d905e20b25c4c179090928ee5bf80fd147503b615c80ec96d328c44bf828e96cf0af445882a296c313543e94b5f85ce2e1a5aec6f70a9a186a581c4c50b521f245818b8096a71d1c3a48b8705cd2d0e0348a84960713044ad839b008f011c07c47fd86ae0d0a2c4c589073e1ff2563c1cd026606a2561c803064d1b3e4b386ce951f0c8454747d9898a1f624dcc9b901260342531c9790541095e5c6825687271d7c154439187260e440784a538c6e2f3447547d3853a13bc3e947df8dba1f7a083c279020d25663198ac291f71ac45a1487b94721d42438c58309a911465bf839b08a20a72402c133039a0692344c31f0d111ff60b887fc84d307ac13447a3863e25623bdca7d17c2298a202c82f0809057e0af815d108620145c0471f893e1dec5c1459d8b3a2e1a19ac6dd0db21c7c078432d866a368c17582ed1afe2f3c6d2410996fe00fc19640ad821202b2291c5050a450fce47d83f28c8f23ec58145a192fe1682139c27310e1182e4bf864682e705cc5bf42838f462dfa065c60b1705023e04780ca80a30d4402841ef90f60a0a050c1ef014128a651484f293f7007400c890692eb008c00f890692b318cc21748d9807e0342131c63309810326064826280df2564037874514721d445c3406f96fe2e04037835508ea13e446c495990ce01ba086c50f021a0692425c2c109aa131c14f861903e1194617089fa82930c540a1839a80df11d40378b87029225d45398a75106e0e1c5788a39133212143e08abf122e2474509899f10890e1e1a583510ec60d2c3b4897915250ad656b87a9157d052623a806f170207ac56d406f970e1ab43dd897508d611c4534863300de0d2c4be831f0ed219440a48afb070e1e5c55f8ad915ae04b442582b5158e0392425cb81014e1b9a328c76906a21ac4534868880df1eec52e8af114e629d455f895300de26545188a1307de1b7436c80ed17022ecc373406f95b2254c578863314a60c84425831505262e0415c8b81014e188c319853501ea03c4550806f0dba0a744ac898905c2131c48a8650958f25e446e4a53885a294c0548b81116e2b1a4bac4f916fd14d65c080a70a69170e09b85950b85203e4ba880e904320845c34b4b91d224ba5a4c61505f213da5a0c8e904b52cf629e8bc70a71219e3358866917322e43b94b2f806224323e9c30104b50a462518da31006))) (q (ReplayFast.packedGroup 6 0x1ab426082ab0d3a20143e486db15b2043c4748b96954722843a4874705cd0dce1b98b7f17062cb43ee8aa281073a64756808295472cc45c082bf0eae011c254873d104a26243568783098212fc14e83210f922bec4aa8a7514e628dc591818a86e72e0c0b68989043e209459887830d5a13041b987b1154629d4539895314160b5c39a8a1b146e1712563c03d158d0dce5bf8373007a16540998a7b06f22e7a59fc3cd09522a624cfc4bb05551f763ee874510f50d6641283588fbb1f744cf86d705cd2c8e3d889530b6e2a8c39a8ad5074d2b064028ad90d5a16dc3e447eb873a288a276cdf704da37d20abc15702b213b23eeca690fba1fac56047dd82da2dfc5918b810dba12a4489882516621ab43c187dd055620143e48afb15292cb63508b7e9647279453983f49643174c3d94b138c6a12fa587c9530ea12616383898511a12b9e7568aca8a5f14bc5274ae391d21b6c4118b96959b124c77448799b3221e23b1cb8b0ec52b2e5d286aa9497260c5254ac18f622b5c55f46b9906a1ae22f8ce970be12a9e5c5852e8be317d42f84aa395c62b2c55f4461954a11821cfc39f0af12a5656c8abe94ef09dc0bf885e94bf13bc214488f82622c8a35cc7b3111e1ae2527c49f154929366e588f6874b25fc1d24a2d897212a452f4a1796fe03f451944398bbe3bd477e43bd877a0f3421c49c18b521f624bbcbfb1b962bfa2ebce970bad1fde36e87f682e305c44bb49b997020afc53b49398126289a494c4ef053a0c5459e47938f262e02236cb81095211b23d2c7a516c910ce01f84328b1f3a642c748ef87a62a8a449c58b16fa26b4376482d85522f3415248218fce0d3433446cd8aca2f246bf46c3863e18cc2598aa68d13364436645f18f661ae41a6c99d1d590cae5c084ad01550a565c080a70051013e5bf8a2f10ea286402780e30d11013e2f88a2f014a27c45c388751432224c5738b7f053628f44108295065613445058745009d0cae09b8583069a2632027cb81009e0caa2f8c8750be22e1a344cb81096602aa2f8c5f11702262452b45f182f617c21a6c619165a18c44778774814b0c7c2d384c5105a1b0c27780a50d122e1c43a834c8d132e042598049014e2a521a6c98914ad029618f85a7098a1a2441686c309de0d3c1a680a5170e24a44c48a5692532e0425982b90051246e02483a08d8721d4361809b16fd1b0e5c3898914ad16164c48b868aaf155c5bf44e396fe11f427145398c1e1612023cb8101fe011a214c4c515d904562d9831f170e014c25986c3057e1ab45348b7f0f9214e417e854508520452361c3e5028e1da40a3832300a61aa45bf45658aca2eec3618a4f095523f611380d08787131c1e148fb95c2241c5be48f78a5e2a942e488f1893e1f7a43cc79f177521be5168a17142520e630a8a4c905b169c59e40859642021449c47f780a61fb23f4ca3103551f7e6ef8b7c8f5f2e0c45885ce8eff143c5f0850a8ec72e0c6f0849f1bd2133236fc989051d04e65c0874502710b6e16d8bbb0d86293c3e146cd945236643618bc91afe1f0a365c589171617bc6bf41898c9206220beca2902f91ae676486ca8d573b2436646699d9219a232dcec70d99190e47b865a8beb23dc75945eb90de196a2ebc86f1d650d9e70083668b9338045b6432d865a375a2e1c32d1bb1002e196800a85d70bac6eb45bd85d637622ddc2eb001516d64e085bc8b1727042eb4589938237522b2cacd0b75134e566864285b70b6c2dd443595ba10d21f9c9790ec50d1e1a387de8027004c47d40ad87e602b20c5cb3f170d04a6269818b025113ce1e686b8869329745c342ad94d22e1a148c349031a00b2102c3e512dd03be15e80a901de17d209cc879170103b62ed882c81d704e45c180ed1a1e0b6c32182eb172a377c0758139170603b45c087a70cda0b9a075cd7f09e61dfc1bf836711e203ac3508d90831f2bc44cc41898c96159209cc0ed170229d4539818f031204e42138867106e08120c4c0ed1702343c16d864305d613cc0c48bf906fe2f047058a9e840b2bc4587891b1331063e5398a7501da2e040c78a5d0d5a11fc01e8283121a024c15688e906062cc44c4868e831f20dc45041899a1e0b6c32182eb09e635fc14886a11b2226e209cc5db0f5d03b6076818f084d03b610280ed0cd62d4c45040ed81da062415f8205179a0e4c5e9821914ba2e9a076c18f040a2f3456686431b220cb42c48d91065a08140c786ab1a220b6c3218bc917f204e414888fd0d56344416d8643179220943d28bcd1626162c6f088b11136262450c8afd10062e6c42a87f70dba03b22c4ce0b17ee0bc45e08bc91bb2294c5fd4205831e16d40b6875b035e081444e87a502da1ab453a8a7315ae20e437086df0fd22e0c55f81ff040216222dac18f084e3644196818f02f616d43558d1105b6190c5e48bf91bb2086c1bf8139158116d60c7857b17922b34321457b97ca382c5fc8dd905e22f0431b8bfa8acb2f1c178418f831e2b3427944a38d5a29742df418f8aca382c6bf82ed05d62fe46ec82f117822fec14882b9077e05b46c884a305720efc6d1818f0322297459889890d5a25d42e185bf0736204450c85b50469128e2518acd0af515962b2803d0bf515963dd8af1157e159453a8a731252172401e847f0e1a1eec5788abf125224944c48bd9136d) (q (ReplayFast.packedGroup 6 0x155414e4107839e041a3d8c16d034d1d5e2c08a5e8e5b23a422645dd9dfa174c5b942e99bea37dc2ee87bd10fa0ba2392c13716851b3602a819e82031f043dd81008ac315843f246bb857a1fda34cc1f50ebe1ac45f4467d8f762b245728abe8b13372c3ce8b370b1223ea184cdcb058a374c6c88d7f09560c2229ac5950a691626276864f12790b7616e862a86cf13344788366882b1054548408381063ba22a8c3350fd914d60f981f50a9219f413b452f97020ae429a42cb9eba101c16540ad9b9636442be872501590cde18483370a5e21942a8453f96222e02236c59b0af110c653f8972877f07ec0654337949e0c266ef8de917062a943c488f6858b134c36642b7866e0a72074cb8716ae0b12028c05101d20adc0b683be85fb09dc477843080a7014c13b42c5930617e20e9c03101b103a60748b8714d103a60748b8313aa2e1c23682fd02821ab45398a7509820c24336883714de074c45082a705fa050435684c106120c7c5c381470646019415582c488db2e0c5c3881f0c6a2bf2169c86b11dd098e4a387d281d32e1c5348ea3170e2e0c40f85e11bbe01447058f6d01d235fc17685bb166227541c58f5d080e11b474785d307e219944c48a190d5a29cc53a872d0f060e542de8b811a222fec42182bf17822b141698b83170e2cc440f8783098205b44c3869104c60aac34e810f02662b8a169cf1d0dbe12e467f873d0a0a2c0c40382d288db1a84074c0e9170e2e0c40f805108da1aec57e8b810d5a18d415f80470b1213bc399853e8b131cf425c86de8a7f05b415f8343072511b607484270cd619da074cb8701d229a21a0c467068103a65c189d50a7e15d47c48f6d1d4617846ef879f00a2382c20385891d1e174c07484750a7d03a678e86bb09a61a645c08d110b763d7442183f119fe19940be846d0b7a2e2c5fd8807178220d407447319dc20ca2396cd7f0ac916265c18b871662207c01e85890e5a11d429f472d8d7626245c086ad0f060afc2608047053a1cf41bc890c8d772e1c4c4872c858b29cc53a82c505cd14fe5c380510eb62e045398a750729116651f8458881f0ea435d430997020e6c4dc42d39f1203a2165cf611f020b4c165853f081e0c22396ca7314ea26aa1b0cf8906c11a465c084a90e790cde18a833680132d3c004465b9702344442185508b432e1c534426397022e1c59887c904c612a45c1873d103e1e0c5c7416f906e1682074ce8f1dea03a474b865b104205bc32586908ddf103c184456d917a15b236ac0d3136224b22c3cf890b0d1b2645688c317251ae63a18a08858b0b1436a8ace88ef11fc1a084768bfb286c45185fc898725a4261465b8ba6196a359cb87168a2f6a028c051170e29cc4f289530c150f0e2ca83c28d230df434846858f3e28720abcefd02ae2dca0bec79f02f90d8634283608cf33d8433c46979d46174c33246918d0227a42d98adf06123e0434843618b663e041b086918b0e103a341c96d0d0519e64b68f748c9b3c0c78b464b9e0219e2324cf011e2d16ee2dd864c8017002c32646418c921932312c5bb0c9516d6005864a8b673ecc32042cb9f660b2a207cfb3081d16c60078bac8b1305b4563457f8b062a52009c00f0025102e32a840a8aa314142da45158d7203b2282c5650b1111b656884271afd0206040827684c72e04053826308d9126e4a3845082fb05f45dd448b885619c2074ce8f01d11166367872c877328fc4aa40978062025a028c051098a0ee2205c57f0c22122c30343e791d2142a1dccb87104a2f7c57e8635077226245a98a1914150ee602885a90f9213045c3898914322dfc24d8b8108da0afc04e8b0286e72b5c163434d80162ff2194ce8f1d46174c194430d91d2297a16bc29d062a1a4a163ca190aa1095e67f8a9681d33a5c074425599fe1762028c051170d05be77a816e83a712e425282d682df1a44780865b069a1aaa0a5cb4d0ba503ee28a8bdd01f504762c68888822b1eec20540fb8fc2202a078c59514762d82076cea3106a2c82028c05114d10386358873280a71ac43b740519312014c3d8889d00a218cc0a580e1056e116407682e70d2e02a412b40e180a2014c356826316fe1ec45c080a715ae29cc53a85b7173a1f242364053953e1ab4028816d0c66052c37782631702029c1638b7f00a621dc3ab846d17e60f6c0b485930b6209c2029c16d11421b7c44a84b915822e7a028c051110601445c180e106e62e0415f8b7f170212cc029831f104a03c404e804709de2bf43568b1281471eec312405194d20dcc5bf80fb01461f745bf816d00a20c7c2d98b83104a2cc40b783e70d5a29d453985db05ce0ee43e4850505ca267c08e803f0c5e1b6c48681d3039e2912051c4a517021cc439e82bf022a028c18640fb81f61acc5c0411d8f9205b44c38b83116613bc15583db0c6a095408e86c905151ace3a288a081f72dfc1b9805309660afc07d816d100904763e4816d130e2e0c27787ab07b600140a6811c87cf0f9c1918783028e0bf2186c0510b661d5c35883db0f92051c3d58769061a09da1b9ca6906e62a7a0b7c99102dd0dce0b68b3106e62e045bf8b830fba209455184a90e7a0afc023875716461ec456b85b70d5a29d43e483db171e053431a8783119e1acc35f888d16b92c8e5bf8b81154612a439e88059662209450c89890f06) (ReplayFast.packedGroup 6 0x1e7459b863f037e241c45f85d91afe0b5437c840906e6115c426898f0fa108de15e8455121e012418941e1970e2864275862714ce20f421841d59dc217c43d681579dc214c4324815709bd071e2778b408333160c09b8bef0ee9015e02b8b8707b1063e4be8312818f03fc07e8b6081770b146c888ff10c9023e5188a1912fe284202bc057170e29a202bcf6d08863bd47478f1d00a2364405d8de1069a015c04782df170e1b0c4158b80811f3a8c2e98af1079635fc5c38a5d0d0a3d745398a7511ae101c67f86590cca023c36c8a3911ce28341f78398811f2e0468888430d02071c562866f110a161c4f4880b15961eb41fa8e0b01cd015e05d82df0c6601fc5c3805705be2e1c0bd807f112607fc5f88a5c80af2e0415c80a7163a078452e84c510e2023c5a989470a3a0bf401888990d160adc02b80c707a9023e262840b014e0ae40bd863300fe1f5c46086610aea15a426d83f3005a09bc11b808f125102ee16f86331eda01fc74780511b2202ec0c782df0d862e044158b86831f3a8c2e98af1079635fc16285c30fbe2e1c52e82491086029c3568a7314ea101c0ff81990c660a4c0c78837064225a44a38441049d06666888cff128e141432c866503aa382c3dd89530afe028c26a851d079e0bf44bc82a7006216444818921091a066421e840108a107560538a5d1eba0f2c6bf881f15e2174c75184431dea3a3c78e850517822b1433788850b0e27a44058acb0f5a2bf436f864710aa213c25c8da3066a04040ea424f95260ada124cb81117a2bc40aa86d911ce29cc41b89c310a615b205dc2df0c6601fc02883f9170e0ff457882490f7622c452e83f70a9619140ff840b098a160c0bd8b53128e21c4051851d05fa00c444c89210d16240c55688410176040c18a860d049d09261fe82df0c66294c5c08293064218742b4856f049214ca127c59b16790926127824911810ff605282df85be29a45c342df97060b7c40f8b8685bf0b7c0288d911706377c1fe82c50b8625dc21d8b8714e629d41ff83f51c150ffe52e84071eba210c7b685d31d463a3c6c885e10016196433284431dea3c745e08ac50cde22142c389e910162b2c3d6882b07fe2a9221dc2df17062bc41fe8b81117a063c5f3854d0dca2e1c51c86d907320fbc58680e287ff33fc43543f78dc20fda1fec43b17060ff45c38583098a0fe44a38b3113121b7c3c184b915420ffc548443b970e29721fecb8110562e1a1fcc81f170d0fde3a3874905cd0b7e5c38a6917062e1c40f82df0c6a2bf216fc6ad11b62e0c47d8b87103e0b4e259831f153a02744a384ef0f2e14f448085af0b3e0b7c1fc87d304b604f41fe83f705a50b7e2cf85af063e12cc4af8aa1153210fc21d859300f201ec2f1843511120b7a1fcc60d0c220fe420087708fcf14744a387e691f72e1c52e48db970220ac5c348938f4e239c173486b9a221a246c88a9710cb1a044328b6a82bf1314259831f0b4e1c644358a9c81ef36443e18af902be224a013c02701ed1ffe5c08a3911b5172e2d385ca874b28641d245b9937a16e446846bb92261aec4874415882a03623e3c7c70ffd20d677a844316dd10e63b384390c9920ae4c48b988a072e1c4c485028fcf0f4c54547e1970e2cc44c485f887b328641ec46ef8a6219243ce8b371dfa241c3f042dd9d4620d4377428b90560b7414547e196e6156c5bb45b5865a16d23efc5c30b691a1634285c28ec71f9c2e145c9954e16f652787df0b9116264f485310c9216242de449f9bc22e0c24f85ba8ddf174c337402f970e2cc4467802e8d07163c56645b38baa29e4334451b8a36020a2c3cadf0d06161a041cea30105161e2d985870ddd07560ea87ec86631f8419845bd8b1e2b3477e4365857a22dc15241c789a605f42de88d71bc20d943408763038e133247bc5d3159523c62e988d891df174c5b94789899a1e241b343379b960cda43cc80b13d102661f281f5013116c600b81750b611a16269868505891f9e3448a2910f1161e7c085868beb3a642fa45b39f1216ca325c7e70c9519a6334864a885710ac325466f8fce19ba338c7e70ce1175633486708a0b14142ea46ab97161752249c4930d5523665d28eea8d9723645bf43e78c322a0c1f343378d960cda403c6cb100d16ae45885aa8adb15b45c0447b8cae11ea0ffc1ff1769002652080088bfb2b542fe46cb82fa1b2a1dec37f0d2d0bd657782f485330a641de48cd9b9626b44668b749187253c3f648ad86da2bb2451c2e3177907966d18da503be07922e0c9c51396100a1efc99b170d0a062e083df050103a65c38b31103e03a244ec31f17520e5c48d829c912b200c426417d82fa0b12446c31f094a256222dc01f003605044e0414789ba051c0f9817685c30b8422d48839d2e2b9a2dcc8e90b7121f60538ba290ef1b5c173486b813a0c4a410c9790089174607d85d111561fd2020c0550081202e77a84430a6110d615e82b105b210d2403c79f14991f965c387e4900b2e1c52e44418c66027c2208a89160e0f523f2cc410bf11de63bc83f28f732e1c53446818a0a37a21c1c383056d0b2e7b684070d020b2a1e9c3d313f111ee23d87b88fbb2e0c38a88690195180e77a84430a4902b62be871f0159155609b80350a9214d4191809904ed04be09781f30c05010602086da839f1634284850f01ba))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc191417980ea05ec005869b06aa0d5c39c40f3970e064c0f4881f15fa2d4459889d513121e0c0c5807500162bc415e88ab16ce1f5c0ba8179157e0c8c5648ad30b8a257407984b71292255c4f786d711a21c1c17341e980ea2e1c0c9881f15e2002c23e83cd095229740f4857f052601d400584a915e2064c23e8b8714ba07a41e68aab0afe1a6c1aa857106ae13543f34293957e1ab453a824504de00dc07f809101b109be26a8aab154222a455642459406281c31e83d083db2bc443b820683d32e1c5ab881f132a15fc35685ed093501d60c980750f7e2e0445e8be714dd01d60288b81032622f45c3800b00ea2cc405d407583262e040288597117a2c9c0a68b0b0db22e1c40f8af1001611f451c89970fc61ad44b0896906420aec0f681e900ea00dc0188819056e13bc35884bd0a6e18d412286f281772e044c48a39017507a65c086d9117a2bc435a81ed00ea1a2a0c9cb8303d62e0c0058193052607a402886e917062bc45c2814d04de07a40288af10dd204e2149cb8106a612a40ba8179064618cc48f426f8572168a0f4c00b00a21ba45c18b8715b60a9415e81e900a22e1c5c186e915b62bc40c982a517020af459386d9040e28e403f87e3132e298c116800104dd07a659881e884df29d419741e9970228e45f580ba8327002c02886e917062e1c0c98b81118a0d4c15c817b03d2064c5c18b8109e6002a0f4cb3113061acc46381e9044e1b743c9422795e2081c29441e9966204545698ac911722bc445381e907c6261457982e6835726544a988ba832701443748b83170e2bc436c8a3f06ca081c0d583b90eba23d40c98825044e0d4c0bd811514ea176c48e84910dd6148a0c9c05115e21b6400586e906ca081c51f81ab0e260aec3678a5d0c3a12145c48adb157e159c2a783ef0eca292c393847d0d1620640c98a86844f01445c385db0be502ee36c8af101762a020f0c06f1211057e1be87ad07f6093a0adcf6d1eba101c56f836081db207c07641499662207c43481bf0eee205406540f183f2224415040ed96ae1f743f440e794322624347846303e2092420840bb97021b643ff8a010e6d002e5c3800b13ca29cc1fa403985fe0c54443402991ce28e435c82e680172e1c53480390016165401e802905262e045b48b871662262435680e701562e0c40f8783084e02ec0998547071e067a05dc31f096602ec010890d17521faa05dc0bb003a0bfc087831281770e5c1ce839b053a1a3c069804911d20d8c08783a081572e0425980ab014e026c3d1863312fa063c14e80bb1795039e52e86ad01e100e60058595007a00a41498b69170e01440bd8a69067a2e0425980a501ce131418f85a71706207c59889890f0600e438c85cb0a8a29ec1ce889d144503ae442853104dd00e63d48b8109660294262831f1706207c3c18ab710c2172c38c814d0a8a078414e803881cf0cf42c08303081e02940af8b830c6a207c3f0402980a236441498d110ec62e044218b691dea2e1c705800b01d63c7475180e7170e29a4005803d005217ea073ca5d14d23d743568b31131233fc0788ee10ba60a3c2138665097235fc2828bc101ce178440f8afd01da014457880a7109e215419a81010fd903b66ef886b154a03b42158885049e27a4298864902b62cdc0a440e79a222e044218d910ec614145e08ee11e3a2e0c6f0886b01ce03b42158885049e27a4298864902b62cdc77e88110a35052677e88110bb2020a078c741128e1074078402985260b7c2628b8717022cc44c48ab914ba087c005859500a22bc42fe828f097228dc0148b83103e062c57e8409109a1b7436b891305ce1c1c34788e9026e1d5c284822711d900a65c082b9014e18744bd80290f6a15a40a442df9702002c24484c5170e165452e87411636107422842d590f2093a149cb871312295a137c9e9049f3db420385868493024c36541f791d207c20adc16102b6137c29883a51de901d636c8af1117a065c35a87210e2207dc302403980720ea402480ff00ea115456142379dea3b8432485dc8017002c5c388a10e921d1c537414989de13143ec814916790756480832680af2544461400b80ae2e1c4c4800b011e382c02881d5170e26240058a1901c6294c5c041d5851e295c25c8b8112f6210c15c80a701fe03f42ac81d5046e2e1c53442378c6613bc11b41d59d1e36445c3898914ae344434487df07e21d8c52e8f5d1dea3b8478e8ea30ba60f2c534866519fe35fc7b6850517820ca421588850b0e27a42988b3716f6241c0ac864703a908de18f83910d5a14f205dc2b515e1002e0478ef51c16015c7708e8f1e3a01446c88b831bbe178400583f1170e262440f85031eda101c05d8a5d14ae3d7467f8b811a220b143428a97108625dc4328bc1154a17ac2f8842b110a161c4f485310c921e7459b8efd120e1a0c2ec83cb1afd078635d8b808177015c5c18b87103e140c57e863513121ab450c8051141620ac5088b810972078455c8ab701760c7c2e588630b4e254438c8545029a1fb41cd823681773d7478e80571dc2023c77a8e8f1c1601446c88b830bc2377c00583f1170e1a145fd8bc10bd620ac6888b811086207c67f80bb154a17c4215888513122cc455b8ab91432284425c821f0ba6140c7b68afd168e2d4475187ad16e63bf432689e915be0b2c47984251e12) (q (ReplayFast.packedGroup 6 0x2dc0f3830681370c7c23d890906960d441e684a50ed21ac44bc8a6300e6026c1518105027610d2027c00b004e129418f81ff01da03bc005802703c2031c02781ff01da22dc3dd8b87104a2cc44c4874506b22bf433e83250d5a1d444378253113e2e4c12888d10e561c1c4748469054e0cca077cb8104062412076cb87018e2f6c4f289d714e62c3a063c00b004e2e1c06380ab171212140ba89e5111a00041ca40c7970207ac46240ab81f627940b7409b863e298c151876100e60b0c044c621020a2e4203acb87131202ac5c3809b1706207c013800b00ea1eec45888750cfa0224013800b069221d433e80c70f762e1c40f83590e8a187c437889f07da199c2e240c797020ab45c3881f12120d4405286b105a618d42ff40899662286457e89e514e6254c44b87351002227c1f6823f0e5626ec472870b0e0e0a7c18582e680eb2e1c055809b1706207c013800b01122cc42818afd13ca1ab431a8875063e03b45c0807502ea2324151876100e60b0c57885370a660ad42a385450c5a016c1cd88e91296035203ac00b004e2e1c04d80ab01122e0c40f8afd13ca140c0768b8104060c7c5a886350d5a12941918075102a12ec063811700061da413b84ef13fe235429e848111d21dac2d7859f0e562b24569857281db009c18f863514e62864598800b094a2e0c3368845106e0b9c01f86bd02c6031c22f83e107ca0924069897911a208d40fe82a301de1382063ca1916622e0c0a4881504ca0a7a044cb870016009c05584a501362e0c40f847d079a24241a8834b0f7211ec18f80c7004e002c484834b06a204540058b8708fa0abc04480ec822b25e450f40c797022aac052897914c61da435882a30ec201cc1618621020a0b645c88a3507660eb41bd8686814b2e0418f8a5d08f60f3425283d3022e10fc31a862f0bda1ab4052811d018d04162cf854107b503b65398a750d962112055c09b13aa2e0a052c47d1031026e5c38989022a026c076802703fe2e1c53986ad13e202944f285ff104a1eec598800b0cfa04140558953054e0d6440088d310de11a4129889f0e0e2e4c12888d0822b2e1c4c4800b013612140ba8b89170e03b4013810586461294598806f14d20c7c319888d00ca10dc2648265037e2a4c177825e81372e1c4ca80ed16620e944f280fb0136254c3dd85ff10020c2c4e2898508d1026e5c380ed16620e9400185a1004e002c4ca89e501f605bc04d84ef17020ae425688751432014424287c1118a171c0fc831909920f7c57e86330f2e2cf44368b4f048e2bec3738105157e1b743fb8ac915a61fcc10e81b3075e0b2207dcb8714e503b601381e1001501d6005847f004e0cec4ff4027970e064c01387bb00ea04545398a7515922b4c073cb87103e2bf450c898912a62d1c39a8b3280eb009c0c980748147029c42a855080eb2e1c0bd87bb1162207c1fb8afd143229cc53a8ab516a22d1c4a980a30e6a29ac44f8495007e17ea017c47f068a1a6a013cb870326207c02880e70f6e1efc07688cf166217e431a8e0b1b220b142e187c100ea086c5e085d31d4615ec3328ab913aa3bd401787a91dc2002c24284a905460b0c6ef88430bc20e2c50c8a6f1eba19b438389b711d2016c07d8a6b1d1e0ca42158179154a1eb45b98efd0c9a0df40ad88811e122cdc2118421163e1e6459c839b0b26009a07dc0ed01ce1edc5c387bf119e28640c9881f14de1c1c4db88e9166208d446886ad071617e431a87c100ea27540058b67090a0a8c16187610dd203ec10c838902bd05e667f886a82bf278405a40fb903e12a44a486230df602a4390831d07d228143ed883081db01d4005805101ce1f042428ddf0f5235fc0c98b670f6e1efc42185d31c162e1c40f85e115e23a8c6c883d1058a170c2bd821b0cca2f0455c87b914ba3d740768ef508860f342548a7305ce20fc55582af06823a3c562866f16620e543c18d11087a1f0c4838b6b154a1eb4565880b06fa056c30188d9117e33fc2ec40ed903e106407640f38ba2306c07d40e795e2002c2bf8179056a04dc2c880e707c20f943af8a6281cf174c751807500a2064c162857b0cca07a44ea8ef51dc22bc45c3881f15fa2d440798179157e2b2456980fb06ea382c6c885c30016140c59889890f06085c5fd8bc11bbe279453983951a220ad46bf87c303160e2c7ae84a90bc2065c0738a2b08fe2edc747832916d614c4552815e81cf002c03a819303d227545c3881f166226243c1821700a22bc40bc8abf15a62b240798afd16a2062c254869b032e281451582931662002c028813f0dae0b940f6892b1246039a149c2e7063a1c1c054885111a2188c198832681f7174407d87810fe21b4426f4197943226245988af1032e284c14982e7037206ec11a8511067e2a3c0a4829e852728644c48a6113b20c840a4421789522e2446280a706ed05e61c586ad00ea002c0bd8ae90fae1d8416181790c5a0ada0bcc00b10ce05ec0798af1170e07a40c9857f103e1ab457e817908e215e41498a0500a22bc45c381e9071615fc0bd800b02f20f84574886701e628644c48b31032e284c10b82a70e71085e17381b9037626dc11a833f11d20a7c15d82170b9a297a149ca1913122cc440f800b00a20a4c173831d0e061c1c42889b7046a0c9c47487cf021d0ade10c877485270a9c36b82e509f6) (ReplayFast.packedGroup 6 0x12945c3806b0016005c32b866300120c7c25280390b3e18cc5498059015501ae0328add053a2f2c062899106660a9c173405997021ca4053839b0896222201cc6ad0016005c004831f00ea00e401b806b094a11bc1f083e512f21b6c0158059074101ae035807f002e002c0358b8301d200e401b800300320024252831f170e198c32b853d1076042c04f88bd1262115204fc42d015214cc0a68b83103e2cc412585cf0e422c3447289f30d3d01fe5c38b83103e18d457e406b8016002401c8b87065629cc53a8394808b11bc1f083e510420c8a01cc6ad002e002c5c38b310012129418f86630cae00e4022845d13120f841f2809f170601fc40f878310fe14f4217810b00d60352022c00b170e00e4004831f094a01145c1881f00fe12ec31a8afc813f002c00c8b8716620024252831f0c660fcc0c7803100be149a03fcb83170e207c004831f09de14f431a8afc808b18cc54986928073005c0058009063e198c32b89d5170618cc0ff8b3d15260c4c085803908ba2cbc1914039801627545c1809f170e260c00c8b310012129418f84d713ee2614468806b05ce24e431482a7137e2ecc1f9401980ea002c004831f002e198c32b847d00fe00dc00c86ad008a2e0c08780e9081a106c4fe80d90a5a0444089808880331ab403f80370032002c00b8b8708fa002425283cd16620c7c331865701462e0c40f80390c6a205429e84130216036201cc0390bf101fe356807f15f6002c00b8b870cd611f40048a5d166201d40228b83021e207c0748be3081a283c4fe878313220e6456c887f16c1011633d804480ff1ab4005847d001201fc5c180e9014a27d443f8a0e814b002c0048b8700fe2e0c40f831f09de14f431a8afc80ff18cc33d818e808b0f5c18f863300fe0fcc549838712f22164022838281470f5c31981ff00fe0fcc0c78769104101d600b800b0cd6109a030cb81121e027415888ca809f1a0c1d58b72807326245c34009970e002401c87bf0f6e0f4201cc00b002e19ac5c38af100122afc53a82448013002c00b866b170e014452e8f5d0ba6364400485e1103e013c77a80611702344442186890ec600e401e803f006e00c4598878314e601d477080a30f762acc1718e0b0dee0abc4b38b7b016e377c5fd80a4814701446c8800b002e19ac00485e1170e207c0278061170234444218689007200f401b803116621e0c53980751dc217e45a889e50ec612a477a8af1157e01cc5648ad31bbe2fec07980a301ce382a05bc4a903fe21f2051c5d31d463a3c6c88d110d121f7c32c866506ea2e1c5c0884314ba3d745e083290a620df412788811dfa2dcc3d68aa519fe21aa03ace8f0fbe2e1c2138d7f0f861d8c2548ef515e229747ae85d31d460f342218b3f00ea25d43dd82e30d56382c1578bc1077a1de45628ddf0cde2dac55287ad1596202c1be824f0c06236412a88be80eb1ab42bf826e807301446c880611a221a243ef804f00162e042548843002e2e1c004881f0cd6109c52e8f5d00ea2cc43c186ad14e6028c3e087bb05c6382c38384650cc6195c36d81d91dc21d8c77a8d7f0ba63a8c3358cff01a62434282810b00822f0401c83bd06523a3c1ba853106fa093c4408efd08e61a3c5b988e90f5a016c323897505ad02965e08e8f1b22344434487df1702210c75182f10d2e0dd4194853106fa093c4408efd02f21182051c00b002e1194578800b002e19ac55f86ad0cc6195c069810b11fa1e3a03ac00b002e2e1c52e86630cae11f4356807480c32e1c004805115e2055403040398b2a00e453d409b8f5a221456582d4809f03a4004c00b002e19ac21386630cae2e0c0ff86330012013c3e087bb013627945c3806081372e0439482b9014e12a408582a90402238c356803100461b6c538839a80c30e54539404f80122e0c319800b002e19ac57884270d5a15fc0278b8713ca29cc1ca404f970214bc39482b9014e12a407e84ef00460a74099825d14e20a5c0d240238c660c542178bcb167900260058017170e2cc45c1866b084e198c32b8a7300121f043df82e3104e1c1c2fc89cf13b6234458b8023170203f439440098016005c5c380510dfe2cc45c1866b15e229743568abf0afe00245c08729014e12a407e83350eba258448b89151096018402789bf0e0e27344e4891905cd01d606880d3083a106c085825a809f2e1c5788abf11a21444579804f0b8217e2004cad315922cc457886d9001228fc3ae83b707de258c48a86f108b2089c10588af0501008e5c1863317021ca403082b9014e008c099814314e2069412c858d04e101863198b810a5e029c254829880bf114c217806100be0362039c84f0145015e2ca81370aaa16fc0ed8aa8809f20a4173402786ea1ecc0754017809e01445c380171706009c03a88b114e627943dd878112a61d4402b4017818e2e1c03a804f170627540288781103e002c01384a513122bf428186ad0c6a0c7c43a80171702029404d401781da005c0ba88c9025a01cc1518b67020a2bc42998797067e0ad40548467016d03b60138b87009e2e0c40f831f15fa18d435689890016031c5c0820300ea275459882c1064612ec08b82770ed20c5c17782fb053a00dc1ce40b7816e10ba063cb8700ea013c5c18051117a0cfc38b8a6f0f7e1b4c1038af0816f0b0402d8bcb09e22f0c18288dd1012))) (q (ReplayFast.packedGroup 6 0x1844c488e905e60e6c14e8037160a2a6a030c5831312297c27b8a1911da08545ac82a0808b00bc5aa8b7f098a018402980490c6a0114260882b170206bc15f839b03ea0132022c02f01022d545bf804900a601841c5802f00f615ac03e817b16ce04dc2c184c50c6a262403b86df143209dc53b80310f522b5c0d48b5910060a84426804512820e6c52480d711d22d8a040c82b170101f609b8583098a05ec01e839f0b7e0e6c2ab407b805e2dfc029806100f628e436f407b970201dc09b858302f609dc53b803100f606a203bca19131205ec006873916b100be1c58b5500c2014c5bf80090c6a00bc5bf813702f60d5c1aa856b016a0c8c5c68077170222cc04087bb15e2160c5bf89e3161605343ec803703c606a2017c02f169211f4357877c805f2dfc43a8583098a014c0bd86770af22bec01787bb00fa07d404383e50c0204e203ec04900a600bc33b858316fe05ec5b384c50af22bec09b87bb0ff62d5c0308635010a2dfc0298061005e01f433b87bb0b0613140bd857915f621d401e8a6b1136152403d864480fb19dc2c1817b16ce13142bc8afb026e1eec3fd8a7514e601f2042ca7711ba0c6c1f0830f053a0aec03283b10e7502062c184c516fe05c4260895a80fb0dcc4a984fb051500be5bf817b00a60a840fa838b0cee2d9c2c184c50af2169457d836b10ea04dc0308b0d160a2ad455c807d0ff602ec50c869b0ec211e439788e9005e113203ec1370b0605ec1f08323157229dc018885903521b7444a406196fe05ec0298009028e13742d8814d14ba07cc0958af100c200dc3928619007a00fc3be858305662d9c37489e30fda1fec5c086dd0dae233c5168ab512261bdc52f83b111d2161450c81f080c305ec2c185fb03521ea440180390fe9014e0bd8b7f0cd6158c2b780530dbe04dc03081f3028e16c40a68039010217ec0d487a915850186029866b0dbe12e41c5882b16aa2dfc517856f0ac615a432a866116ae18d40428037006201f413b831b0a7a150403084ee810b2d545bf866b071604dc02986df097220ac5c08a190ade158c2b485750caa19840bd8b570c6a17ec0d48ad7010a2dfc18d876f0a7a05342a2854102160184277869d0056078c57884550ea5021603d82af010e0b9c50b88ed061a1662040caf1007e2ae455a87ed12821bda03ec031006e00fc4158b810dbe228450c817b002a0abc0fa8ab9156e2ad45ac82e7172e1bdc1c983c502ce23a44a1893b057a212452f407b84ee25c41a186dd15e21ea444a40778ebe0202029c63516aa01242b4856f00a601dc50c8a2f0cd6038c52a8b8080a719ac2b785630ad205ec5aa8b7f0c6a28bc5358137113605c402a802b03c600cc50c8af10f52038c50880f909720af41c087f5029a04bc0294077853a0c54277853c809305ec5aa8b7f0036007c024858300ee15a43ec80e7007a223a03bc07716aa0e2c22d87a915e2160c59a8b7f003e006c54286130c1e1314024817b0c6a039c01e889b05ee2d9c447880303ae1f54097884d1616166c2b586dd1702040c4b884a10701012600f801b0092297203cc55f0aba0f6a03bcb5516fe0024098817b0c6a01ec03b88f916fe05ec04280e680ef2dfc098817b012e01dc03c855f0aba069c03e80310129025e5bf81f5026205ec058817b16fe157c2ae876f0a76025c3af40b18b2206944f5875f01622efa04ac31b0ebd01ee04a807b0166157c2ae853a81cf007c00d82c10716262450c8a850b06186459a8ab50e5903660f9888a818f13b438f874c818b109441a8182816b0d5c1aa875f0d2a0c8c043896e8157175c00c842b110a162412740a58ba6220a051c5bb0c4a17846e582ea813f0d5401b86a501a61a540bf805506d101fe01b86cd01a501d607f803711da034c24188b480d7023407e80d480bf1854181877b083d01660ac816102120b84363405191d22532024c6151509011618a84c10a8a0752020c8e9125e1dac0844039857a22c441640198a2a26743d9400b9016002a00bc79b1701002e3d68236801300245c38a6880131ab400b800b00ea016401b8009008a01fa004c00908ba0f841f289790082034a004c0510016005c01c8afb170e01145c18075021e23a40748059006e007400d80090b3e19ac00c8b31094a0c7c3318657107610b4054804914ea29cc4748b83103e000c59888bd067e017c4c88b0d119e0b8c2e786d3073224043f88ad909fa144a02fc69f037e24ca024cb81009203fc1ce8311056202d44da404580b2005c005800903fe0114005800900b2129418f8b8700be002c0048059065602aa02fcadd131201d401b80090072167c00c800b002e2e1c33186570cd6016c474872b016a044406980d709062a3202cc017001611cc02c805f170e2e0c40f863515f9017e00b800b00b22e0c0748051007200242528bd1170e2bec03a810f11d2167c00c831f0cc6195c062806510761e5c480829d00f601e40358a73170622f402f866d05cd01ae5c0806b016a2624395406b8562249a02fc13f1631016600b800b00322e1c59880750012129418f86630cae18cc0ff8a9300b211744c483e107ca0c8c4bc82a7040600c45c0870d0db62344224805f170e2cc44e78a73104e17e202fc05f0f4613bc0548797048e093415485db0bee11a202cc017001619ac3198009063e2a4c03a81ff0072) (q (ReplayFast.packedGroup 6 0x241c04c808b13f6286402480930122015c0564049970e262450c8b83005236946d1879f00e212d404c81370012077c3c2897513f602140f786ad09de026c04e81910b2602c430c82110c1e02cc03b813b0206012415440b3970e00a430c82110c1e17e403b81e50dea048415440b193f613bc6d28da3096a25d411587d303f2032c0e581c50b71026e4fd807101322e1c4c484ef0d5a04dc50c8da51b4612d406b819d0a1e143420b809a815b1ab458484ef0b72072c1df4057826e2e1c45a85f911d2237c41982e300ad02761ee850f0a1a026e30c81f680e304dc5c38009011a09a45c18029131201b432e8b871312002409b8269170600a40468021102200d44728a19013a07e42fc8b29031607cc042807100c601b46d28da3101a204c311809b0dbe12da04ecb87131201b43be80690c3226fc11e8aaf01ad02162f280850451026e22f81d3064501b6036867f0bca021630c81f90bf100d650c803480930b341438289059d00d60248b8713061e143ac83a3013204dc0458035137626fc47488e511be0a7c408870505c6015e2a286ad0a1a2b641e440358c3217bc04c81370012015c01a85950d321d54034890680af186404c8137010a026c2f78137010a16445c38b29164a186402487850eb20e8c00489fb11d214ac049822b045207e40f5875f17062c1417981ef120e2044065871d1702015c49a896b05ea2eda04dc50917fe141a042c61900921e143ac83a3026e2e1c0048da3033a0214474852b012608ac11481f903d62c144c086ed0cfe035a042c619013200246d1819d026e27ec356825b09de023433f80d680932e1c4c18099026e00243c289fb01221df441c861503f2205c5c18229160a07bc065871b05ce0a9c024808481332e1c52e40978d5a1e3a045ca2f0bde1d643c289fb0716160c262817b011617ec535803f143205ac14f82bb033218640f888e914bd02567ae8b870cf229a4165407d80fa2e1a045c09100122d2430a80d9011629da042c97513f6368c5488137033a08a435687d300da1a2a03ec1f903d601f43f2408194d22e1a03ec029170501ee50c8a1080eb00a403a4077905e00a42fc407587d617e2039cb8114722e0441b8af10a7d0196240860680c32e0c3c0826d0c35015e01f8a1680ab262452b4051970e20bc01489890fc9012e0048b7e808b2b6442e4025965604dc01286b10f29010e4bc8a6a805f00bc5d0403d8a8e04d45bf80510a1500be0318266805300bc213802902da2d545bf8b570c6a00f44c380451312007c010804306f22e7c4158a9f175e118c22f8185012a0192022c4ef008a00c436d81cd05561ab2022c1f501c21d7a021c04310f61cfc3a182e6808701ac5c0403d96aa2d5c014863516fe00f426086ac807b00f4004816d00621b6c34e808d0bca01b406b403d807a20ac4508b8117a61d1c3a482e6808300dc0e887b0807b05b45bf80090302261c09b8323007a1ac413b87330636151c27780e500d21e2c24c84a70c261c8a01ecb7f001205b404c84f9147a1a743d584ff09d2140408787c880532dfc09b80410b2a00f4014854908fe2bc43568a5d0946010c3d48a5b050605cc48689791136200c02a884d07860a7436b8347042a132c5eb404394ba1ab45bf81370082165401e80290a922bc4535853508ce16443e0897917ae0c8c04386d70c0221345c088bd00ad00a6020802f14ba2c345828029170229543568af116fe109c535803d0b2a04dc3e0819f09462afc492894d153603444f388ac80832d545bf80091b96364419685b515e200bc5ab8ef5185a18d474785d3084e35fc0208f1d0956159452e8aff1eba1ab45868a7514e619640148cff1702344432d88430f1217ac5ce8e0b008a0cdc3e080431dc21b7c05584b900e6377a022cb7f108633fc7ae80091dea382c47583371bbe010c77080aa8087175c7ae8ef516fe110c16982dd1d46026a020cb55005e109c02280430f762e040808ddf0f6e1efc46787c114ba2d5c5a386350d5a2c145598a1917022dfc2e9804b11d21dac0208a49172e01d4363896112c6138c34f849703e21942025cb7f1432012c2c98e8f0012372c6c8832d1afe344416d8aff1c162f0467f80f71702210c38080ad0bae16d432c85eb1eba3bd402d80610a8e15141cd879108f211943b682a280c314f412d8321063e0c5430a86fb1d462c04770874f0f7a1eb428a86ef169a1a0c334837d0c7e3bf440e824e809704dc5c084a903422e5c474838915da012c487806b08f21db2021c02f084e2d545bf800914ba04dc7ae8e8f1b9636442da832d1afe011468882db15fe19643e18b57170212a442185d315e23bd45a886350afe1ab455f8073161a2c142c88ac915a6377c07987010f1217ac0298ee106ea286402188e9129a07c44df88ed19fe03dc05685f10a620df412788811dfa2dcc34187ad1d460c7c5d484ef0dda143c29e855b0c2616bc2cf8df504f637da021cb7f005e109c52e813715e215fc2c886ad16ae2e042548635099e0e24576854507361e44231847908ca117c353876d008605d4222405396fe2a44024c0090efa0be43af404595e20554539883710f500be578802f105600bc5bf838b008a26245ab8053009205ec31a8b8100c22e0418d8583098a05ec04680fd013a197407a842d085e0ac406080c3088e113c1c4846c80c3) (ReplayFast.packedGroup 6 0x163442d40678cc6195c09b813903f200a42fc861901021ab45bf8b81008213bc1f380670ebe11d41a14025809605b45bf80b717020f140c081f5026e04e40fc88eb170600a42fc861901021a847478dcb1afe0bb417586251c160fc468882db15fe2f042f586ad1bbe1d6c42180411e3a286414784b919fe262c2c5813b0bae018c27783e7013e096c09b8b7f00821a847478f5d0aea009456c8b97033602c45b885d3166e0c045708ee10b1e124c34180b4813f027c5cb8343016203043af4067826e2dfc02084ef04b6073c04f80c1017a1eac34e80b1097e050408c8169172e22241078a2680c7012c0468067010a018c4e340b781d6034408840ad8f760f2204fcb7f15b21e3c04f84ee81533bd445f88f11dfa0312023cb81057e011a003c0eb01a2254c00340978afa00d45be405f957e2ec4356812480b3025c55f402f812211f405686cb0f42107c02f84fd0f1e24ba003c0f501aa02ec305800717061eec578857f16fe13e409b8591016d001e08280d50176182c5bf8029078e001c05480bb0c162dfc3508137078e00a406a8093011a024407a811f1432035c017818b145617e43568619025613bc3c783e702b224bc524893f157e045c3e2862b0762057402c40a996f202ec025813716fe0f1c01480d501ea047c0938a1901ae2bdc017818b0bf21ab4042869101ca08e40208619146e1a8409b84ef0f1e0f9c5cb819b149207bc49f812307c62afc0a688a50f820f6c30486db015206c40da81a2800f1eec5788121116215fc09b859101ea047c06b802f031628dc2fc86ad0cfa1864072850f14fa030c1d38545073602dc003822304421e4431687f10c120b0c36e80a9034504ae09b804116fd03560958b8081770f2c01680fa815b18543d080d50cfe02ea00bc01716fd01b60568b7e80cf019c036415b8daa2dfa02fc05f16fd056627385b8816702cc5bf407f80fe2dfa035c06b16fd04ee403813a80cb195c03240d980120362094c1f30251020e0048630809f013c0414155801213920a4c00904d5028e051849e828f00246e584d305d504ee6c888ff066d00260048b7e827326245c3407780ee2e1a03ac075170d015602a8b86805300a45c3413390562e1a097ca5d170d04b65ea8b8682572a7c5c3412790f62e1a090c405170d047e3a88b86823b0b9c5c34117871a2e1a08acaf5170d044e1cc8b8682230e545c3410f85ce2e1a084c98d170d041652e8b8681f722845c340f78ea22e1a07ac8a1170d03ce1e08b8681df1dcc5c340ed87d62e1a075ca73170d03a65848b8681cf2c945c340e596522e1a070c833170d035e4c48b8681a729745c340d194ea2e1a061cb7f001207d451e40c185e613d205dc61511c102d633888850ece27a412740b38cfe28ca058c69d0f6102b604380d0813f00dc595407396fe1f043d48a6a80df2e0c3c082088037007c00d82f70ead0176339880e80a30b9c5c3402d970e26240288b7f02f627440f981f50d2a2e1c4338b83005219ac37a890b057a2ae440285f90d5a186458a8a7514e61dd42c1813706d621d42a085430af2142403981270ec21db4316849d148e03045c68031005a2964542405190ea00bc5c088b70e8a2bc4028802f170202b445b87450ffe185c0b0809e80a32e0436c8a391332255411681ac805f2e1c335858300ba02c401780a900de02b435b8b83116220bc01480510bf21ab455c86190eea05ec4398579156e146428b8a510e2a1c6c51889d905cd017602e882515fa00a435b8b8280bb2dfc03780b108be11cc1b586b7026e160c5c1882f005201442fc86ad0c3226343ba80c100ba1ab45fa85a51575017602e8a3c816326245c3402f84ea2e1c01786b7170620bc01489890bf100be35b8b8300a2186426280b3170e18645c180b10f0e13142c184c7005220bc0178b870f9621d430c86ad0b06131c4ca87810f0e00a45bf8a3101361dd41cd8791144206ac578822513be1fa2017c8b109522dfc0378ab915fa2bd409b809b0eea23a41cd8a7302f6254c2bc8897156a145c28c802f150a066401b87cd01a605cc510892e8167194c32f8465017502c641780290f5d027e45b8af10f760652037cb87013e09d45bf806f170622c441780290b9e053405a84dd0b61027e0588b81015211c42358b7f013e06f40e080b3013e1c6c0378b82816701bc5c38b83005217e43f286190165027e0588b81069e118c0568b7f00de2e0c4588b87005220bc06b8a310e2a277420183b10f021e9430d809f00d6083419386c514ca030a06bcb8714ba2e1c4c4806f17062dfc5c3882f005202c45c080a908e211ac2fc86190165030e2ce8a8481772aec3ba40b3898a0d541ab875f016a02cc262835506ae1d7c05a87750a3e05da059c77502ee148421640b1953e2e1a056cb87015a2e043a2887a815b02b4335811f06aa2c52056cb7f0ffa0d5c0568b810e8a1aa436e82a71166264c38b82e6815b19d45c1409b8b0604dc5f6877481332e04688884302f9022e15e88b1072501c6043820480b736442f34057901608da024c5d31d463a3c77a8ac50cde192c2218730806b2dfc02481eb170e26246d28da30bde01c425a8907006a026409b808b001227ec50c86ad14d213bc18a8633013a14f4578853703222b6402d8abf04621eec11d82a880932e1c5c18029131236946d18071096a)))) (q (q (ReplayFast.packedGroup 6 0x35fc1768a1d12ee2f0430c86ad1eba274c4218ddf1a220d742c7804f00320df4127805d070a1194276871f15761e3c488401580120c22008c093036e08a413d80ca801f00940018426801b2e0c014896312ca1b24304827314861b8a005cb7f09520c8c002801508ed000e1c58b7f0006131400380d5073616b45bf858101aa0e6c13e815b15da121c247876d042620b2002cb7f0ebe01c413b4003805a0e2c0038e0b1bbe00246e5800d058a1c0400180350b7a364402a80c080072dfc7ae80071c163a3c0048dcb001a36442da83f1065a0b144bb8bc10bd63c7400285d700061e7404680551a22002c00888850ba600742c7808f00ae003c4f48094803b00240038e0b1bbe33fc46640118ce217544ce87ac80173a3c2eb85f11dc2036475180a4800705ec0038e0b0012372c0068d91065a0b144bb8bc1002200cc00285d3005600740018a190016031c5bf800d1706035c50c8a0b1a22001c70580091b96364419682c512ee2f04421804701ae01ec0478e8f0bae3d740038e0b0012372c6c885b507e217ac78e8ddf12863a8c02487ad110a2b2c02b8cff13d22be40588020808f1d2c46f80ed02ca1bf2005c0d700f628dc10f8b83005217e430c80e701ca1ab40cc84090016250449f83e311561ea43f8400b94321d2c46f870900160142019cb7f006e17ea015cb7f003a34440018e8f000e382c0048dcb1b220cb416289771782175c7ae85b507e217ac50c8f1d1086035c5c180291bbe0abc09f815301c2134403a861901ca0664047807b141628dc06381bb19fe032c57c827315c2268c2c788f71e16031402b800f110a27a4010401d9432035c0714011853a2ce42e98f5d000e382c74780091b9600346c885b507e23c745c185eb0bae0074276871f16e2023c77a85830cde2214008802b1d461eb456580b513d200844798efd16e60d7c770402b8266035c03d8d91000e382c00480351706253c1ae8d7f0f8e0b1a00ec0d71432038c74785d7000e382c0048dcb001a36442da83f10bd62ce42e98f5d1e3a00d46ef808f1dea19bc442801115c203045be4011811e2ce42e98f1d1d1e00142c788f7017a27a404a800f96fe3bd447980a91dfa2dcc770809101b100365bf80071432001406b8187057e1fbc1c980b3026600ac39e8047053a0bcc00e400596fe035c5c18029031a00341cd8005057e001c1e280b30d5a07e42fc8619013500165bf800d0736063406b8b830052001c00280df105a02cc0fc86ad0bf2186404d400596fe00142ba8858800b2dfc006839b001e001407e80ff031a00b40268b7f001a0e6c07e802d001e03fc0088032809b206c003818d054207e45c18b6700662e0c0148967009a035c5c1802900de24fc03d404d853e07240a6878d0ad61f62019ca1907162dfc0c6885f0b061d2c4748a5e8023035c4a0828e801f2dfc0c6803301be001c5bf80a3054620b432a85530b020bfc03e400d8716003414880d513620a72006cb7f005a28640c6838b10be0a9c06b8b83005200c42c181370352003440180fb15ae1ea4578809f023a13140698c1b0f0203840dc81bb0c120b1c0fd812c801b04cc008800f001a0afc02640d396fe024420a40219eba19e44e982ca803b008400e856314bd01f606b807d0d5a2bb2059c0d700fa0aa2051c66105860a8a012c0d30081002e5c1802901ae002c07a8ee10bf21ab43f289d31eda023c5bf8e8f000e382c6ef8145029e05bc6888a2901460fc40048dcb05d6101c5c182f5027e28642ef80e510863d7401a802d079635fc01285651b22016c57f870106ce17242f580bb15e2228c305857f19fe0d7435181650b1e1a0c00c893502d60df41748587070a0172005cb830052035c00580f51dc100ae25c84a91421002e5bf8b830052035c2fc87e513a6039c0728a1900161e9c35f8ad70dfa2ef455b86d712ca258c0168a11097228dc25b8273081222ac30d87f1029a011c2d4873d0fb1002e07289d3080e3db477a8e8f0c321ab47ae8ddf1706001c0048dcb006a382c6bf8025026e0bb42b2805b05d62bfc380818916fa0d9c2e485eb0be2019c00588e911ca26941f381151e1615142c18531142a0df457080810b0d002e5bf80071c1600246e58d7f05da0bac2b281891d1e377c3808aff006a274c012805b06ce17ac2e48b7d026e101c7b68ef50d5a3d745c1800b15b22ac455a8a6d0f1e29f405580dd1e3a0194015874317020e6c254879108f21db41ad400b96fe001c70580091b9635fc17682eb0aca062474785eb0be2019c09f8a19125e29245cb81650bf620040898243048226a4130857700162b841be86830b0e01740a540818d061492015c0070f1e037456c8025100212e459d8b7f001204dc01f81630166067c04084ef13ce00ac22a87f081eb2dfc2fc87e5054e02444d7804b00a62b644978165128a1b0206cc0d90ac1011e0238b7e81ab008400e82ff0ead006647785f5003210e2062cacb0b6500c60188b7e8183095c5bf40bd9dea2ce429840bb8be2122a05bcacb0b6502d677a880b02ad02c657080a8813f12c43fa87f3057a2d6a040c13716fe2b643c78a2509dd019e2158a790915018e5bf8037038e2e5a025c9a1136617e2020c007004b2dfc0258137008205b409c80b717021d6c1e288eb170600a4012865700ce0084046810700c6046c24e84af0c72) (q (ReplayFast.packedGroup 6 0x221407d80e116be059c07581c31a2228642a382c110862be45708683087227a41278ab5156e00e422687ed11d2053403c8428801b0024001800b03f20e2c06b822f007a03a2005c003170600041c58547026a035c01485f90c321ab407580d10efe29f41f38ad901f628644978165107a01440dd80cb16fe0b0406b800904fe02443fc89bc800b0b0c33182a4800300b45bf800300160e2c004813115e20b0406b8b830052151c50c801116fe000c005838b14321f043df86ad002602445bf80071c160024001864f1bbe00d46e580051b22002c6bf838b09562df457080731dc2174c1768a1d0e02025c747858f16e60cb45dc84cd0032274c7ae864106fe190c2fa80b706fa093c02e87c11596003c3db800d1086021c13b80010222344467f838480270024098801f01ae2e0c0148085015e03ac55986db00ea186403140118afe0164356805f013a186447483b10bf2253455781f90465003e5bf8009000604c406b8b830052080c01888bf0db623c40578439010a0df4048824f1dc20172006c1f302ea132a005c02d084d001600180d717062eac09a8005055a01dc35686190a8e1eec2878ad90b6e1f22002cbcf1756109c02040038006109c5bf8005001a04dc008859101d6003c233800a801f2dfc0048dcb001e36442da832d006a35fc1768a1d12ee3a3c32c800313a600445c180d7175604dc2c880531dc200146ef87011eba2bc442180290042043c068805b0dae0d9c5be85eb002a2dfc001800f15e2003401080d10d5a0b8c002801100262e0c5d581370c321a8c08480c3003900562fc807703f2382c2d58015138617c442380671bee04445708cff1a22163c3418385003201741be824e80432dfc001800f000a003400880131706035c5d581370b222bc40a882af027e1ac403a86190d460424559801d80b2019406e839b003a2dfc06e839b095204dc2c8817512f20c8c05f885702221db448780f9157a0a7200ecb670ff62dfc09b885d021a0aec04683b1144e1362009cb7f1706035c09b83c90f821efc356885d00ea00fc0848a19169500465bf80d71706000c5d5800f001a03ac578857f0f7e01d40728619000a002456c80ad0f820a8c1618d911afe382c2ca8e8f01a200543b08b67022603c435685930b1a04dc4e9802905a228640088b7f0c322e0c5d580090052012c01740119dc2004477a871b01e603bc065814d0fb61a3413980630eba17a418f8088802300246e5832d006a0bb450e8977178216d432c86430176175c2e987b317563d74298837d0222093c1ae8080801b2dfc0048dcb001e364419680351afe0bb450e89771bbe1c040018b8301ae2eac09b8f5d13a62bc40148f1d000e12ac705836703120c2432180fb011e3bd435680eb001a2b642ca857f02263a3c3df81c3037602ac03a80cb1dc218643468262801b2dfc0048dcb1bbe00d40078d911afe0bb450e8701065a25dc00184ab06ce001c705830900aa0d742fa808f1dea174c0c486431e3a2e0c5d581371eba2bc44e9859100a63b8401380ab166e24f459c8e8f07361e0401d8073013d00165bf80091b96377c01a800f1b2235fc1768a1d0e020cb44bb8003000a12ac1b380071c16062418486431e3a2e0c5d5800d0efa3b8409b8f5d15e2274c2e98055011e0d7477a85f5004e02ac59b893d16723a3c1cd878100e6165401d809e800b2dfc006800900062e0c06b8bab026e2bc432b866300222dfc32b86631706035c09b8af10052186430785f901c203ac171857f003a003433180031706035c30c807701d600a42fc8bab15e2038408982e30afe2d7c36b82a70d5a04dc2a280cd15da0bcc06d846516fe04dc5c18071095200144bc8a3500262f14411808b029a0eec29c401d803a2dfc01b829d08ca01aa00eca170bd207740cf4011810608ac034801115b216542c6857f015a1ab407587c10f7e0aa45e28075003a11e4081849d0bd22aec01f803704b61bdc14e80db098500765c1800315e2044c0708029057a018432b81370eda18e41f3828501961c3c1d88a19126d00465bf80c3026e1644358850f157618b406780b9033d00365bf800300122e0c06b8bab052e29ac747802903f217e430c80eb0536382c14686ad026e2bc401086570cc600945bf800f0536382c0048b8301ae0a5c53580151d1e00d46c88d7f05da28746e5832d031225dc5e085eb005207e42fc80e503161ab432b86630f3200345bf800300122e0c06b8bab052e29ac7478035001e36446bf82ed143a372c196829b1c1606244bb8bc10bd600a40fc85f90d5a377c38081371eba274c472804b07ce3b842a2839b142a2a9405d879109562df4570858f00320df412789e908ca3c72006ca190022269c77080bb003a1c5c00684d9008a24da008cb830052035c2fc86191756195c3318a19026e00ac5bf8009026e035c5c180290a82042c55d83b5090600444de402b8f1e143c015858d00122e0c014801080572dfc06b8b9709c626f2012c2e300b215fc2a2810b10ba04343c889ed04f218b2010cb7f0006003c00a80351b2235fc1768a1d0012372c196818912ee2f042f580d717563d744e98ddf1e3a0154147808f095612e477a890f0156098c770401d96fe33fc5c1802901ae07e42fc89a71dc2198c32b8003001e0a6c705800917560a5c53580151d1e372c6c8832d006a) (ReplayFast.packedGroup 3 0x2bb40068058801f2dfc03f803708f2120419c400d8c3223a4179800b929a2baa001c001000e294c5c080d710ce295a000c0011702049c39f874316bd00064e980030716000435681350a8e003c001800b17060e2c070800101d60b8c5af8547001a006c17b805f15e1003e5bf808706e214341b7836d00d900365bf82a70d5a151c0218277025204f41ed8afb0569000635680010006002c07d838b0a8e003430c80eb0386003c020814115ae16dc1ed400f96fe000478e8b8307163d740038e0b0012000c3278ddf001607e40a38bb91782372c320837f1d1e17ac09a863b1dc2015406b8cff01321c0455285f100ce))) (q (ReplayFast.packedGroup 2 0x1425c800703d600341528473147228c45c08633052a029c00b814301910036000800505722e0451c4005825e000407b800703d6001423988c517021cfc3a18b5e800b03dc578800116fe001c0048003056a04dc0a480d703d61ab406880eb106e2e0431b88eb0142040400284650cae159c4bc800f1576) (q (ReplayFast.packedGroup 1 0x1402a8b81011e029c00382b901ae0a3c25c8295001223ac0aa81eb13a62bc4213812f0f821ab42b384ef026e143c57680230c3223a400540058002) (ReplayFast.packedGroup 0 0x8b7f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008080820a4000000800010000000000400a0008000001820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008080820a4000000800010000000000400a0008000001820200004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008080820a4000000800010000000000400a0008000001820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 60, 87, 101, 103, 114, 156, 175, 202, 205, 207, 213, 219, 227, 235, 250] 0x40008080820a4000000800010000000000400a0008000001820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j16.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j9.mp hpred)
