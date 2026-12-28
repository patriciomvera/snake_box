import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1646c1298)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21742a84d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x18628c41803) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b43282d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2b7)) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da39471865)) (.fork (leaf 0x13e2644b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d439865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x176ee62a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x20238440861))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021c434851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x114a27)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x19e31c61847)) (.fork (leaf 0xe21a433849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762d459833) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 51 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(start h 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14e8ec)) (leaf 0x1722dc4c839)) (.fork (leaf 0x10915f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c4e899) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15587a)) (leaf 0x17a2d45683d)) (.fork (leaf 0xea19431825) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16626c49883) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61cc31853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1d239464869)) (.fork (leaf 0x17a2844e88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43a86d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x640a813024043084)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14d86a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742681d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13623445883) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da374688cd)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c23827) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x153876)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac31823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023846e8a1)) (.fork (leaf 0x1a224446889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1cc31833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d232463889)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11d88a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744d895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x5702e)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1706d929e)) (leaf 0x1f22e45a839)) (.fork (leaf 0xce19431843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844f891) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1d239c63867)) (.fork (leaf 0x17627c4e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1b235469855)) (.fork (leaf 0x1021e43a869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x188f0a2ac)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a25449815) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2022043f861) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1322240c809)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1656c3298)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba1542681d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19a32c6284d)) (.fork (leaf 0xda1942682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x2bf)) (leaf 0x18e31461883)) (.fork (leaf 0xd219c31827) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x152874)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31823) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14224447889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1be33c6388f)) (.fork (leaf 0xee1d439833) (leaf 0x12589a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1141a1) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1101c7)) (.fork (leaf 0xf21a433829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17627c4d81b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7)) (.fork (leaf 0x1762dc59893) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(start h 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14f86e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x10218428821) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x15a2744888d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0x123816))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e821) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11a804))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3a473867)) (.fork (leaf 0x1b22e44c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e636c69893)) (.fork (leaf 0xee19c2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x185703604)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1ca19431825) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c2344678cd)) (.fork (leaf 0xe618c29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2d452825) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 60 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x168eca592)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2d857) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15626c45883) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3346288d)) (.fork (leaf 0xe21bc3384f) (leaf 0x122814))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1aa334628c3)) (.fork (leaf 0xee19c31827) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0x129822))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x154878)) (leaf 0x1822f45a89d)) (.fork (leaf 0x10c163) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1d639c728e3)) (.fork (leaf 0x340580a012223846010) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b234464889)) (.fork (leaf 0x1d61b435863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744d81d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23646b899)) (.fork (leaf 0x104a07) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x79072)) (.fork (leaf 0x1722d452895) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1736df2a0)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd619431823) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x10c16f) (leaf 0x124818))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844f821) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf21a433865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1762744d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba35462855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16e2d459833) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x18c7112ae)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15229c52889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x14622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x164ec2298)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21742681d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15224444809) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e2844f88f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2bb)) (leaf 0x2023045e8a1)) (.fork (leaf 0xee1a433863) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c234466891)) (.fork (leaf 0xea1cc32855) (leaf 0x128820))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1776e72a2)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1c61ac33863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11018f) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c4778d1)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21c434867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12c828))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x5)) (.fork (leaf 0x1e62d459893) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 51 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(start h 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x16c6d129c)) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842f851) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2744688b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1822844f89d) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722844c889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1161f7)) (.fork (leaf 0x1da2f45688d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x184f022aa)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xca18c22825) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a62cc49883) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61ec39853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1422744681d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1b235464859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1686c9590)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2b84f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ba3446684d)) (.fork (leaf 0x10c16d) (leaf 0xced96242))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1aa324628c3)) (.fork (leaf 0xde19c31847) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da39452865)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc2b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17def42a6)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x105163) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xa611421803) (leaf 0x202384688a1)) (.fork (leaf 0x1a228448889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x5b036)) (.fork (leaf 0x17a2d4598a5) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 52 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1508f0)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de344678c7)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c48821) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e2744d81b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021e434839) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x110a1f)) (.fork (leaf 0x16e2d459893) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1578fe)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12789e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1101a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1b634c6585b)) (.fork (leaf 0x20220438841) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x19222424809)) (.fork (leaf 0x1ee2e45b837) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x165ec4298)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3346588d)) (.fork (leaf 0xfa1b42682d) (leaf 0x121892))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17e27c4d88f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19631c61883)) (.fork (leaf 0xde1a433847) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239462865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1c619c31823) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023846f8d1)) (.fork (leaf 0x1a224447889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61d439863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15629451883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1151c7)) (.fork (leaf 0x1d21a433849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x10914b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee35c69857)) (.fork (leaf 0xf61cc3585b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x4e01c)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16f6d729e)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619c32863) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10f1c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13e2744d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x10d1d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c456831) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1568fc)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21b43584d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x2022043f87d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x18620c21803)) (.fork (leaf 0x17e2e45b837) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1696cb594)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfe17c2b84f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1c23746a89d)) (.fork (leaf 0x13a2444688b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ca354628c3)) (.fork (leaf 0xce18c23827) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1816fb2a8)) (leaf 0x17a2d45689d)) (.fork (leaf 0xda19431845) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a625449883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0x12681c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b43584b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2844e895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235c64859)) (.fork (leaf 0x10a17b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x610a212422843084)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x151872)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe619431823) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3446788f)) (.fork (leaf 0x1021c437831) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844e899) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762d459893) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2b3)) (leaf 0x118a2f)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d2394718c5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e234467851)) (.fork (leaf 0xf21d439865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722a453889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d633c6584b)) (.fork (leaf 0x1da1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1d638c658ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ee2dc53897) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1646c1580)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13224444809) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21b42682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1be2844f897) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2b9)) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1a433863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea394718c5)) (.fork (leaf 0x16e2644b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d439855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d22a452889) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x176ee65ca)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1be35c6789f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021c434831) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21a433829) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee39c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e460881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 51 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(start h 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x16bed029c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x10aa13) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744688b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4e891) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1558fa)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca1d432863) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec39863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1686c929a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15623445883) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba3446688d)) (.fork (leaf 0x10a16d) (leaf 0xce595242))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da39462865)) (.fork (leaf 0x16e27c4b817) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc33857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1538f6)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023846c8d1)) (.fork (leaf 0x16228448889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61d439863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a232462889)) (.fork (leaf 0x104169) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744d895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x5a034)) (.fork (leaf 0x1e62ec59893) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 52 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x150870)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xce19431823) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be344678c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c22844f891) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d239c53867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43a839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ea1b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x15787e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219422825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x2022043f841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x15222414809)) (.fork (leaf 0x1722dc4b837) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1656c3584)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a84d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c23746d89d)) (.fork (leaf 0x19226444809) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba3346584d)) (.fork (leaf 0x1da1b43284d) (leaf 0x121812))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be27c4d897) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x63e)) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1a433863) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16e27c4b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1528f4)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x116a2b)) (.fork (leaf 0x16224447889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023c4688b1)) (.fork (leaf 0x14e29451883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1131c7)) (.fork (leaf 0x1d21e434867) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x87)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 51 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(finish h)⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14f8ee)) (leaf 0x1722d454839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10e1dd)) (.fork (leaf 0x19a2744888d) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x123896))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1822844f899) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1ee1dc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b454831) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15687c)) (leaf 0x10f1bd)) (.fork (leaf 0xda1a432845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x14620c11803)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1696cb29a)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21bc3382f) (leaf 0x122894))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e635469893)) (.fork (leaf 0xee1cc33857) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622b45582d) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1548f8)) (leaf 0x1822f45689d)) (.fork (leaf 0xea1b432863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e639c728e3)) (.fork (leaf 0x12e25449883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31833) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422744a88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23646b8c9)) (.fork (leaf 0x10617b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x173ee02a0)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xe619431843) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2444788b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3446788f)) (.fork (leaf 0x1021c43786d) (leaf 0x124898))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844e899) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219c32849) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762d4598a3) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x18ff1862e)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca1b432845) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x103145) (leaf 0x1e63ac71863)) (.fork (leaf 0x16a2744a815) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e234467891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622a453889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d633c6588b)) (.fork (leaf 0xda1ac2682d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x18622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x164ec2582)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b43282d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2bd)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c31847) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22e454889) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1776e75cc)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619c31843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12223c46889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1d439863) (leaf 0x12581a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023c4768e9)) (.fork (leaf 0x1101a1) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xf21a433849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x85)) (.fork (leaf 0x1762dc598a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 51 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 56 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x16ced229c)) (leaf 0x1822e45a839)) (.fork (leaf 0x1021842f821) (leaf 0xba15426845))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce19c23827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12a824))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1181f7)) (.fork (leaf 0x17a2b44682d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1857032aa)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca19431845) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d639471863)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1161e9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11620c05803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x168eca29a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3446684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x115197) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b635469853)) (.fork (leaf 0xfe1dc39867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17e6f52a6)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x10a163) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a22c448889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61dc39863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d232462889)) (.fork (leaf 0xf61b435863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17a2744d88d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b235c6a899)) (.fork (leaf 0x102a03) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x6604c)) (.fork (leaf 0x16a2cc52895) (leaf 0x15ceb2294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x172ede2a0)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xd619431843) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10f18d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f821) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0x11b806))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ba35462895)) (.fork (leaf 0x1021e42c839) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023f4768dd)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1171a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1b43584d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x165ec4586)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ba1742a81d) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ba344668c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39857) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac31843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023846e8d1)) (.fork (leaf 0x14224446889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x15629c51883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a433829) (leaf 0x11d80a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61cc3583b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x4f01e)) (.fork (leaf 0x1e62dc59893) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16fed829e)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619c32863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde19c2782f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4c821) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1181c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3a473867)) (.fork (leaf 0x13e2744d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b2354698c5)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622b448831) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1887092ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1a432825) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43582d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ba2744681d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2022043f879) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12222408809)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14e86c)) (leaf 0x1722dc54839)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2444688b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca31461845)) (.fork (leaf 0x1ce19c31847) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644b889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2b45588d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x181efc2a8)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a625c49883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39833) (leaf 0x12689c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc35863) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744a81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43d875) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2402803004003004)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1518f2)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac33863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3446784f)) (.fork (leaf 0x1021c436869) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422744c821) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de39c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023fc778df)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2b5)) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ca19422825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1d2394718a5)) (.fork (leaf 0x117195) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d439855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d22a453889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0x120890))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x18624c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x420740c815)) (.fork (leaf 0x16e29c4b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 2 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xebc11b438f876216541d1417982f22f421c5c82306fd0e1e42b885f17c90e064ae8c8112c10dfe4b68967047d0dbe316896d12510d7e217857a86b71be45e643598b3a15ba1abc9d513ae08fa1a7c6fd17990d36158820e869319cc18d43478b3a167c40443438b4215ba19fc98b131e08ba198c56f065f0d4c1a8820e865b161c3ef432b86860cfc1074327979a1024190c08301b50c6e5e68409010e036a18cd07b21150a6e14d8eba862f0a6c75c431185363ada186c29b1d690c2614d8eb284b309646e8430584b2373a181c2591b990c0612c8dca85ff09646e4425d84ba370a17ec25d1b810bee12e8dbe85f309746de42f784ba36ea131c2631b490bc61318da285df098c6d042ed84c6367a175c2631b390ba60058d9485cf0a646a142e18532350216fc2991a7d0b7614c8d3c85b309a4690427f84fe344216ac27f1a1d0a4e1498d02853b0a4c680425f99e60a7412f8ce485a30a7467042cf9796190a165cbc70c6909e65e28278821f2f1408740979792025a044cbc501110ae64fd8c8913fd0aae398873317c90a8e4518acf15390a86122866f132a199a14dceaf00023ac214ac8111026205440b823f130a261c5f2417582ea2f4213ecd191a3609c633d8bd2812b1a4c04a8bd484c736641238d9a84bb36dc6dc812982522f4212dcda7182236a212ccdc50496371a12bcd871b0a35746068d5e8017002c6b98d8280170a8412d82991a8a0a5c69b82951a4e09fc68b827d04b20974131827104ae002c8449087194d002e0058cb484af095c661427184e23332131c26319b5097612e8cea84b3096467d427d84fa342212dc299052e09a413f82931ab2356c6a48d431a6634d46958d231a22340c14d825f04b6338c6728cdf19a60484668429b99e60a6c67742a185320a5c1348d6f1ae235746af829f1aaa350c69a8d211a32300c68d429f9abe35746a38c091a910a7614e8ccf0482334214ec25b19a50a6e3848bce853334e41248d3a852f09a414a8d2484d30a5c14c826904be096c67a8cf719de338c6728cdf19a6046c66842998526341214bc27f1a250a5614a829304fa341a14ac27f1a290a4e67e800319fd09fe68582451a1909f612c826919f1096612e825919d10976131825d19b1098e1388263199509c6138827d210e4214652427d801632ca138c257198109a612c825f19cd096612e825919ad0976131825d1991098e1318269210a420c6514269801632c2131c257197d097e12c825b19a9096612e8259198d097612e825f21064204650425f801632ba12ec2571979096e12c8cc504b6097483f907d193909760058caa84b7095c65c425984b2096c840907f193d096e0058cac84b332ec12bcbc9196d002e5e28ca880130024627800a84ab0024626800a84a70024625800a84a30024624800a849b0024620800a800f0024612800a800b00145fa8006849700145f98006849300145f88006800700145f78006800300045f68002848f00045f58002848b00045f48002848300045f38002847f2f2c5e38be0846f2f245e28bde845f2f1c5e58bdc841f2f145e48bda84072efc00541fd977a002a0fdcbb9001507e65d7800a83ef2eb400541f39696002a0f7cb49001507ae5a2800a83cb295400541e394a2002a0f0ca4d0015076646e800683af236c00341cd91b2001a0e4c8d7000d071e46a80068387234c00341c191a2001a0dfc88d000506f644580028377222400141b9910a002a0dbc883001506d63c3800683671e1400341b18f06001a0cfc781000d066e3bf800683331df400341818ea2000a0b7c74f0005059e353800682c71a9400341578d46001a0aac6a1000d054e34f800682a31a74003414f8d36001a0a3c699000d051633280028287197c00141418cba000a09fc657000d04f632a80068277194c00341398ca2001a09bc64f000d04d632680068267192c00341318c92001a097c647000d04b630b80028257185400141258c26000a090c6110005046e30780028233001c3068004822f001c30580048227001c30480048223001c30380048217001c3028004820f001c3018004820b000c30080008203000c2ff800081ff000c2fe800081fb000c2fd800081f7000c2fc800081f3000c2fb800081ef00242fa800a81cf00242f9800a81af00242f8800a81ab00242f7800a819f00242f6800a8193178c00440bf8b660022059c543001102c62a08008815f14fc00440ad88520022055c427001102a61518004814f0a7400240a585320012051c297000902861498004813f0974000409d84b20002046c25300010206125800880f7091c0044079827a001203bc13b000901d609c800480e704dc002407182660012037c131000901b607d800080d703e4000406981620012033c0af00090196056800480c702a40024061814e001202fc0a500090176051800480b702840024059813e001202bc0790001015603a800080a701cc000405180de0002025c0670009011e0318004807f0184002403180ba0012017c05b000900b602c8004805700bc0004029805a0002013c02b000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2f3a0d7c1a3035d0e9e1d28c31074d17f602d8067074517ee4fd8c67140515ce5ec8579183e15ca0a3c147179d15de2bb8bd88adf15bc5ec45f98af22f622fbc80b17a917d64038bd48be71f8c5e945f18fc22f4a2f7c7e717a517b64048bd48bd720145ea4007800e221a2f4c0011121179e1288b4c8bcb001446f425584aa179206fc0df1799178e37a8bcc8bc31bcc5e645df8dee2f322eec2490d55025e04a809684c3000413045db800619622ecc24d14ad10ae126842a8bab092c3c445c9848a01f206cc0d91799038e0718bcc81b7036c5e640dd81ba2f32070c0e1179900ce120803282f705ec5e842a5800a0a922a2c2510a8905de0bb8bd08b87091c3a941d583aa2f52127c007049d076e0ed8bd48b8309545dd400980122f022dec7df17a515c62b88bd88b731c645e745b7848a199a2dac71d179d16ce3898bce8b631c6c5e745af8e2a2f3a263c717179d130600485ea85df13042638be285bf2cb42648a9885270bbc16f8d8f1b22095c5e78d731af2358c149848f9a8e1b2c6a442df9ae60b7a161cf6f091e3dc215ec2bd0586083a2d6c5a9024e0a7a2d3cbcd109a19e41ad45a393f232144ff459f9476238c4b0459793c6279c5f245598ab233c216fc2df1af9151e2a3904e8b2b151c826427d84fa347229ec53d1a59164e5e986770a572f4c40a87e28a3314ac28c8be2863b3c8418e8f228b23396440c8e5a8b1b28dc5e74589800a08da2c3ce9504723a4a2c0ce671cd2396472d8e4d184239122becf2112de3c8a2bac80317a912ce14784b28adb049c258456b8c822f3a2b3cb1909f9159619a83f506f914961bf8525047d05f60be8bd08ac719c43358bcd07f2036a1acc35917b1158629484ea8abf1e343c9822e847308e45ea887b179d1576111821489a7088c10a83b1835a06ac10742e98d221c4a170c137027a248a16cc7950f2e08ba14fc52f09a50a66120861a852f239458b892c84d32f4c3f38c6d0fc5098e5ea876f1026201a12ec995132208ba12dc3b1075a2f8a12cc9fd191a27e2005c25b0aba096412e827f1b6a098c17082d9001609a414b82991b2a365c14f82e91a92351c6c38d851a32346c06286d117990ba66908d3505d235246c38d2b0e022f3a174cd431a6235046ab8d6b1ae635fa16cc2d91aa20ba412b8d6685c30ba412b82e11ad636040058d968abb374c6ee425b9bde37b42ae825b1bbd157613f8db105fa0c14178cdd31bb509fe178855d05be360413f82e11ad915766c982df1ae635f216fc27f1ad2359c14f829384be353213fc25f05b2354a12fc2df0aba157c13f82930ab2097a2afc27d1a3d157629e8d2e8ab32f3c676864119dd155e75080071d45155676d80051db9154e77489031dd5153e5e78fa914923eaa2a5d021165e407a2a3d04b099241222a1d06b04aa41b2173d073001241d2170c2d91aae0b9c29e82971a650b66170854304fa0b622a1c53d1a6109f668c8d1b04fa021c5e645419d9e0a4476641d383a62f5229fc11f030605f229ecd29012a34aa29dc8ef142e1894492440b8c5e285c2054539847e092411b4537942e18bc47489248a4f0a2415e82608a4b22844964523899215e228bc81510260dfa287c97b17c9142e4ac89630c7a13c411f897317c914164b1895d038218f411f44f192e213c227fcb3516262c1a27ecb0919162c0a27bc7e517a513c64bb823e89db2c6458344e98d5e188c30d44e791ca2c5c58344e59ffa13147ff44e3953a31f454f44e189ba20941ed44df8fba2f4a26ec829105a0dfa26dc333065208da26bc091046d07760ee8bd489ab15d45ec44d3851e12a2268ca6314ca08ba264cb8317a512ee5e78717029e12e6391823e896f1bec5e641fb91ea23ec11741e3897612f411b41b983c606e40fd8be4895b02d405c820e88a31144227820e893b13bc27c8be2829f2f3c38b814f0e25126e0c58bd089333ff45698ffe892712cc60a84ac884b0ce4212449191d208ba247c9e113ba08fa0ddc935037624a2246cc1302f512161bf8928890329c4537822e86ab0d541a586b308d111fe475892488fb382c710447b9476281223cc685101111de62b871c888710bc221447597a205fc60a817888e30f6c4934147828e055438c446fa066094481a4455942e11520ecc15303b10f9e11a83e688db10d42bc446991c62802233cf6f076a3dc2231c3390ae9025604a8bce88c33d147ab445f9f6e09347dc4453a0aa114a22dc43f0add116661e857688af20345ea445591c60f82200c40120bd114e200905c889b2b345658be4888b23b449244438b0a15e221ccbd10942125c0bd41af97aa06bc5e9843790262032218c943127a249a214c6d30dba1c62213c6ad0ccd10962c2857288430de4615837a883f2f44294817888233ff425f8ffe881724946418922880b277c5f24401a0b2094c82d43ef87de2f3a1feca170d6628fc1fe43ff942e0f821fec8ed13f90fbe3898c610e290f661ec8bcc81371e4458440198032026a1f3c1a3042505fe0bf8bd087c31acc1eeca3b13f90f6e4b4896b17c90f6637a8c610de507660ec823e87af256c641895887ab12bc61884b087a323b458243bf8ae62f621decbcd142e1af437a43b9855a0a9c10743a197a2049c2908174869b0adc1a6439d824e12a21ccc2470eb61e343a943958436307c10b43918766) (ReplayFast.packedGroup 6 0xec23a1c92718f224a23a0c37f047e228c14b473f953206c4550473b962e1cce4538731924a04e4496471d8c561c8c25b471b962e29640e54719979e1c8434385b88e2f13d42b0468d8d1a16da38acbcd144618bc5e6867910ba178a110c22104620e520abc5bd02ae13da389cbcd0e4219cc1ad41cb8d5a1b8a0e2c6d317a902ee0e281cb02e902de05b80bb041d1c3e59a8b0f16151c3605b80bb0d391c2e3b28ae3152d1c262cd8bd88e0f1dbc2fb4703967a002235ac1a30d691c0659a86fd96222c2a37dcbcd007a03c406e46f982b6303c0b046f784e60ebc1be46f5812a16ca340c37f103a1a02079c0f501e62f8a379c62505311bc604a85b28ddf225c45885e88c4f189c14c444b88962f62376c24b07211ba63638bcd109a1c843398a1706b505460a881630b7110de5ea876f086d1b9e11f837f1172258a371caa1153e228c3b2823e8dbf2a7c0e48a98889b282450a844c8dbb1d942f846d9913617a236ac84b0f22211a369c685102a1b4622b8c6f0bd912ce52e84b28d6b02f434b46af831a064c1c846ad959e2b4411f427184e22f320eecbd503b630140ee448d97a212340bc46ab8f222c6458644b3913a12ca11ec05d046d08ce119823d17c51aa634f869b010a1082353c26704c11a9601b80bb00651a8e14682608887110c5ec406d80da01ac2b746a1908e068c4398bd483532f642d0856f034f06a40d3820e8d3f060c0c383908d3b1124223820e8d37060c0c382368d33246c48f8a988d2f08d4111821c8acf1e442b34695807200ca349c6bf0b6d1a061ed881b06fd19fe45e85e88cfb119c7be40e3979a038c60080dc8cf72f340758645810a037a314cfd91fe518667ec8fec861b3f2c7cf830c8c2f3dd47c446158a823d92309cf4b1ec918467a58f5e8c1f3c9c79e42d585aa3c42306cefd1e21155e77e8f168aa7155c2a9460b9cbe39ca304ce5f1cf1181e17f8e488c0b38cc72445d79c66393a17bc2f71c4106860d08dfc8b0f378c6fe4579834237da2aacde31bed152e2a386191f15151e2a186171eed150e2a086151ec115062a086131e99150618486111e7d0c2617c85871e510be616a85551e250b562a082d505f20c2476245418a823bfa16ac53905aa183c74545398846183473a44238666182c730433385fe182472542ff85fe181c71a42ff85ee181471142f785d615e470642eb83420bfc6fc41a185ee0bac6f2407d848a02d404181a100f90ca6199897512fe0ca429c4243976a191208ac24302290b3621182cc8117175c045425f84be18a214ec25f1af20a742a58d8c85ef097c17b85431af511be23785468c4311bc310461b8c361882338cffb201d199e7fc900e8ccb3fec80646639ff24032330cfd31fcd197e7e98fe48cbb3e5418b465b9eda3e0a32ccf6d1f01195e7b58f808cab3d147ac46539e3a3cca328cf1f1e65193e78e8f348c9b3c7c79a464b86063c2214dce7f05351926740829a8c8f395c73546439caa39aa320ce571cd918d67148e3e8017002c70c46318016385a314cd7905ed097e314825f1a9d18a66a58d6485cf418c1734305a0c20b9a17ed06320cd0bc6830906684ff09fc70042d184fe37fa005c27f0016380a149c2d11bcd09fe31482f1060a0bf4149827f1b6518a61688dea8c470b446f442e7a0ca0b9a200d0570801151e82385468c4341142a34595a086165230ed0410b2911be80e846e8c37406c2374559a03215622a7d0170ab114f6809853c862f3e9c18b43119f4a0c4222fcfa308be153c7d8445f88be3efa30ccf730c2f3d7430acf490c273cec308cf250b0f3c3c2aac5411df50c0e765830286033b2418042fb9d8e0bea2a9cec305f1150618485530aaa3b042a08ed08aab155476f45538aa63bb214dce9105350bb674782ec85bb3a3416e45579d120b52184c60f0612155c74385871d2d155e2ab8ea48c1f39c4306ce5d0c17391c304ce310c0f387c302ce090af337d417fc2eb1bc10bde6c5829c85d7152c2bc82ff05ee36ac6c482ea8af3374c6ea454b9aee150e6a58d6084fb337c13e431999ba09f2173c31905ce150c83842e785ce41e218cc3190a96150c837454b85ce41da237c46f2062152c813446f88de40ea2acc559205e152c812455988de40e229ec53d205a152c811453d88de40da18bc3170a9e3ed218bc45f1f850c46188854f1f650c4622f8fc0861b0c342a78fae861b117c7de430386060c342a08ed8861b155477343038aa63bd2180c3010606150476b43038aaa3b92180c5531de50bee17d83010a823b52180c5551dc50bee2a98ef085f30be417d85411da50bee2aa8ee085f3154c777429b85360be42c38e9e85f3155c75642ed862e0bb42c38e9c85db155c75542dd86220b742c38e9a85bb155c75442d5861a0b542c38e9885ab155c75342d185a20c0c1498daf05f50b466e98dd8853b0a7418082f905da36b214ecdd31bad09f616e853d04fa0b5414e82d10ab1149e3b48bd28a1f29245e7450b9022205440b88130a1622e411f863d12ba13c4287433197b2166c19844b3800223cc45f88908867166c25941098002149a081c24708660424081446d97b21614236442597b20ce42c28425183e15e2301c42517b113a612084e88c030914049807c8bff0914041833b00f906fe1238123020506ee0df81ba884f091421344298852))) (q (ReplayFast.packedGroup 6 0x24c636786cd045d09ce1398910923f28645068378923b149c54b4917874a30b41d1491186fa30041bb490f849a2f92486c8730ae909c642686790bc5021e0438270920f13ec483490990aa000c11b490780860562482c123095123f6001823e9187230c2f4427784ee22741ba48e791d21b62023cb17104d00b6023802d02f5238650c8a0d06e9237e56a85e48e633cac2be41cd925a1cc40e647b9914e2c5c496873b039b073411f468d8d821a320d2c7b9034a2f52030c0db00c2037246ecbd903460d0a46dc335017a105c41c44b98e4212e2038c15900e2056a46ccbcf098e31742d848d791c6235650b89fc91a70cdc14686a691a302a411b47dd91ee1f72467c0930bfd23366b98256919718fc31348c991360b7a1b9c37318760dd23eeca3b0d8e27e23cdcbd1023e060c0bd4769849608fa18cc3190f361f747988f431e561da2149c7571be62f446ef87cd052637ec707475386321d4a32ec79b0cb90c363ee879b061914f618c853c88bf1e6c22f46238eae188a2a9c79d0aa50bee3ce82fa88471d5c13e84231cf10c063ce83008c971e7432542d18eae0b42463c7570525068613e8757034109fe3ab827e8a8309f43ce87570a823d7a17cc7570f3a09f417c42d584fa1d5c3ce82d48c0f1d5c13e860686671d5c13e83328a8709f43ce87570a850c2613e87570f3a0c2479e457984fa1d5c2bc45398eae09f429c48c584fa1d5c2118e7285ef1d5c13e82f685d71d5c13e82ea84af1d5c13e825685ff1d5c13e82ff1c9d18d600586348c2b1d5c3ce827d0c29186e18c861a88df0c642374621863218822acc3190ab1153e18c854e8cc31f74330465f8fba197a188c79b06210c5e3cd8f97062d23063ee8fce917f1f747e848b7944a170245ac12703b522c62c08e2d1c6d20be5878b1517c920ae417882b047d22be5e987b1115b205413443299e420ca479148ab855e0ad410748a59b0e1ca46c247e79e8e119c3f341d597aa16a409381d4914308d410c489fa012402c24c8fe91fe12266452823e912b3ff442a8ffe912709f43ab8df305ed224651a8a04911f23bc50689fa8c7318e430f8298911b2f4411a812702f90c7618e8f151dee3c02445c4010c3a114c43d48898bd631cc2ba488791c2239c11747b98f722f4a442cb1f0ed9220e40a86850be9220620b8335073d21fe36586b301c514d6294853511da21f658b8b0a8c63227454c400b8eae18c400587cd1be1002e168800a8fbb3f142258fc68eaf369c2938da886331d5c5e8427d84fa1f745e6863306311e6e7cd8f990f36289c5e6487ba0d20b9a437c6c10d1616da435c05b00b2037a28fc51f09d521a65e680b9044600dc06d4861851e147c254444397b2166c221485595c62b8411f4853880610345f147cf88260fc237bc7cf0dee08da428c0950d220e8a421c50f146e0ea2298c5310a422c2a41ec8a3125a075c54b483987f20fc241ac28f082e0ea2419cbcf10631b04362822e890308bc2408771073120b61b5836701bd04ee01b8032826704cc09d85ae905328641fc8a008243048408d85b2826316e409885b2904f08fc37188a303ae24b238ecbcd0e4618ac38e882598b2177a411c7250e4e2f9238ec71d179920864048c590db912ee5e7823f0c7a12ea40fcbcf0e421a142dc481d806a0124019481b97a6042c08987650dc606d427b480f8a4213aa406c17302e212c2213c68b084d202e5e6885d0c5e0f6236ecbd310261b72404cbd310261d9427b4807918a2b22402cbd1024e25844b1856b0a6205d2401c85910c60f6a0e1c92703862492400c63300651ffe5e8804f17a214bc0938174833f16f40cf85f28ffb0a2c13047fb84da2a6458b472d807600ca03fc08f00fd1cae396872b17c91fe631e8bce8eeb0dfc3ba823e8fef12a4258828700ee08da3b4cf411eaa3d9c3b447f586fe08fc451892c8f171e2c49647f3846a084a1c2c3850706124a3f7c68507dd065e70281971c0d1fb672c881f1cb51fae5e988150cee0a722c5c58b04a91f9e7a784799ec63de214ecbd30be231a42f9425f97aa0dfc28b847884af097c12b829c83df07bc5f247e5810a1a6a3f1c0450c5e036a3f0c6690be11f7e00183908fbb0c64022827c807f037c06d85fd007e08da3e9cffd15c63ffa3e8c0df007e036a3e7c085076610823e6ce050316381a1e0cf6f07823dc23e5c2370d3600f437c47c59fba3fc23e1ce2f1c6d1d562af87548f7f30c425747b79cb2208472d41998bda06642ba47af963e2c0a3d5c28d09510b062988bd085770b0415d820e8f4f2a142de47a592ba31fc4af47a38c7a257210bc223042d1e7675e88a91d7d1e6e7cc840f1f351e3e4538aa28eab1d542e147698cb619f432e8f910cbe0c443b4477f90221dfa3c5cc5512551c1e5ea88130e0d1e2645382968f0f361c6c280eb01e208da3c2c28d092506c60d884f68f0708ec29684c08f03146c5f1477f902e2f923becf671ef901fe03f85c88ef704dc09785ae8ef30dfc11f88b712c51dde40a85f08eeb228c49447738ebe08ba3b6c55f16051da63318fd10ea61d867f0875d9fea40223adc8c51676258a1e5c3cb046d1d5e814853120551d4e30d854f08021874178845306091d4609a813d0b5d1d3e45e889b14c617a23a6c815047d1d2e40a85dc8e932cd42f3474784762f8a3a2c2c10576) (q (ReplayFast.packedGroup 6 0x123c17c860f135e0c22445c6af0c42222a54dca4f0492215248ec5271536325448e4ac195a6149c3614abb958202f410682110d922aea564cb190f222c0a563cb2f02b52b161c88850958302e405a869d17b128fe2d48a3e95772f3c5ec859b0ade0cf44e74ab9947623dc4fe4ab78c0a182630482dc956b01e411b46d590e61ec436a4ab1805e012c23a4aaf883a1302039c07700e605824d7c9af1e191abe82885ab20a516067298580831f1abc0c7825a90330d6c629834e836306d40d842e1903207b45ea413d85c204f4643892a955b386c0d28e1c91632f547228e5111612a065ec8a810add2aae025823692cb3df44cd48f9929e3fd2479c8f311f208ba42dc82310b6259219dc60b0aa501f6049833b00f92a5672c81e91cb51cde6c38d850e721cdc5f24a93845e261c2f448cd919a123e2478bce949b38e47268a4c88c716842314a91941a2a3e12e85fa9513212c78c499b93ca266a475c8eb11e208ba543cb1715412a0662284d493a71a444e94a7b8f82105c52d4a7981e6131a482c69d051e24120dfc69d037d29de3ca85c294eb0b747318e7689b73c8426d8f228bb7176c11f407580ea08da3cec9bb1fb91d5e41889ce8a8f1f9c4dd445f9422117a0cfc52b033d117e33c89bc84fb28a422f87570f3a09f42a38f8e85bb28a416e430394520c0a2a9ca290aa50bb651482ec8c9328a4324429b94520a6a17cca2905f10b5651482d4861328a418449ab8d6626aa539c237072209bc1bd482b8d66285c50241dd94e620ac40981dc94e708fc415881503b929c659d8b0a94df08d410947e586fa0de413787e494db15fc2c1895a80df0a3c219806f0951067601e819d12a509562c182548fe7173c3f94a6b979a00f40714a6983a2073c0ba4a6780aa015c0e94a618ee204a449b8bd080bf0ea402f839e94b70fd419a83f094af0e043fc86e694ab1ac4426884694a729942de47c39cce16042c887c294a30dfc292862d0e85293e26684cf046d1fce4508c070fe525fe790897f1e4529367328e2d0c0924262678908949728344718a029493021c2f84909899a2422520c9310b4528fe093893688d328d42344a3985822cec1ce4a2d945a170a519c6cd05b128b6094877117a214bc2544a2b8a5e0e72514ce85045a3a0a13fc27f1be637ea512cf39067a3cda510c6b90de5287635b82a094271cbc39a823e93bb1a4409840a38142028c1bd40a98152029c1bd4321979a083c05b832085030a041304067810a0364033837a873b16741ce46c3953631ec54f46bf8d7e1b0c117495b831206145f148c1961631c458048bf9bbe161c7078e110f9a37c42aa476d84ba256a392cb9d0011067e0cf823e8ddb21cc35885b8880b276420246d3979e21c439285b489d303f42744195a00a15620c7c18f032a0e42274c55f09d1191e58c876c8c83191c3208e591cb639447228c211c851a0621d85850ae519864808b028cbf04f409a85b087af2f54369838106fe1a043b785f715722ad41eb42a383961ab42648c6d17022a7415188a9047e1bb41be4317862e198217dc3170cbd0b7616e82fa85a30b44709427f84fe3852330c8bf0cc1152e45f8fe2861b117c7ba8f8e86070c343ce827d0eae152a180c3010f3a0c0c785486586023c1a425c3011e09117e22f88c086233e4c18847c181822772365c6cb179d08b65e98865045a2f32364c6c9179d1a863e0879110961a824efc01513bd26ce08089b293e7105c2878a0b179d261651189f29107220c5ea482190422f4a3dfc17102e61efc406426d84ce09b458b892c8ff709ac3fd474f91d61d3a35ac5d10d691a5615b86948adb16742b640fb820a03ea3b4c44713091a364d0868c89b725d426d897f0ed125de7fe8fff09ca25da341c7b50cd21a0c2db44b3932212ca044c0870111161e3118586941f08e443983949417284435989fe8c8b19145e648ff866a20d2444c88917a9145648088ff045d045608a8514940f2c7c0e149f5914e2c5c49249f38cf227a24f8c62b125527a64538b81137927967c8831093c3013c01949df8d3a1ff24eec0c3041d16f63af85c289bf2f642e884d4887b2dfc2e040e181c2301c06c443b887610f4107448197a6137c2de40fb81fe03ec3d984808cbb197432f4279915209e24edca5916761aaa4eacf79137723047c6845e93732b647ff4397872e3d6a44fc9b913762a62011c02300421e1c5e688a5179d21ee7ea8fdd1fee19c430d840110f6114c30e889f0a9d273e47b8a3b13f126de47b89929367134444e85e8935f3c8461c8f228c2f185c18648ef91fe0b62248c8ef092115de5ec8571187e15da4d6cbcf147616ca4d5ca3b142228124d4c16117f6057a4d3c987045e23fc4fc468f8d6e19ac3da868e934b1d9c58c8a9889bf31cc26f49a397aa390c2c88e4d1cc5267e29084af186224d24cdc54f0ec322fc3b04999a012153a29fc53f17a1264e5018c6313f1263e25480a5096126365e988130539261e4ce89a1045d1a3e4d0868f0b6d26161a2897d84ce0a9c3fe45819cd216047218e4c92f70864603821292f32f3442e89648883110435147ed841e12b401947b78fda1edc11f497789962f8a4b2cbcd142e18bc2ef495b942227ea4aace591056396a4a9c22302b5253e45f8fe09287213c59485c09283309c1bc49378a4212a249ac5210961) (ReplayFast.packedGroup 6 0x3612090cbcf0d22290c09084dc8947128c24b856e8ae3311c2b8467f94c619fa5e5c2570aa92f2678c8af99e5e29ea237c34b15f1114e7ef8ff12016153c23782f108a60c125e3c04307f6036a5e2cbcf14261d3431e85ae94ef1d342f847c79b0e03cc6c245e38ea63de42f190088eb329943e387590ed629da52ac7b114a92be62cd856e8c1b2ddc57c897f0c1a255419d453d9fbe3fc4805854f08de0bf4173845388a614f4802900708223f5430c4b6d9dee2db25e1cf691ef92efe148849280132e7c0044b6d8aae15f45bb4b5b973e1c0a4b2cf6912c92bce7fe89091ffd2bbe3b48327041d1abe2a586af1fea1044804867116b517563b285d4920b2f0c7ee47e588121f92009c013001e2412033c067179916562ca8bce837f06ac00981be8c9303e45b643018c920c0214dc29b0601192e324864a88030a6c32542fd88020bf2178c40105e11956577865495e32bbc7aa4a7b95de3d4a168c2d115e509fe13f8af285db39f41764a5f9c222bc223bc477179d262e1548a7a86ab285c1aa46818d022f6233fc98b0cfd118e2318bd88ddb1bb45e744e981f213a24d9c0fd13650b2648182c88cdf2654337463794be18da505c66b1415206640c8bcc827b04dc09e410f8a4e043a2a9cbbf0aa52f0e4dd86131ef12ea66c38d8517521e1a486cbd50d222432462c8c50aa52c0647b8b00908f1ec44234bb783a601740ed492b9cc61822211cbb714990b7621182dc84e309c45e649239256321c4914bc197aa1dc43d985f48eb728d43ad4b1b825a08ba4dbca35136d1d76331875c887b288c58d843c88fb11f42eb4bbf9c5a231221ec8630879280e50688ed14052ef651b883113fd11e623c83108c03021c3004b9197222dea5ddcd5f05f105760af8bf702b90a4e1498af0917f22fc5784af99e5a2be2385c14f0e160dfa5c8cb170f2a1e5c4758b9097732f34021822301b92d1e2e88b4695d71e5c57582d8976f2eac73145db8972176a5dacbd11be61f3417c4bb391561cb25d8c41317c52db607f8b6c975f0714383823e975b31741314bab8b223912305c60b0aa52ea60028a12974f1be40b08527153116264bd839501720ec20f6cbd90346174454041e99cb2396c4aa81ed03d21622029c05301b52e9647b8b7a9747152c7fa4b47882e0aa45a34b9d8efe09a2167c56b059d182e5b2860a8c6f1ecc31b4b9b8c7a23622f1cff50622253a1adc35b0bc52dc66ef8bd11be61f345b84b99895a1572398caf90e612e5e05e855c972b3c545bb4b93889621f207acd8701ea36125c8c4d116152e3e50688ed13f50c66786857d06312e2619a825b075107060eb81c0970f092c11b4b859cf60bb25c1cffd149e3ffa23bc4bb097211da5bfce0f15e12dee5828c95160119be3378b6a93bf0cbc4ef820e96ef3cac57c4b758086254a18fc31f08550ae6506893105712dce15586ac96e3155423e4b6f808a010c4924b6d8d6e1db25b5c7b510dd0c5618a82a48a4b288c2924b4f91ca2d3a5b4c76f15a21d9440985d496cf11f471c4b6588fa18122dac39109ad165634285b488a716542294b639e063c525b0cf2b15f23d3a5afc8a7150d0c6678a831889af0ea41d2828309ad2d7673b82dc91a30ea402f88d096b7153c4454b59851209825abca5910f914e629c855296ab0c445a9c663129e1d763ae875289cf2964273452586fe14925a8c62b124d2d3e52c8b3b10f92d367fe8a9b1ffd2d2e7a88f6308ce3de25a4c6c714762d12129c25312b518de3b885bc89bb1afc117863f05310e2e26e838a8487090c31b487b90f6083a5a3c34b07f602f41f84b45941a23b45024b43914e2c5c5c08a988c1f18343074b41817a1b2c4e78bce966f217c2e04b318f661ed411742e19cb20b8472d4b2b979e290c34885b886870d2c1a14b27847225ea592c76709012c8e47b8b21947628021adc13706b52c4e5ec859b0d462c461d8856e8cff227433f466d8cc6253c3364aff8ab2222a57dca23114e2492522cb1711ca2c32004ca4500112b964c48ae4955b288c52bc37f0f1112ee40f84ba8e87044425d466d9fea3f748048ff1032a222a213c66d084d07060e0895e8b6b045c08984b90b6a315c40f45258e8618ac29249ab91ee26aa45cc8b9047d0b5616a860e86ab28ec1aa4a2986fe295a4afc95f18ae258a512cb811041086610f82310431282e3da842683df262451a8a0083cb07940f74973902a204c3bf8973047d21ee19781088c3b1874229448f931228dc505427d944a2ab4247827c860728942478aad06051abe357887a86332894357831891272ab424788928ea71abc3a9460f944a183a211c48f155a108a32aca250ca9118651284608343123c0d04541944a123c5568a290a810b562478aad05a9181e2478aad0c0d0cce2478aad0665150e5128aad091e28a42a14579891e15e229cc48f155a14e2462c48f155a231217bc48f155a0bda175c48f05d5095e247825688fb2ab423e42ff955a123c17f4635955a18d2005caad001638a47204615944a2ab42478a290c291006357840088a71abc2294af9944a3d02579caad1c4d2bc65568e2495df28947a14aed85b22c32575c1fb13652b9647b8ae4917322e43738c5712bd2b9e23b85b889c3290c31e8778871713841c583da8e9b204c3a64ae594221af444843098d7a211a17ccaad144a)))) (q (q (ReplayFast.packedGroup 6 0x187e30f863b05311d4e7a78f690cb619743318c550ea5230e5e78239046a308c2d944a1894205d233fc9bb08ce3de22bac8f50cfd15c65ec857109a90dd609481270ae9034e06580d306e9171e2e388c2948f19ac40c4a2198a624b2461c419098113d627a833917b113d63c88bd109ea04344618a210dee28641fc8975179d16662c78598944316145ec48c38f222f441118bf8821b04340c1815c8ec7045c08984dd179d1d563b18ae31545189e116884d04290b461688e0504fe231c6ef8c191c0d1446597851085972f3402282ca8243298c0904151979e0e2c1bf8a4702a10bfe248862685bb0b745e940ff81fe1d5217bc2f705fd21ee17b8c48860b046418246fd81f22882246c48d17a117de52e88c28a0f30045e642e985d22f3a206c40d10f511be5e38bcc88b311bc5ec435390e629521a8cbd908b215ba03fc353035a02d403f422b8456141a0dfcbd517ba17da084c3510211002643c8008801f003c0df43c187823dba2d4cbb117110fae00f801b03210f9601280210321027e04f8bce86c31b1c3748c4b0e3506a659986fc813f16a463481a917a20f7c1f583e507da240c5378c6b00562f642b784d50d3a112c58b8b030f2a1e5c0498a3b0b92233c1b08bcd074e261c415409d813a027c2544c6b87d631a41f2890317b22f4409385a90ade24dc160823502e931a60d18bd8969309745a441a9858e0b141f583e517b210fc0d44c67967629124bfcb3b12fd148e2d5852298cb092c1614867826208fa03ac17d006201d22e0c8670b812c6e26487fb0ebe2f4a3ebc4350e2d1f563eb87d5103105be0b78b1a879722a41ba43c19ee20f041e54687979e12e411f86870b6114ae2958bd298c7284c2d74bc5809a05e2379c8131789121645484848d731ae43798625086110861bc842106f613244548b1715311d563b587548e830dfc4728b510e81317e132828098a7314c494452b8ce614aa510c8f105b228822efcbcd116e177a62dcb3b14b22302018c17d006205d2582c6c7147609624c1c98316092f7e1d98378967f21cc59f8bde83db2f641a581ec850b0a1451547af8f221eba62cc9a1136d31568048ff5129e2794628c4671ef9313e19b826706f531365e786bf11b1230e44d88c298972f3450b871c98930bfc5ae4c4595460a4425f849280d31f441c8406380c601a2621c69f0fc931064c782368847060c0c3869b050e108a0afc5270ece057a61fcbd510e622220abc157036208fa222cb17088930f607988d88a0f10342834a5187a2260e64c8b029303238c528444f97b2166c34e8572852b260c4c082948213113c08440e9979a021420180e901b130ee5e6840900c130e62568c38951f14545474c3784460e52612c20f0772278248fc8ed11aa27f45e68085123d25066128bd086ef25041bb406980d2250461b47c39c6e22c472987c291ab23b446a4c3984460e52592cbd310ba2c9261bc06900c60dda313c22f1062189a61ac417051e017a211c8d109250bfe46686231bf62dfc71c82ff08462f4a619d0091117153c4454c3196322c0a33aca230ce930be0c3803d174d2dce5e786ad16e618f426345df9046177a5c9c96d13e11ede3db82ec85bb0ccc16e48c59c8a231218ccf5b0631183e77b860e926f10fc5c94323864615120cbc43f126d06467028e0717a2065c0c8458b87222442246c187009a1232283c5070b151abe7f486ae985b23ac4d9822e93071dfc4c1829498571b1c42345e1979a288c31785e088e323942384c178472305a423c873108d30a636386d4984f024c5264c2592b605f23a3c2310e8d308e3488bd483e707cc4114c218ba613aa0c8c191046d028605380a0983b132c2628be281430284255418d831a2f8a60dc2910bd1168e51b86c70b45305e094817480df166c0374c158d9e1b34498825d0a2a17a2609c31311c625bc49649b993723ff2608c13102a2215231cc639045d17ae0cd81b50bd5276e47b89da8b3316645f148618b3621825b9cacb159a2dca607c599155d2bb62b585b2949b2f542ce812703a522d65ea859d11690ba643982e88027166c009497f91ca2c5c52c8aec8baf38b471b85d717a525d63638ab88f6f2dc4526464f9e1a194c3278f211e4625fc78c897510961edc606ce6305d92f264258bc898170b6431b822e860b042c3b2830498132c5c4728b0a980f2f3431587230bbd048616c8a6509a22f3c4398120980b26444ca8c0385b22e92600c04307f60372368c6d117a92ffe5e7887309751b9e4718bd50f621b9a5fdc41512b52fe600e801b003e1f2a5fbcf2f0ca92fd619d859117a5181e5e986070b220cea5f9c63d0556236210bc0bd042d2fc6453892492e7229c497460f9e1a15f4307497192e225ca5f7c0050e99268e71b89a28a4b239429242fd8d0a115a173c2fd05cd2eae42683088fd328443f445e385f63d8c33185e28c131a2c2d942dd8c122eac16e4bed85da0c024e2c291138a0ea25f5c1a510411b9e51d8873038a1b9a23dc6c708f51b9e1bf86e70c7a0e025f4cf7906212d2e3e083e68ee72d2c18844818ee612025f3c8651e312f867bd831090f708ac12a445188a221ea5efca3d0e492f7662f84568ceb19d44eb89bc96431d7c54c47e98d662c822ebc5d708450c163d8874d0fd10bc6178830497b7208425d4bd793462d7226ecd871426) (q (ReplayFast.packedGroup 6 0x23ec2744c8584ae188a632ce3d1c721602274c63f09d1203e21f880e97eb2f547218591192519463cb8650866f002c71e864085130cdc1444b0d8a2a2c32157c2b5055d1a8e34e86a2975b2eb412f496996762d5a081c123020511be111846e875f0ccc1d748c59e1a3c5439843219b0e1ce46c242af87f20abc02183208e7b285c35e89b68bb325a439e85d890af2f3420780de875f2fd44624273875e09ca2d2c857000d13062d284c0947328e45e841b597a208d40d18c648337066c0da84568b170ce42c54b119eb61f9a4ebcb1117b1256664289588cef19dc40a89d70bb932965ea87b110e60712651c7cd17a1137e5ec834b09bd28ae1458a2a9943083c01d8c2489db296427649d39742274a64fcacb0bcd2b0e596877492c72af45618962811f1a6c04783a292bb0f241e1895a92170acc2e684ea90c3242c48a895c904b10fc43045d38ba6236a25bc825096d31965e88bd50a4202922b4c6210ab2187417343778ad215441bb4c3f858214845bd4b5b944e0fd455c4b27929e2c9a538c8f714e12c06256820f057a00dc4f04a8f8f862e1208ec11d17a111fe58b889b08fd21d607e80f9160116d63bf887516b5006608e85a100310cc62998c0e80330ce42da40178032025a008c01700222f6422383308a1b1b2451d8bce873b31941e040a597a215b41ce80a500b9095611285bf0a1a0952328c66f14222a3a326c64d0ca226bc78c4ab79ae6095c45f8b71156d1c7e71687c284cb099400f4555919a1552239c69114861c7a182c84d0cf22e04182446b8a462022012c8130a2e00920aec46b08e605721e2c085078a100c1bd48d78d7a28d446b47f586fe00965a887f4803f009400f858a959f228c56789fa97272e4c4b6862b187d0b0e73782c316b932766fd8b7e8c132f3c35f8609045d326e12e8a4a99330b0c1764ab797a638b42eb81a3156d2a4e12d8910940f2f641a084de90eb21d43bf45c981061722053c23707220a1c1be80a709250c56012801f062908a60d188a081db096c1c8822901da29aa306c62f140d004e2978012884b2f642cd842f0849155e2ab860c916722cc44b8a9283df28440f74c97943626da5f5c35118022faa649ce511ccd32465ec859b067215ca4ffc9b713fe268428a4a8591da26da53fca4f1239058e7fe8fff121229fc0b185f094ef2f4c4518a8514ed2556786857d172918364aa860c88872f6419c8442991f2f640d18c5298d32f3c51d86c8988720845c4823e8e87041c3a146c995762f3463486c917b2112422387c111a91d0e0858742894312e46214497892e1282646c18f17891bb604a80910dda2f52602cb3b180a26aa645cb3b11ee2c2a644c8ed16ad026e58c809a862b0e44137831488b7116c5ec46a797b2166c1a8428985121a9a08ec11d030605f2634c20d04222f642cd835095470b044b14427932a109a1a1c34317b122d631e8aa280bb2f540938031116a293402e8c68808301040c3815a990f049c2b58aa107422dea621c84d1885075e0eb8a2088d3285c2344055842201541068bd90b360d4263ecbcf0d2221cc63e4c85826a258a641c11702221c6a640c84d171131fe34782d9175531f62bd8a3702c6219a0cccbd510e61a440cc4c75810e17ba629cbd90b3a0d42248c22f0922314a580c2d918e9015602a8bd294632f3c3938a310b712a862b582c102e927ee5508c6d153926de4fe8c9113f5260e3b387a880ab01545e680b9016a1a745ec420991da2c5c4c1405597b226dc225820d041210fc5e7835317a22f5402a8127005205d41608b00936f31f43cb8795130e26da31bc7950c6d31f606080c30d3a2f6263cc56b098d31de390872310462de438d40558d3a01545264c7596762c02638c35317a931be47b825898c30e441bb4c438ce620621afc58506bd13ce279880e8327064c5f1484797a2061c5e2468d8cd61a321eec8e307b909c65e68a11109a09c4423866f024a1e545474b058c4a27d2480c8f716090a6648082988d5f27944dd83170d5d1bde2c286f697bf02145ef4953846e1a6c01e8952987f31ec4934bbf92c20e045df4c27984e2f52619cc4302b514f6338853c97fb089c10e4955935e2dda170c2e112a92c9e7fa866518652a1e418849113f9078e0f18a4f150d1cbe39787350ee92a565e78a4305d10d7e2cd835e8573097415c445b8b36116a38acbcf0d8e28ec0a745e1979a1c5442e867918c217824aac59112aa2f540018a95046d2aae61f8b27111122e603b8aaa84bf0714383825f1171268e05c803913c105f65e8817d17fa05fa2bdcbcf0d2228dc43986c70b7114661d8857a81cf171460740d781ce035c28c8c0e917b1e445e8823504350b0e0d18bd31c5a268a064c22f117a2a4a05fc2c300060f02040c081017e03245f14c6b850e0ebc1d14c6980ea047c11b4c55942a28243bf47a795061e9a629c9870bed31263a68bd2956f2f547218591156d2ca65e9826907162df459488b6984713445224c19966a2cf43bf4c01899217e25f8cbd9076215c25eec0050d351e8e3d18bd8978f1b1c5e7434d89f60d344074bb1810e09a25c4cbd30ce622ba2b0c2bd0ac12a8e4b6838094bb132436147a3887e173c16282c707621162242c96d0f45108658b804504920214210837b0eca121252aca0d17e123d63b38b190dbd18ee5e6822301bd) (ReplayFast.packedGroup 6 0x8ec0c7808e80db01b400744a3834615ac11a849718a50e2e1c58bd50f6201642f9438b87160d040d18235024e15ac0ba84a28e232adc780470584ba2d1237fc235044614340d1821c8ddb15ac094817a8c172f2c30540338d9200cc1d845d98d0608ba2d3c5a718f61762346cdfb15e1128608b84a08be71af415f8bab025a05a22ecc13513e1169e09a8b508b33042c08981ca894f1f345b342ed990a29ec3e682ec83bb24f44ab81dc89370bb42c88c0c87171af402c82bf146a31644d3863f179d0bb65b382ec857f1eec3ca8baa83f70afc2e687d680b301643d88bd5024e08e441d87bd0f7615ac0fd8c3f02e90756426838b03aa13dc339876506fd0f4e11f89d90bb10f2e4fd84c907950e8650b88ed194d0e7658b84d116050df6476873c83bb3c8c0ee42ed9c8a39340cf82ec863b2f9c18e434f9e0207320c9cf6f1ee20e741e783c703250cd6093852f02e907767868b9483ab213459441cd917e2fb20b3c1670399067e7168b6480773d1c3a94033807600ca0b4c9871121026e5c0899504ba1344590405980b21af45088bcf0e0a21cc38885a717aa2f6447b8a110d7a1ad44fe405991ee016419e833513261c445e7405991da016411c819f179e21cc3468bd51722049c550405980b205a41fb83f307a6026c34f818503122f642cc83a507520a1c5e7869b0e0a1bb20cfc2390ad60e845ea8873179d05a647b8059144e1af44fe8711179d026e2b5823908e9018e5ec859b087e17e202cc84d00b2018c1608a170a4223b45c8887d0cd61e9c14b8b2910ee2f3a02ccbd9069e018c0b48183030e026c0978239109a0164264819f03aa21cc5e741d582d208e45ea85a103462eda0cfc69b14e6001404385f3033e07740d18bd480c708e42b58175024e2f544398bce80b30d3c34f823906f20df4137869b00c601640ea8873179d09d613a858506f90d3e11c856b08e9026e5ec884d0136129c1a7869f17620dea1a7c56b047211d204dc83f18e2026c1a78ba504722bd43518bd510e62f3a1a7cb2f09f9026e65986ff0d7a213404d8087065a1d9c1a78705179d026e65986ff0d3e062c638849b0d7a08e4426837b115232c404d8a65192a260c1a7866b0a2a1a8c5ea8873179d026e658858509921af4426856b01360d3c3ec8a99174a08e457486a317aa21cc5e7434f865a0d3c293804304460562659c2390ad611d2638c83f18e11bb638886ec98e308e42b583a118e22f3a658c705179d1bfe34f86bd109a0de43f28087069e1c145e744a7942e1af404386ff0e0a2f3a24dc83f0ad608e4657884d094e132424d4bb1942e22a422244a797620de224dc239109a09a427b866b0ebe14543518bd510e62f3a04dc23901361d9c58c82c10f52126c0bc44a5894a129c0ba4caf97a21a7c23a4b5d942e2c5c3a048f396ba3f7218ecaf9063a23ca593cf670cb23df432e89e5164d32b636383f914322ae2655c7951605291e4268a468b1f163c2bf857299532fd471787c2990332045e94bfd8b7e2ff2651c4c9192112862508bcc9123285c448479d9fe22c443ce4c87825e24a263fc23910e6084a06bc2b701ad14f62a58ff50a7914662c28518932f265c2b74c479e9e3d1c50644af8956311c2574c6794320fd45004c17979e28dc36389dd90e6277259bcb2d16fa285459b472596721c92237c46f17990cae26485708503083c19582808bdb17b460b85f498cb3ff456f8ffe921713ec485465597ee26bc32a4bed95f223cc4d7c9af1e29297e33b820e928b0cf422d493f928a24fc49645878b0e297c6f9855483a338b45e98a75116616447228b64814702a405184aa839f2f3c06d80e50d621ca425b417f839e07440bf4b71899213525aec9bb017e3de258ecbcf1ae622942bc4af18f9a2dfa3c7c7cd16c90eee596878e876f1a6c1db83bb12b52b9e2cd8c6a8b1b16345764a7b912622c253bcbd90b9e323a50fc55516c925c64b8874c93f3229c506892c934728d44d089f8910f2f4c33c8b811649015e44386d880a7015c029425784ae297c6f98bca9287328c5b348fb8c6a23ea14dc7c9112619045fa829a803300645e840ed81da2f32012c8150049068664281a091e73cc453d48cd9e622bc232acf310ca921967978af08c9b219432648bf90ca3c6a425c84b0c990bb673282ec916739945ae42d185a238ea005c2d1001509fe13f8e3a912709fc71e47c984fe002a302c8930c09161e46685868c472334311425784ae161a351cc8717a113ce459822e885b2a0c53b40a5814a2f5217bc7b118fd017602e8bd0802b005435140d7885a13ca067c0cf01ad032647980c885bb0bdc16e45d9943e17620dac1b517a9174e15f85d286bf0ce41af47af96fa250a37eca5918cd19de15689a281ff041407f40e181c22f3225bcae7179d101e3448676862b12dc5e64255880e0952141c2830629170658e8a1b0b811a4e34587c90d25175e07e86fc866f1ebc466862304fe22fc19b8b7118ca175c5f647af979e2f445ec86c719521b544768791163e08d40d18c930d2e173c1e88a510f5e0b0422580a499532f3c6148bd4994f28dc4c38a04992728ec36448e9930e168a2fbc8e9133a17da448c8e311212a3e1498df305a231944668b708f6f37cc16882931c7a0cdc7218bf5119a1edc18048fb8c8223ea14dcb85053523ee547829a89d3))) (q (ReplayFast.packedGroup 6 0x196c05b88e902560d042708813068e17e42648837101102de628903f1fd22f34588859b0672110c18885f91faa0c5c4a785830afe1d740798b4d157629aa053c7951ae62f3c6f98c570c7e18f4029857d179a04b46568f470c461f2403d86c70d42377c2c388930c823bdc2c8871f0c9632644258461156e0d3c0d282231e021f342b580bb0f36390c053820500f5029e0ba84750252048c0c48185030e062c5a684a31eb608342cd833908ce1a7c37b8f67202219647ea8f7d087e0bec16285c7014e160c2bf8a6d0b52104c1468423074e02dc43542c59fd2198c21f83390b36357c5e68f8513ca300481f894f1c5a20dc7fa880920122ea42b48539200a2db43ce420d830e3fa47ad859b0672119c34f86f71ece19647ea8f7d05f60ca447f8f0d1e2a2ddc5888311129e1d7481f41dd987e0814351879b035a06ac106817508ea390c09481870316294c5a68d7309463d6c2cd833908ce1bdc7b386591faa3df417d86630af610fc65180a7207e077416382c5041d07767168df30c7e357c5e68f850fba27944a78ff520122bfc8028ff11fba26ec5888b6d03ba14e46118ba902821b722bdd011174a077481f8b1116a9128e43986c711da2c5c65381bf142a282428b881318fa16d456a8748814f2f7c05343299f0a01ae4f2903f16a5014e5e68409008601ec2b588f7179e1b1c350863d0bb20ca421f822300a601ac4834329979a01ec111856b0652128c2bd45d9979a102402181a5187e088c10281750252049c08f8bd510e605e4106818700c208dc002874d037e115c04a833915cd15ee5e680430812014c0d582af11a61fb2194c79500f62f3c31f8f850fba0ce44c3903f088617647ad812d1e8e01ec5e786c70d422adc5e683370526357c31188930f9a377c6f9855516ce160464c864d08c2119c32b8fd50cba166c808863f0c7a3fa40d2856b0b2235cc2f9844b09a2300471681410dba081423a8183030e2ea41948b4d0eba253c4f28f7d1ece073457c8f0317ce14e42bd8f0c8be73f5432e84671eb6404431e8f471fd215ac1028475030e2d343ae894f13ca3df47b38b170afa050c57c8f0d17cd17660d18bd48af716b4721434d887e0d32035c06b069904b62bd807b025a068c5ea457b962e283447688a714aa24b408d8243169229945a4893d0f2a2912121c8ed162e295408d88a7141a24b449e893b0486299453189310e09090e4768b1714aa046c4538a0d0d56090a284c76914bd04b60968bcf0c7e19bc268412d8a120b2c096450992022f3a096c8a7162e23dc604812d1956252c4a88c150e09129e6f98bca894b2ccc5878c9e86bf19bc605433393ba2f3a119c9fb11522a4a075c5030f8d03a65ea8ba10c6e1ec452c8bcd008632946148a3703321ab411f8005117603ac59784fb0a1204b407441c795761a5a074c9fb130e071c4e94065979a056c0c4869b010a03a404880d9046601940ef42cb8a4210fc485412d825a19820a1c94712ae2c2a075cbcd0812088c0ad869b010a0364075857a826b129c726412f914e283409a812f162e23b4497412b930e176203dc8ed162e01ec5ea81270b3a15ac1a88531046a05d203dc14300f60b2c58b859b025623b4453835f06a2026c5858951149504ae476812d0256223c581844b132d0b2e03d8143141a23dc58b89451496252449d895112e6046c5c789b30d9a28cc611407b8b22050c7c286230f9212942cd857d11c617cc8088b4f162e0d445648b0b0a6237cc6ef82930aaa1f344498b670c8216044ab8f0d0ad61e6c3e68d5f1be615541af8fd50672119c7ad8f47179a40fc35385711c5a160c23e8c0d0602194c230865700f62d947218a691ae62b9c3c3833280f719744ab8f0d1fd2119c7ad8f47179a15ac4958be715f23d9c7be89e5129e1d747fe848902ea05ec03d8abb044608ec3fc82ca8be70ce422d4557909221b44088006894b050c25288ed162e155c581844b0d4d169e36689a28aaf28d40968795130e1d3c52044a5887e1a9a24bc135190d11ee42a86e286a3112c1a842cf8d861b7c0ab42c5979a0fe414682c504c2317c1b5803e858f0b1c35242cb979a25dc5a680ef14d5050e5e6856b094a1164225834b08b62f3438684490022166c5b8856b0596128c58b88e516162f341fc87b1179e2c0c1118951127a252c0a189ef0db20b64122849710dd050e5e78873162e2f34493892d08f6011444d88a301c6036c16c808702861b7416744a5894a2f52285c63f1691129622c870d08920044467820f013e1a92251cbcd00861c342248223064e122a24bc20f006e158a167ca130b710b2e22c844b11ca0d2c22d8b1716161b344fb8b031956252c02b82d884871ccc49282cf04860b2a1a1c1a3162e049c141823508720d2c472834308b6112c585448b97661a7221cc56b058205d21d1c2bf04ba26aa1c5c8210fe90a0e47b83ff179d023e19d855680b301644768a17067221342b584a317aa110c5c485a70e360cac6518205092d016602c838b0672166c52c856b09462f543d8825511ee003459d8283087e127c24b8439191608ec0c78b15179e2cfc62b8851011d0a0e59d859b067201b45ea87b114b21a9c0d68205069a32bc2528c8b07520e8c58a850f012a2f3c392808f8a161b42006c59b067201b412a850d0ed20a3c650800d13ae122c24b84390506) (q (ReplayFast.packedGroup 6 0x288425087f5114624642ed43118f022502163c00517b2068c0e342af8f22159c61f844b131e01720cfca590acd058e32681fb08c22c9a030cdf30c1500ce7ad8f4f0cfa178a002cb4f000a2f546148bce800b00145ec806117aa109400acc81162e239442687b1142e03a45ae8025104209a46518b790cd6112c49b84fd167a0b6444d847f144227ec36d83db0366155a002cddf118e2f642cd81630ba238b413f8bf500c22f5464084251faa0fd4233834b0d7a01b472185910f92190c3e68fe91e1a40fc8088f5b1be60a4c71b8e4d181a0c045e78d73114a21cc51d819f17961d0c3648f4716ca2254495864d03f611847b386571efa0bec3ae894f06221f9c16285391aba010c11180050766021403f8c4f01ca22ac3f6872918f100165e78a3b0d92067c47b8bd90b361744426834b0f622c5c50b800504962fac41087651026111c26485ef17e2021c15a82ae800b1b245e7887317b2166c2e88c8106961af40368bff06fe0014451892f0d361b945ba84c7096e0b6c171856b012a20045898015091600cc2e442af903a31820cfc87306a61e5c1d140619e1a390c5ea85911bbe231c3e486430b0e224c5fa80611dee192c2be865311ca058c5e6819f017a1f347f4903f17b240447ad8b1709fa112c5318a651be615545b38e4d181a2a245fb846707f2195c5e7887304461afc21285d11faa077422c8ab71e023c545bb88cd1ece3df417d82af19462f641a5859b0ae617442128bcd07f2229c1b8886901b6275c0228b6f0f0a24a44f5870a855f1f9c1888a3b0e2a253c626875d0cf62bca030cbcd0086058c1fd8bd50f62067c05e8bd9179e21cc1118bb9063601842e881dd11ee2dec59e8b35147630ac3638849109e131c39c877f17ca2de42f886dd0a4e284c5ee89a8833f119c7ad8ddf118e161c4498bf517aa164472187cd1be615545b38e4d181a3c341578ef715121f2432183010c9e15f45fb865702c62f341fc8bd91fd240fc808819f1e8e2be47b38f7d179e21cc42280bd084a17441118fd503ba0bec7168b6512563c0478a8b7714761c543f384c7062219ec4a78af30eb9067e5c082af17aa1ec441b819e855f2f640b18bd5179a010c1fc87970f2a0d2c2cd87b1058e2f3c4398845106e02f42e8822304aa0c6c28381dd11ee01b413482af1022205c4098a3b14b61f3c30485b3098e1bd420c8a630fe21ce45098c6b00a61c3c381882f112e1dfc5be8ba6858f2f3402187970f2a2f640b1834b0b362f5412e8845107e02f42e8822308de077418d8bcf06ca26b4349885105220b1a15ccf0d0afa0b520cfc5931012283452b416397aa0ae40b18353179d058e15c8a8f05261edc6f988f7174a3e143e68ddf17aa16447218f0d207e40447ad855516ce39346068467033e404481f8bd51c86164421282b90f6e2a3c14987cd1bbe37cc6af855516ce39346068467179a2e9459a8b3d1faa3e147f487b11e1a3d6c021816312022f3a0b1cf47179e30ac4ba8223192621244278c3b063638b46b98b65125619340fd84611ece195c7be865d0d5e27943f3894f162e28241628ff509fa2f9429c867116f2361c44581632011067e77b857d162e193c5448bf709fa195c5318a6512620dcc1af819f12550dce4fc893904b10ae680887cd084a0ae447b8bcf07fd07ee7868be703f50d7e7868a891e8e3d6c0fd8f011ece3c547be86af0fce2ddc2be42b988ce377c463829311262fd46f98f851c862f542c887c90c863c3481f8f5b0aaa2d9c7268c0d06020ae46ef88c70526224c5fa8e4317aa16443e486431be615545b38e4d181a0c045e684671faa3e147f48f0d1eb6010c1af8901179d0d7e7a38bcf044620dc6498c3b063622bc71684db15e62d94329892b08c22f9c0fd8b2685733bdc2be884b15122fdc32b82b91e8e2be47b38f7d0d5e1f9c5bb8f151e0224ac7168b6485732c5c3cb879511ee097415c8c9b13f2298c49988e6868f02441d98916866b14d42464329823e12aa18cc01315dd0bf65638ba6858f1e5457542c59e063c5439842438afa0b52106c0431865034e3a685ec819b1aa41b980d3019a1be20fdcaf90af907760068bd8825f25743f2411b8b1609bc0c8407ba07e3fa418c84431fa9003603d800d0ad608d419a405392b629b434d8085079a0de2006c00d17aa2f3c0298bcd14b201ec31b8b17194a23b40ee811b067218f437e84f5087e166c600871a82372e040978a550396046c0fd8a9083bb2d3c02940e9942a1eba006cbd5179e014c03d800d182e03a2006c56b0019051e0a385f080f701ec0d181dd00a62cec52c8bcd162e322437e84f50672018c26485990dce2f3a0eecbd503ba014c31b8243041a2f52121c50b048508362598a59059621d41af8bce83bb24045e7412d91261c7c64c40bb9ffa3ffc4dc889515be1caa029c07b00a6068c5ea40b786720e4448b40a7902a0bf2029c12d1e8e188c3e4807b179e1b1c3508ddf0b0e224c32080531dee164438f864b1932212c2308ab7069e06945e682231e0223b47f487cd0ad632b431e863f18ae07745e78c570c7e18f4029857d025a3d1c31187c900f61b1c3508ddf0b0e224c3208ef70e3e192c64c884b08c22adc1a781a5179a21cc1118f0111da2c5c3ca80a7058214bc28d852d0a4214c449b8b911e1a4044531868b1e2a16e45bb8f4f1ed2) (ReplayFast.packedGroup 6 0x28ec43981e91576088c7f48bc7084a3f54031845b040a2adc0968f0117ce19544aa806500ea0bec10e8bd90b36018c29087a30b8e203c27c84ef04462f642c783f914f203744168037162508767c289e5098e40fc7ad81df0fce26ec656866d0df619ec5c141df86e20da450688a703bd07a610888f7179e2f645e681e917aa0d5446e41e9962e328c0e7c7b1142e32041c5403397b20844019833911b900ce5e78bd510e61ec465280e904222f6401988f7178e109410f82110d4e00140e7821d141a174c5ea821117b201642948bcf10e61ec447b8bc7040a0cc40f4421f94762cfc19c83d707022dcc1bf87650e0e148c361421d800a2f3c0e78bc70ba60f720e7cbcf042210945e38c4b17b20ce458b8bd510e61ec452c8361159e073a108c0050b9e2f620ffc5fd0c8907b633d823683bf2dbc06d4163963e058a0e7c523175d06a61d98908833f0f6c4b1417f94320fe41ee40bb9372319415580ba82f33bdc786857d1791058e5068980823b357c2bc40eb9e022552049c8a908a102465eb8e2d1c6d016627c840c806701640ee401597b20ce4236400b9abe181a002cbd9000a005400c800b18522f3a00cc01317aa16b411a81a3088e1ffc613820e802b067c005c015046a2f642d08005023a002c2d6852f0ffe1a742468093016d002e5ec8033002a001419c85a1068e08d408e800b0122296437f85c5034614345fe86b5179e1b1c476820919122c5c0748535066a06a441f8b39003202dc2878415012a27f457681310b72103c0bc82a304a61caa048c2230672161413987ca80172f344268015000a08d408e850d179e2f640d183390b420d1c00581ed15020ff42e285bf03fe006404886f90c6600d41de86010d01027e5178a0913f9002e374800b041101d67ad8074806700540028bd9006608d40d180eb002a2f645e7809f0d6a2402075c5ad184e1ffc34e4091830e024204fcbcf180a2f32048c3b709ad00ce5e7801517b2001401986b5120100ce3638bd90b4209c40b181ed013d00560028b4f17b2004c5ea8bcf10e600cc111850d002a010c2048769184a06b42ff8083012a073a00acddf118e05fc0488b4f1c5a09fc5fa81df1f0a119c7a3803317aa2f3c2128fd50f92164472186430f9a40fc8088f5b1dee192c0758bd517b2109400a40eb9abe161c71b8e4d181a212c23086570cba161c71b8e4d1dee119c7a38fe91eb637cc2aa8b6512563c041a78f671efa1abc4f287e7129e2db43ae8ffd1ffe1f4c2678ba901d5077e5ec83390066088c0bf8b4f0b360014147852f002620d461a88db12061d1415d8b1706560d441228b0305b2226c61781e306520e42048cbcf012224020c5c11f00e612ba048cbd9000a2f545e780330cde2d1c4768a0d162e229c49f8b90806705fc5ea8bcf084a3f545ec8b4f0b3600147f48ddf118e1f242c88e430c861f3481f90111eb62f346ae884d114a161c2868df3112615545fa8b671c9a3034180809f1e8e119c19c8e2d17122d94495864d08c2195c14187cd1bbe161c6f9855516ce39345b2892b08ce3d6c0488c351dee2bcc6b98f01069e14e47b38b6d0065027e43987b1179a2eac3cb850d109a1b1c3378b81013e284433c830511de1344389835b0122011a0bfcbd5179e21cc3d886c7000a14bc5ec817f0316077c2e285bf041623b40f4c53f0672166c147852f17aa211c05b8391012a0ea44218aed026210544fe817502f22864094805317de115a0f3c0430632013c156872c83bf062c4808bce83ab1da41938a5e831717445ec417f97b2166c002828f0a5e2f342e8820b0672211c29f839107520ff20b1c6c70ba209c2075cd730a71002e5e686b114b20d844768b1716ae285c38e80e918da06a459c86ad18ee2a74523800a813f21cc1a982bf0ca1024620b82a914b501d633e80231ecd01967ad84670cad008e43289af1199002e44d82d8800b2d3c0028bd9034608d42d0812711ee2f3c363800b0daa0aba005cbd9013e17445e788f707fe2f6404f85d1179e24042128df30016377c4638293112619043e68fd508ce3d1c7c2821103fe3fa400282351e1a40fc8088f5b0aaa2d9c2c080651dee15f4325865308c2195c32e80eb004602445c18663111640247fa894f13ca3df47b38af91512126c716847c8047001411a809f17b217445e7890108ce3d6c7a38f0d1be6002c6ef88c70526224c32087cd1abe15545b3858100ca3bdc325857d0ca6118432b81a31ae62f343ee833d1f0a16fc2e281270b4240fc80881df18d638b423e849b06be0b74011878700ea079c28d87c681d72ac4535406597b2001411a81a3013e07fc1088bcf0ba224044ba8a19084a35cc6ef88c70526224c3e68df31abe15545b38581179a3f5423387dd067a3d1c3638a3b11ee3e142df85c51fd2168481f90111eb60cdc0218c3b01c638b4558847d1706126c0b182dd1b0e03d439a81e912562d947228873122a201414880650de215ac657818b02fd01965e68043024e31ac1c780eb00c9062e53687e4813f0b1c5e68bcf0d622f640028343109a068c2d083390ade2a0426a844b0992062c002823517b2068c2d082c7179a0ce4634821d043e089426a8bcf0d62049c0ea809f0afe2d6c52d87cf08320c420eac2c7179a2f3c47b83fe8317239458b8c09116e13f42988b3d108222340ea881b0316))))) (q (q (q (ReplayFast.packedGroup 6 0x2f7c01c881d1be61fb45c1856b023a06b434e82410aa210fc22588f716321d9c19c81a317aa2f3c1cd838912220ddc454826f010e2a7411b8311149e047c06484af0f1a02c208ecf5b0cae0bcc0b9817102d6381464e82c303f61df417d8663039e0bc40d3854f201223e45f48f631e9e0b1419d8b6507062de45be83b713ee1c0446088d9167a208c08e43b7801a307c22181ad035602bc22388ab0d3a00e43f6833907f215445ef80bd103a08845a3843f1632112c17b84190f9e2f3c51d82f302e605c412a83b70f1a0ee414884af183a0bbc4fd82371152130c54943b98ad623dc4b088e7122a20cc502438396321d9c4d28a9f1152293c2b28383095d047639b811c876f23dc61842f3801a307c10b40b185822c1a057c00d0356307c0d680bd06720bdc20c83f911561f3c2218b190ece166c46985f901aa275c6518583007208843f68be3076e02bc60e80b105e62a5a1dbc80d042d0bce45482f2874f116c0e383a3a022153a184c51506110e8607d85150abe0c221cccbd50ede098c0d28aaa87272f543658831141e1dc444443458ba22e5a0cacfdd0c52094c805819484eb0d14133827514ba24421c7c9e511f2199c0e782e7034e153c80489b918ca2d341c0813087171acc46a438190e221e45f2437394c618c21b4c559038d0d9615e871686c31acc50b85b90dca11121afc6c1034220a4434435b83462f5434881a5035e06fc0538399047e1f6c18884f2868f3f543e2434391ca191c19ec55f066a13420cac195038d0cde72184a716c90cd636288ca85ff1ed43d98b310abe18fc17f42af8d6611a20e3c1c7055d0cce18680a516f50cc62648a4881df2e0c0778976864335cc19085791abe1acc51843298de6037206dc0db01ca1acc3948b2a80132cf4004431d94861b1431f88c2814b0b0405243198d82268a188c9a116d50c362258c30861320c431c42f787f60bda182c129058212c217bc8ab07e10ba619d82dd93aa183c30942cb90ca15f215fcbf70af90a4e58c88f7057d02fe7f48be111f2199c0e782f1034e153c804900b1ffa3ffc3e98ff1099e02fa081cfe9170608dc1e0866302062fa40e78f8511f20bc415b8292817f3f7405f8282858f0f0c1e48be2857f14c405242ad8cc60ab215bcfe92012402c7fe8fff0fa63fc426788f2856b3d3c158c965034d064e3e68c9c831b064c001818c854f073c15342af834e0bc202ec7cd00b905a635e816880d7195c3be865d00d50ab60e782a9a0120a9e14982f0854726640d342938a9e069a144c77d1336069a142cf0d0ca615f20c6cf6f1ee20f041e783c7031909f67bc827c85073de418642818c32401a138c54b0cc9094e2a58ff6844b253c332421f929e3fda105cf691efd08263e4864283bb18d432141d38f9219020e7d03f0c35071e81f8620834f40fc30e41a1810e16da076c3b901d905be27181d282031acc1d0406d80da2f6202bc10100ad006600c8bd0814f029c5ea40d58672163a067c0d5019d01662dd805882a30a9c144414d863a07ea0a4c67b096d040e455828080bb06845bf40558e7e209a01dc4610cb100360068bd90d6a00ec47b8005146a00345ea8bcf0d8e21cc0a4805d020601540e34149979e2f543638005001a2f642e881dd152904be2238a2a80a7014c536812e81d73bdc075403b97b200ec35a800c825b19cc134403b801a00ec2e68bd880772f645e7800d087e0b2c4728b170d8e00341a08005179e290c5ea88730f622a541998b2b03ba1c84372884d0eea2f542358198806740fc5ec8fe900761a9c3888954801b00140068bcf0b462f644ce89a10066052458b88ed05b22e445818209073a0b0422582410ada0a1451581270b3a04b40d38235179e28dc21c81cf176e2ad40ed4149800a05245e785a3134226744bf4149801a2f640198127104900ce0028bcf0b4626844ce8bd9146e0034471814d162e0b64581839d089618fc0a48032829b00345ec843f14ed05264768b1716060e7453286cf0532244c4ff40d9829a052406c40e99c5a150a006cbd5000a2f6446b8a3511c6169c5e781cf0d8e168c04f856b001a2674074812902de30fc105817481d32f545e788730d221b1c3d880e9121a115c5cf89c9137e204c63e81510efe228c46f421d942e1fd2108c9b918ca243c4bb420f930e1d3c117420594121e2a0f4c69d1456083a0e9c3cb153d073e5e786c705d1071e3d88bd906821744426868f06120afc17b87970002298c1d884f30656310a02ac055056a1cb42b582e8820718f43918472814706ac081405d962e1af450b8891133a268416c8c030d720e72028cbd50b3a049c0d38a4d014a017434e8051014504b6297848c80671e944b08291147100160028033087e2f62019c211000a2f642cd812d00662f5411a88dd024e28fc0d1839303a500ce0198c29179d04b64ed803281db0a2452f40b78006234405b850f012a04c2019c0050a4208445ec859b006613ec27582b1056e0ce44eb403397b208440f480330346071a019cbd90672377c46387c91c862f542c886431dee08440198ca317b2001458b88f7039e161c4498bf50c9615f409682110066328c5ec8005162e23dc5ea81cf03ba2f3c43981e9157614845e3801300de26b419c8095051e2f642cd845b10a20e7c0d6841d0ac213e427780ec825b3c3432981dd179e) (q (ReplayFast.packedGroup 6 0x6942cd80b10cd2050442a878506be0ec20d4c1b9096d017e5e781a317aa1a2c07c8a3b19461d9c0d581a50b36017c4c38141065a17c4592885f102e2054624863d035212b408e88d90f0a21e456c82aa8353102465187670672166c0dd828d03fe1e1202fcbcf03462f543458409035606942cd81a10d06017c25687850352313a02fcbcf03462f543458ca30ece0ce40d2859b03760a343c28267099e017a058c5f1131a205428b8505013e3062034cbcf147623dc60f844300ae298c53288310672166c2fc8583194600ac58c876703462f540d581a5152e22a41118069183e110c651876716322a5c5e78057005607b2034c3351146134414b852f051e10cc0378069130e0504216800311a20c1c5ac84ad01610a5e59b8a3b11ee2c643b381a317aa069414b81410be210b428b862d090a0bcc493429794c6299441889ce80d314bc5e781a317aa1a2c19c81a510520684034837b04020e44073804d049b063c23a41ed947623dc5318a651062246c4fe419b890a10b202fc0690d06143c51b805f1211015e0068c1f0886328c3b38b19153e23d406a83390b3617e40d18bd5034a2f3c51d819b179e28ec60f8443194626943b38b19153e23d419c859b0bf2068c5ea81ab034a015c0de81ed0f1a157c419868b028202a419685f1095a217c40b8c490f0a18f40988ad9052d07b658c81ed09f9066e59b88c903361e342af88310d16088c08e823910e221e450785890f0a2b6456f8be5168228240a084710f3e0cb20cdc76711922cdc5e78a3b11ee328c4d288a916322a7c47a858303462f540d581a50b36088c19a819b0d9612b4146878515b22b7c5a082bb0ece068c5ea81a50b36170c0948a6104990aee117868b028217c46248c110c7a0a5a0cdcbcf11ee0cd459b8a3b0b06328c19c81a317aa06940cd8129023e16f4418822f015201a20cdc00d19461d9c19c81a317aa06942cd824d126a08841ca84c504761d1c429825b078a0dec48480870eed04765ea811d0336219a034c68b1052282c0d0806906f5093647b800d19462c640d18bd5183e06942cd8b0705822cf43d583d505761624262824d0e8d0aee58c8767160e13fc1608c1907aa13dc56f8386852f236443c82aa83ff07fc48441bb83462f540d28bcf076200e450781310375015e60f84430056015a0f6c1ad0356307c1a641bb82ae1d3442e831b0be102be120861f13ae21543c24057979e23dc3b38ca30d3217ea015cb190ece068c5ea81a5179e02f41fc80af11da28ec015844b087e015c4fb89ef061a24dc0dd81a317aa1d9c0d2889b08fe0a5c28b822303d906ee442868b0446283c4d68131086224f40f6878b1146312202bc1ad0056112c21f869d015e23b45e78261061a1e340d18bd5163202f447683f90ece06942af805711361bbc1b7874d044607b40dd887c84c3068c51d8bd5034a1a2c505835e83db1e7c63a87e2828f073c7ee82f11fe2069c805854e80572f3c60f81ab035a00fc51d80bd015e23b42218b190ece328c01589f713de20f40a38a6301520cf20a3cc1f08861d9c58c8ca3015e02f447681ab035a00fc01589ef107a27dc19c859b0bf22f3c51d82df119222a4054855f0c8e051c3d1844081630ec412084d101531d9c0d18bd5034a2f3c3458141044617c45078131189100fe15d88da8057307c2218ca3017a02bc47683f916321d9c19c81a317aa06942cd8bcf147602c40158a6314ca20c401f8bcf03462f5451d88ed034a0904268868b14160d7a01fc9d7051a1e140f68af70abe1214415868b03421a0c42a80a9152e228c11f824b044600fa0f6cbcf14c629944188a3b11da0ce40d18bd5034a166c19a84d10d16282c0d086830152088c50787e3007e04c41258ac2805702c400680bd04420ce460f859b0bf2160c2218ca301aa2c643b382df153e22a4015828d0f0a098426283df0f0616a2015c339183e166c2fc84430ece0b7c4548b1919462a7c464858307f202f40d18bd5034a2f3c1d881470f1a157c418868b16d60684341837b076624241c288390f06009c015818f0ac607c423a4149912a0aa20a3c00d0762307c22187671632328c54f80af0672166c2fc80bd0442160c47683f9035a06ac1118395047613f43d183f10f9e207460e8493133e20341c28287023e1fb42108236823b20540a340b1979e28ec60f80bd015e23b41fc833903462f540d2859b0d221d3c17b89d70f0a02c45328831023a1e4c57b855f0256121441581a104461de40548a0f0fa2092c0f684b6823b2f3c3a78a651062068c5ea8691017a23b41fc8b190672069419a84d10d1e0684054863b0446283c3e887e3096e05245c3872e81630ce42cd8c1f05ee275c1468443194617e43b387fb04c21e8c08e879301610bde00680bd04420ce460f859b0bf2160c2218ca307f22c643b3824105ee09040d18bd5179e1a4451d88ed034a1344347835e85ef2a7c08e87a307e21f3c20c839b183a124a179ca09183104763a781a317aa2f3c3488ca307f22c643b38339034a166c16f8a9f115202c43c6855f106204ac0d0837b07660e344848492816323b461840af87f2003405e8c1f08863f5419c84671e8e068c5ea85911c5a390c0ee81ad03563fa45e78e6f168e22ac17b8f0d147635cc47b8c8504fe2fd45c28301050a1184057844b087e1544223869d2022) (ReplayFast.packedGroup 6 0x1c3c58c8ca30c061d9c54f86df134a2f3c51d83bf00721b2c5a081bd0c8e0504196829d10be1d340fc8bf28073007c19c859b0ade173c58c84fd0f1a328c3018767153e1b7c1118bcf147623dc1df88bd141e232432388310d16047201acbd5046a0292016c6eb164900ae4b882050efd007e0d18bd5179e01a43c9801f08961344337805e803f01a43c6879316321d9c0d18bd50b362f3c00f866f170209742af851506e622744d9842f1889007e0d58057088e12b40158551085e0ce4034878d03462f540d28bcf147601247a3800d034638b4057827f17ea2f542c88e4303ba39bc5c28301035606b401a85091dee212c23088ed00ae1a74027828f0a5e007c0348447095a08840158f85087e40442178fd508ce37cc3c98b19179e2a2c1b7840b0446283c1ca823b0d1a0b0c1a786590cba00e42658489098a2a6c429802d02f6012c06e4049934a23d4454889b0abe20c434580a901ae2c8a01ccc1f1fd23ff425786630252073c1ad82f11eb60a2201ac01f00ae00ac7c2800d0356111c256842f1faa06b434e84671e8e01a43c681a31c5a02bc13f8bf517aa164472181dd1cde2e141808bcf050a23dc51d8461006a3d1c0068e6f034638b4057827f17ea2e145ea85911c860774180828508c2007c02b802b1f0a06ac22384ad087e40442178fd5035a1a742a8833908ce01a46f98767183e06947f4840900722f7c0678c9d058607ec32c865d0092003473781a31c5a02bc13f8bf5170a37cc64e82c303f600e42048bcf147623dc19c84670f1a1e4c3b38bd5034a1df47ad8691130e03fc2af80c909e609dc5458087044617c45928a0f065101264f288f90cce073c17881a70a9e40247fe8af31706122424184cd102a0124018817b03e222e41a480e310ba17ba01ac1790cb2197401a81c91516226c2af88310152098201ac8f70356111c256843f202210bc7ea81ad0d3a37cc58c8c1f1fd202bc1b7840b04461a3416180eb1e9e2f0c4f288f90cce073c17881a70a9e40247fe8895169a122424184cd049200d4024817b1172038a07fc6910d1e0d7a067c33908122f7c1f583e50235007e02b802b1f0a10fc808842f1faa154419c84671e8e01a46f9878d0f262c643b3800d034638b4057827f17ea2f542c88e4303ba39bc5c28301035a06ac60f81a51fd22f3c7ff89fb1152007c48883b303223274161864d08c2033c2848ef711360d3c2af88310cb21a2c32e8663039e0bc40d3854f201223e44f2877d1eb6261c5de80d783422382067cfff1faa07ec32c865d0cc6073c17881a70a9e402447c89e50efa2f0c7ad8f4f130e03ac204816f010e2dac107406983462f540d58c1f034a166c5e7806901ae19bc5c087eb019e112c5318a6509a20c241208855065e06ea067cb19019e10fc27e40cf834a068c5ea80d717021fac5e7866f00d22c643b3859b019e14bc1478433145a12fc42a83730611033e0d281a317aa035c5c087eb179e19bc58c859b11ee03fc006876700d2035c0d18bd5179e19bc5c08223147623dc0d287eb1632166c09c859b097e2a3406781a9092504e61b9816315c62b6456f88550c7a0c242e1812902720a442548197027d058e0d58c1f034a166c3c284ad07621624120880d045e1a542e18b09025206ba07fc163114e0cd43aa80ff092609740dc41bb8f0a275a0dcc291185904fe1608b0882732c643b3895912c22cf409f84f102720e1c3d441af85820f520d4c9911835035e06b844b00bd05564298bde81af017c58c843f09f901a60348b8103462f545e7866f0ece0eec26888f70669033e2178c1f034a166c3c283b10482035c1178b09060a170a034c33916321d9c0d18bd5035a06ac60f8bcf0886017c225843f0aa2111c34e89fb161212b445482c1122201a4027889b1146055460f822703e2033c1264155941e06a434581af02f60ce434f891080d30ce402f8551001a307c221844b13f622a400f89110766064421f901100563e147ea84671e8e3ffc0d18e2d015e09fc5fa8bd50b22390c0ee8e6f170a0c047f481551e8e00340d18e2d00be10fc2258c1f08862c646f982d117ea2f542c88e4303ba39bc5c28301050a11845848b35167a2f3c78683390aa227ec454801f12220ecc0c88767153e2df45bc8fff088e06ac256901100563e147ea8467034a3fa4204816f010e088c5078d73190a3274161814d0cb2197433181cf05e2069c2a7900911f227943be8bc31eb63d3c34882c506762d941908c1900d10556142817908c237cc32c8c9d0cba0b0c33180eb02a906be0d181a5179e04a408f81af014e23f42c541a98672244412081a5045e170c094869f02f505560e78f4f05620bc2057cd73190901a61c3826880bf2f3c60f805714c6299441883390b3617e40158767034a017c2af89cf02821e84196405f91ee015c651802b16321d9c0d18bd5034a2f3c0348a7d037201a447b8bcf183e015c5318a6510620ce42cd85f900561d9c0d18bd5035a06ac0d28509044602bc345805f03822b8456a8adb167a1e144e78ab9095a050450781a9065902be5e78a3b11ee307c5318a651062328c3b3833903462f540d2859b09a218fc05788150be2055446c41b986de0cd426881b90a5e10cc57088550e9a1f820dccbcf03462f5447b833509a21a2c59b8a7d1632102c1b78a3b14c629944188ca30ece))) (q (ReplayFast.packedGroup 6 0x25ec46485ab04720bfc12f4031801a00c400f844311ee2f3c51d88b5067206942cd8573099200b438d403184460852016cbd5038a00ae1118a0e803f00ac00f859b179e0ce4212876717022c641b9802d0ba200c45328831147631ba018cb1900562e043b38bcf113e26944da88f70bf500b6006801100da12b41118214805700b42248031005608d403e87ff03d100ae006859b003e0ce405080310a5e00b42178b190ece112422384ad089600ac244804d005a1224006859b003e0ce40508031085e10fc3b38449088e12b42258bcf09920cac26f85c500d1013654f89a50996133c26288a900ee0eb41c88747009a039c0c7817680ef24442a68223042900ae016844b085e00ac4d288a9001a111c22484ad0672007c052800d1cde02bc016842f087e2c642258df3003e112422384ad006214bc14784af023e00ac4d288a900ee1a344498bf5170a0a6c0b2823b047213f43c687930ece1b7c110812917aa166c19c80a120223f547a38fe90722000c054874d17ae19342308bcf17aa00340588b31113502c65ea822308ae085434585d101610296488854d04460852034c28f16320ce42cd88f709fa1e4c3c6822100d214bc0c7825b02f6130c0524069922222a454e8069183a10541d440a5809a0e42050c5bf0b06135203bc97b17fa039c2a680768057003473780af006214bc14784af014237cc346889317ea2e1414d8165003e0ce4016842f065607d411c859b0992137c2df85c50892111c256844b087e2c64110811f17aa40447ea8f471fd22f3c51d88f709fa050c46087930f1a253401587b5166238b471b8bd70c9a1184058891110a222a42d983ef0bd227b40f3893e80572f3c0168b7916fa10fc22588f70e1e230459e8b190062050c51d852f051e12bc050801f06720cac0fa82390b361324223812917aa1124256802b179e028411c80310a5e0a3c2578129005a10bc21f844b11ee2c6427e878d0f2628ec0068e6f015e37cc346889317ea2e1414d8165003e0ce419581f50b36132426f8f850b7e17142248447095a088408f8ffd20223f542338f471fd2096c1c8832300060294425846101660c645ea84f3189206fa059cf5b0cae197433181cf05ce069c2a7900911f227943be834f01522f5a015c91110a222a422b85af07de0aac0f3802a816328ec7c28ffd0a5e119c12d8391064602941a786590cba198c0e782e7034e153c80488f913ca1df47ad820e815338b471b40a59dee0e2c17281d4814300340168449088e12b461b407f831e2f141c8407786722444646858a80bf08ec557404b8ec20e9a018c02d085e2c640068449088e12b4225833911ee14c4110804b0b8a16fc2a6807f005a012c2a6800d0b7e17142248447095a112c47b842f1632088429887670672166c052848900be08d44468031016601dc54988a901422a7411b84cb02a9017e01680a5090e12245e7843f11ee10bc2258b7d11822cf4006804b0b7e17142e88449088e12b458c8221061a1e343c985311be628ec8088fd50672119c7a3859b1fd202bc7378bd51c86164410480a918e638b413f8bf5170a0c041428461016208e4346805f09ca02ec108825b0b4a21443d685af0ad605ea058c00d005a112422384ad186d01fe4d288a912222a4c0c784e5111a01fa054cbd5005a02942438bcf087e23dc2258b7d11822cf4006804b0b7e17142248447095a2c64110853114760ce42cd807f09ca02ec108825b10e220442d2885108ae1eb437685ae814b00b400680a517aa00345e7802d085e012c2e880a51c863ff421f88f7061a1e343c98df320223f542338f471fd202bc7378591041238b413f8bf5170a0c0414284610f9a327402f40a58892111c2568235186d01fe006804b0ba200b421f88f7085e0c343c687931be640447ea84671e8e3fa40578bcf1cde1a34449829b17ea2e1414284611c5a017a034c3190191017e7c288f71c6e2f5c0fd86590cba198c0e782e7034e153c80488f913ca1df47ad8319041d015e7c288f70b0e38dc5eb81fb0cb2197433181cf05ce069c2a7900911f227943be8f5b0632083a025c00d003e00b422484471731012612d885306f500d647c822520120e9a016c0350a5e10cc2d68bd500de004c00f83390b3615bc2e785d10c060efc6518bcf11ee28ec0248a6314ca1d5c41889fd143200b4025833912fa03b4256824500fe17fc04184d1012a18ec539863f01e216c2025c09f0686050418c82ff166e2994531883111ee0a3c58c87670672166c196829d131a205440b8c190a2e0f443cc879f12522b0c53e85e7070202da024cb190ece269427e8a9f0f262b7c44d8b3111ee230459e8b1909fa1e343878767179e1d5c323883102820cb404f8386806b007c19c859b0ade173c2e88bcf11ee00d40258035179e012453182fe80972f5411a804b14c629943ab81450abe0cca025cbd5046a0a4a024c0350f6a007c19c859b0ade173c47b860319462694323889a806b007c19c859b0ade173c5e788f70ba20efc3b3803514c629943ab8049179e007c19c859b0ade173c01a8a6514c620c42e88757147623dc58c860319461d9c59b809f0686050414e80b11832066c54b404997aa08d4199855f02821e8419640398f0a12c409184ac806b007c19c859b0ade173c47b88c1006a007c19c859b0ade173c47b88c1167a) (q (ReplayFast.packedGroup 6 0x88c1148bf5170a0a6c2cd8e2d1c6e2f5c326846108ce0ce4036801b088e30e411d8231173215440138ef7069e196478084ad09a600dc0d68239202210947ea8bd50b22390c7f487cd179e00cc01f8f850cba00f45ea8113022e1a1458b844b147602ec0718a13028616ba01ec8950cc6073c17881a70a9e402447c89e517863d3c5b6833b094e2d92019cf47001a39bc057801f1bbe35cc12b8893044608a45fa8b850536166c7168e3717ae19342308467067201b400d8447187208ec1188b990aa2009c77b834f0cb208e480884251faa2f542c88e431fd21f34075857d1e9e2f0c17d8033179e3d1c0068e6f015e007c6ef8d7304ae224c111822917ea2e1414d8e2d1c6e2f5c326846108ce3bdc1a78659084a3f540758f4f17860bec7868bd50b22390c7f487cd0226045c3b180bb1abe0bac3c7833b0c1e184c6f98be90a8623e405f82830cce3d6c18184528067225433181cf05e2069c2a7900911f201845f440278672088c12a820d05c6140c549401b801a1a9c0d681a5084a328c7a38e6f015e007c6ef8d7304ae224c111822917ea2e1414d859b1c5a38dc5eb864d08c23f5419c806d17aa16447218fe908ce1f345e7801b007e14bc14f85091f0a01bc2198ef71e020d3c32c865d004e042c0838ba9016d009e7ea8f8508ce196432e82571c6e2f5c77b8f01025214bc58b901117aa16447218fe91e8e1f340138239108e37cc5a68bcb0cc62d940e7833b05e22db415a4027814e225423d885500d629945318f5b0d2206fc1ba874d13a227344e38b9f11462ef42f28a150529006e8088f47001a39bc057801f1bbe35cc12b8893044608a45fa8b85053638b471b8bd70c9a11842128fd517aa16447218fe908ce1f345e78f0d03f615f432c807b1dee03ac7a78bc305f6006c085810702222d7426e8d5f1be6150c30a80bf17d20a0c7ad88f9060602ca00dcf47001a39bc057801f1bbe35cc12b8893044608a45fa8b850536166c7168e3717ae1934230846703f619642128fd500f603ac7a78bc305f63bdc5e7901114761a9c0d28c910b0603545ea83390f9a006c11c823b046208040648685014e00cc00686a7003e3d1c73780af1bbe35cc12b8893044608a45fa8b850536166c7168e3717ae193423081fb00f6006c1008231047608e40758f4f179e28ec0d28c910b0603542128fd51c862f5419c84670f9a1a1440a80a7025200f432c8bc305f640442c88fe91e8e35cc1118ddf004e029433181cf05e2069c2a7900911f201845f4403d89a60004146808d013a146c0b6807d0ebe057c41885110b66144c31f82cd025616a41644033825200cc08b8113006e04ec2b580b1029d00ce2698b130f560d9c28d87470f9e3e140198b4d007a0292064c2571c5a38dc5eb80eb1e9e40445ea85911fd2225433181cf05e2069c2a7900911f22fa4309860f066e0cea05dca3b0d6612ea05bcef7202237cc5e58b6506762db47a78bc313ca23e433381cf05e2069c2a7900b1fe23f744ea8613176a2d746af40b38cce114a030c61300c2183a052c685022e09240898b4d01de29ac43f847680373bdc6488583202210947ea859b067201b41118589042e1e147c280331ffe13945a684cd099e006c0c3803d12a605842888115021d01ee7a3800d1cde02bc00f8ddf1ae6095c449822304522fd45c2829b0b3638b471b8bd70c9a118423381fb0cb23c345f38bcf202228ec2128fd517aa164472183390f9a010c052810b020e0444001863d12da13745df89611be601cc1488bcb072221445b2833b1e0623147a78bc305f602cc7a38f4f072210242be8f0d0d4e06b42cd8e2d084a3f5419c806d044608a47218bd51ae61f347378239141e162410b80b904ce313c7c2808501a22bcc6af807b05aa184c08140b3816204c2052c6a7034a00346488583084a328c06a859b067201b400f822304522f5405284090086166c19c878504ce234c03982db0082056454d83910a4e247413a837b010e10b2052c3b1187212b411d823100a604ec40e87bf02d62a6c5ba89a9123a140c29380a4816316bc509887e80a708ec204859b0672088c16d82d700822dd40b2816d00a60f143fb40a9872604c2052c8a911461d3403eca9306620122034cbd50d222e841cc400790e2001a02fcbad17a900b6299805e803f00b421f801f005a112c58c8a70809b2f540e2874d0d5a09a4043816e806337cc24c84671e8e0034057877d05f6279411281cf05e2069c2a79009043e3f744ea8f630d1a3d3c16180ea805b2c6400f8a59001a00b40d187f314e100b600f802d0b9e296458c8a70805b1a9c2218b190ece007c52c8bcf17aa00c403b80fb067206940d581ad0b3603b401f85730992232416f88ed166e1b0c41888a915962b34034802d01721144276855f0d1601f4356862d009a1b4414e8871070205042268a2f140101f640a8669053900b659b88ed16322f5403b802d0d5a18b41d0804d0d1600aa03bc879147a1c92015cbd500561b42034cb3711da2c645ea8b39154a2a9c44186ad0c5a0e8434585f5009b204414a844d124d00c600f80310b9e23dc62d4031803e2cec5ea8339001a2f3c51d88f7088629643b388b5006202e40268bd51632296456788f7147622d43a68767167603ec19c81a5076200042cd857309921c6c2f886690abe2c32026c5770ade) (ReplayFast.packedGroup 6 0x402c7fe8fff09ca3fc426587c71fba181c16e403997f205742c5402f801a39bc057801f1bbe35cc12b8893005e16b45fa8b8517aa164414d8e430a5e01bc1478013003617447c285cf202216fc2e2859b1fd20ce42338f470f9a2f3c21280911faa38b432684610072081c05a86cb00fe14246f988471086214477b8bcb13fa027c780834f16ca285432c833b0cba2db47a78bc3071d00e671684251faa03542d68e431f0a119c7a38d7304461f346ef8e6f044237cc5e58b6506763c0c0e686590cba1f345e58b6506760a3c7c2859b1fd20ce42338f4700723bdc5b68f4f1786279447c8667039e0b9c0d3854f2012402c2728ff10f8e096c7ee884313aa0e2c5dd86128073079c51d838a805f2f3c006801b0ba228ec2e7838b1abe15f47868f85202216fc2e28fe908ce3d1c057801f1bbe35cc12b88930f9a39bc21280d51faa38b43e18e3711f62e1432984611be62f2c23e81d1029a196432e803f001a006c2e88f85084a3f547a38f0d0afa02bc00f8ddf1ae6095c4498e6f183e166c71688fb0ca6118423387c3170a00f46f98bcb0f9a38dc23e81d1029a196432e85cf179e1b2c55c8b41040e00bc0078339077e132406a8a3b0716357c80885bf0b8a3fa448d8915123a00e42628ae1099a1f1c17083af058a311c5e189e511f2199c0e782e7034e153c8058ff11fba27547b186131eb60b544e588051c8500e6249803905222a8a01ec00d005e003c29382471e8e3c342be80af003e377c6b98257112639bc00d8c1f0b3638b447d865308c21f0c5c28339077e13242128fd501aa2f3c2e88a3b0b9e0e2c6af8f85202216fc2e28fe908ce088c110821b046a2f5472180910b22053432c865d007a3f5451d838b008630ec07180ef00ae03e407e86c50c7e2a1c43089210d322bdc14c403d81d63d3c5e189e511f2199c0e782e7034e153c804900b09ca3fc43e38fdd05d61e3c174402f9e8e3c342be800d015e007c6ef8d7304ae224c737801b183e166c71688fb0ca611843e18b851c6e0ce41df84c9084a3f5406a8bcf0ba228ec2e7838b1abe3e1480885bf0b8a3fa423382230f9a00bc36584ad1be62ae40bf8785179611f40e8814d0cb2197401f804311a6099c48d82db00ce010453f8158805f3d1c786857d001a02bc00f8ddf1ae6095c4498e6f0036307c71688fb0ca611843e18b85084a3f5406a8bcf0ba228ec2e7838b1abe3e1480885bf0b8a3fa42338223043608d45ea8e43012216440a686590cba01642cd82230086014c4698c3b064e038c3f687bf02e605c4017803c80b303ac7a78bc313ca23e433381cf05ce069c2a79009201613947f887c71fba1814174403f81d63d3c5e189e511f2199c0e782e7034e153c804900b09ca3fc43e38fdd075e0b7201ec0731881006e47b801a806703b40a88677016a134a00dc00d044608a45ea859b06722f3c036801b00b2148421f845b00c603540d6834d007a00cc2b085d3051e00b4580829f057a04242778a3b11520d9c1ae836b10a200fc10086cb15da16e420f80f30716036201fc223044230dc1b08be302e2037c20a80ad062500ce01e800d00360ce42cd806d08b606b41a68b17034a10fc290822304522f545e78a3b00660ce4006859b00da088c1148bd5179e044c12481170d0a029c05d81290f56263c4eb84ad0d3600dc07186ed18c500ce0198ffd1ffe1f4c44a8af315c208741bf863d076602142cf8291032e214409485b308ae1dec36586f3007d00ce7a3800d1cde02bc00f8ddf1ae6095c449822304522fd45c2829b0b3638b471b8bd70c9a1184233833900da116c0d6834d1dee0d3c32c84251faa03ac7a78bc305f6069421f852117aa16447218fe90f9a2f3c3318061017a08042568f851be614fc3d589e5179604a447c8b65067600ca030cf47001a39bc057801f1bbe35cc12b8893044608a45fa8b850536166c7168e3717ae19342308467067201b422d81ad069a3bdc1a78659084a3f540758f4f17860bec7f48663087e03545ea85910f9a088461b823b00c214843d183f918421f3c24e40619f0a279447c900906d240147f88fdd13aa184c3078337067500fe42b8926807b3d1c0068e6f015e007c6ef8d7304ae224c111822917ea2e1414d859b1c5a38dc5eb864d08c2119c00d833900da116c0d6834d1dee0d3c32c8f01084a2c5c0d2843f01aa148402c8fd517aa16447218fe90f9a2f3c11c8c5d141e162410b853f1be602e436587ab1f0a2f2c094865d16ca0cec5b68f4f1786279447c8667006615840168451108e13bc3e38a3b115200f424b865f11b204dc494403d9f0a3f545a6900906d20e2c8028d5f1fe22ed448240339f0a3bdc5ea85911c863fa42338f471e1a183c2be861313aa3f747f8900b06d2401414087d30c2e2ea407486111abe3d6c1578b5d139a220a00dc01f001a0ce42cd806d0036111c5cc8551035a30e4118823b1e8e39bc0578ddf1ae6095c449822304522fd45c2829b1c5a38dc5eb864d08c210947ea8bd50b22390c7f484670f9a2f3c0138ef71e020d3c32c80330216041c08884dd007a00fc7c2865d016d00f601980030222042c00f800d0672166c036801b088e12b42698037187208e4111822917aa2f3c51d80bb0c7a25b424280e312c20b0439a829103162b142d740339e8e003473780af003e377c6b982571126)))) (q (q (ReplayFast.packedGroup 6 0x7c0018bcf067203545068c91162e002c05e86cb1571002e1b883631476102412a8043044608a45ea822103be30dc2ae8a0f01ca036c3598729047615242dc800b012a02ac1d2400391ee000a005ca6d17c6140c0ad4003801e173c001844b00162c5c538400f8006003c05c80b50d39003e006801f0446005c001844b0016088461b8215047606b42a8802700360ce4115800f08762a4c01b845d08ca056200dcb17159e003400f8003044608540058229186e08ec1108551004e06b45e78bd5141e06940e2855b1476006c5e78a3b0016088c5ea8a0f038a000c19c849f0d3a00dc4f08307073e025421b86d1043a1bcc071401b97aa01a42fb8ba10d2202a411f40178006002c59d801b002e02e405a869c8037173c5ab40179e8e3c342be800d1cde02bc00f8ddf1ae6095c61b82350536194c230889317ea2e145e7800b17aa01dc11d8239044228ec45a8b3b0006112c19c8467044608540d28ab70aa2071412f81fb004e28a45d08b8b0cb204641258f5b085e3f5438d8b170d5a1d945b48b7d13f622a42c5819d09b240440188f8507f201340db819e801f2fe419c851d0a02062408680390df21bdc2c58545008a2864454896f1245000e0058339003e088c5e7859b002e14bc1478003017a1b2c00d8a591946003c256801d0b9e17142df820716ae2c5c55488470a7e01fc4fd86c3108622a429389fd005628641bd8085018a032c11b816114da105418f401d802e166c016801f044614bc14780031946002c52c8339179e15bc64880d50402160c00e88470722210c00b800b001a007c297828f0006006c6518a59162e088c19c859b005a035405a806d0ade08046488583003a08a45ea80b913ae1b2c1c8802f001629642978129156605f40ba894113f606242b58415080622a461e802113bd00be017818501ee0a3c1c884750ad60c2c1878c3d18be0eac11e824e805f0ce400b828f003e088c2cd852f0006006c0058a59194600b406a80b50ade08046488583003a2c5c2cc8fd5017a3e1405c8c83179e0ce4147800d003e088c114859b07223d1c73780af1bbe35cc12b889317ea2e1414d80910c9a1184233806d00663bdc1a786590cba3c042b781a51c5a275c06a8c91005a002c52c87cd1be600bc8088561057a114424e8c5f06ce0dac20a82370756092402d842116ba0382017cef717aa164426e8e4309322f2c5b2808f1e9e2f0c4f28225039e0bc40d3854f2012087c7ee89d50c263d8c17c8f5b1abe2e844418b5c801f2964091800f158212d2015c391123e099411b402185ea10aa00ec01d0042060c08f84b500e6078c26180790196031c454824f0091006e2cd822317f21614051801b095a09ac2c54003802e0a3c297800d0b36002c19c8bcf044230dc11c823504762f5400185cf0b7e109452c8ca319122af455f88890d0a214451d871b005e1f7a001c59b0672000c2c185f88007003400b8223042a002c61b8235034a10945e78239038a328c38d800304760884147852f0b360ce401588430722096c08f84c3096900ae0068017044608540058c37046a06940d58425179e08e40e28ca30e36000c58b8bd500ee0ce42cd8a59006608ec110828f0a5e00bc1c88851005604cc3bd8751094a3154493402f8006008408f84b515a6078c26186c31136096c3af8851106204c200dc11f097a12d200bc00b002e173c59d8c88802f002c5e7800d002e02f451d88b50172007c111822917aa006c36580b90b360ce42c282730a3205fc13580cc80373f5452c8ca3162e2b3c2cc81cb0e9a2f3c006801f044608a45ea8685049213740058a5909323d1c786857d1cde02bc6ef8d7304ae0a6c329846111262fd45c285911c863e142cd833908ce1f344eb80911c5a07ec32c865d1be62f2c5b2833b1e0623147a78bc313ca089400d828d0446010c20488d304ce0b6c169804100e205644a983910a4e0a94266827480373bdc307861313aa3f74129900906d24014314861701d218446af8f5b055e12e433989c10bb9005e00580170b9e2cec5ab4017801a30dc11a82390016088c5e78215034a071451d88b5084a29646518b170395002e47b803d001a39bc057801f1bbe35cc12b88930036307c111802f0892111c256821b046a2fd45c2829b1c862f54110842f1faa153422585d11f0a173c80885bf0b8a166c7f4833908ce3d1c3e68bcf004e2c5c77b8df310962f2c2308b6717ae3c041a786590cba00fc00584c3099e08ca005c00b01ea0bbc3c3400b80160a3c7ff84e512ee133412d8a93082a100c1bc827907562f7c041801704f5002e33181cf05ce069c2a7900911f227943be8bc31eb63d3c51b800b16d900fe006801b0ba23e14017842f1faa3d1c73780af003e377c6b98257183e088c2248447095a086c11a829b11262fd45c282210a9a17140138ef71096118423387cd0b9e37cc5e58b6717ae0d3c32c865d1e022f542c88e4320223fa47fe8663039e0b9c0d3854f201223e44f28bc31e9e2db419d8e2d16c9002e1c5800a807b3d1c0068e6f015e007c6ef8d7304ae224c00d8c1f044600bc2248447095a086c11a8bf5170a0a6c14284611c862f54110842f1faa15342e88f850b9e40442df85c51fd2119c3e68bcf004e0ffc0bc8df31abe19645e5865d16ce2f5c0758f4f1786279447c8667039e0b9c0d3854f2012) (q (ReplayFast.packedGroup 6 0x1462f08dde800f2f4c5e6800700a2235c0028bd080a317441a0845b179a001c4728051162e11642258071195605a2028c00717a600145e84007884a001c4718bcd142e0f845e740319eb6119c23c40078062001c1a085d108b500c61a085d106b211242238bd10f820f9a003c007006201447a38bd3068217441958571179e019c4728e6f179a2294786857d1dee390c6ae862317aa164410484010ca61184716827f17ea2e140bc805b20223f545e68d7300a62f446f98bd70f9a0114075833b1e9e183c030861305f602fc2a18ddf08b21d9c592844b119219ac323406791ca25a2018c5d10682116c0288f47000e3c342be8e6f1dee390c6ae862317a62f542c882090802194c23084671eb6195c58b88e50ba22f348088bd11be61f340c98033179e35cc4498ca916ce22945c28bd702f203ac22c844b126e38b45818b3b008a3fa419d860f0062377c50b806e80a3019c2e8834b11ba01445e8406797aa2f345e98a2311ca1cec3c48b17114e2e042e8801108b224dc2258449127224f402a87c104262f3c11c87ee805b288c5c088a7162e1cec02c867500a9001e5e78007179a00b42e8807b14460f72016c02d0b422f340038a2317a619e447680671702229c58b873b0a76026c1a8833908c60d8c4f989e916862d7c39f89c502ce07643af8bcf185a1acc3ea8a1c80fb218c2cb407b8d662f3a033c5a106722a02028c5d107ce0304061869c805b2f5401685cf000e019c0288bd5005a25145c74067979a1acc5e7405197aa019c016cbcd000e288c5e988ed00fa00b434789b700f60d042c285d10ae100b65e68bd3000e01f458b88ed13f2229c29d843d170219e40418bd117a60144016408384b219243b681e100b21d7c3d98b0b03d6080c3bf85f080fb229c51188ed162e1adc02c893f161501ee4538b81179a288c33c8b1700f6016454c873f0ebe0d5c47589bd13ea189419f407b979a18ac09e8314800f2f3c00384551799001e00380678682173422d400d85b20d4a003cbcf001a001c5e8802d11da2f3450b83e0805b0ce42cd80a1084a0a3c58b8bd3179a174447f8881043200b4195806d06a200445e7825b012a1f045a588ed04a2285c109862717aa21f4359823918961c4c3718055008e226c40485eb15ba2cc40fe86250bbd00f611f867307b1001e58b8bcd000e019c5e8803d001a174453780c1018601da033ca1711da26dc58186bb0d6e134201ec00717a62f345ea807b0ba2001c01e8bd3179a189c5ea8bcf162e019c3d987b511d62c0c225845880f7285c476868f136e1aec1ce403d8ba20304061869d0d4d001e5e88bcd007a003400385d107ce03040618076807b00f45e740778d3a314a003c007179d01be5e6862f101611fc335855e800f2f3401e8bd30ba22f543488007174201bc5e6803d0ba20304061869d0d4d01be63f8889157e3222003cbd317aa2f3401e85d1068215c42c2832b162e001c2e88bcd0c4e0304061869d0d4d001e45b806703021ed463988eb08b20044009844b0f82285c63f86b317aa1a4458b8bcd0e261c7451880470dc62b5c2f58add03662e7c411800717c9019e5e6803d068217442b8858517a60cac410852b08b2112c50b88ed008e1acc38e400d97a600340028bd080a300145e8400d97a2003458b8a5911da01ba006c067179a0df45e9800d179a1e543cb8101179d00365e7859d0a5e04bc1a08353046a1ffc4468a07001a01dc0284067979a2f4c5ea806706a62f3a03cc06113ca3fa42b886630b0a3f54025406797aa2f345e980670f2e1ec46408b17109a2bf4268866b0f4e09a4510881306fd01de1f98a6c80e708e403f40718f2e23c4581406f96762c2a034c6130cfd019e58b88e5028632ac2eb816880c3119c5e1405b88ce1962018cf4f1ec6082c5f483170c220a0c01840599446298c532822f11d62c1202bc5951559014e5e68bcf114a35cc6ae8e3700ba2f42026cbcf146e1c6200dcfdf04e2006a024cffd1ffe31944dc87d315c20e0423b404580661e3a021c723173501065ea8127046a16745db403f979a1acc42d8be4807b28dc1c540398a82119c141403784fe074a015cd5d179a2f3c6b9802a8067357458e8bcc80630c0c29e400f9fba094c00f800f039e3fa41788499054500be80583688057229417c4027a012126415b40219e1a090a00fc2250cce12647f4401d8e422062001c00317b1003620d85cb0981002e5f382be800723dc005800d0446000c11a8395017202d434e4003803a002c2258003001a007c1118bcf141a00845a18b81162e229c39989f50a4e1d7c5af8c2f00aa2dbc0ac8a9b0492058426c869b004e00ac5288125152100ae2248447050e12b461b816d02ca12ba013c2490d362f540068223179e174405e8217068a283c0b68165034a071414384ae804310bc005401d8006009c5e78a3b00420964362801c804f000c006801f0086002c22582230ba202f410b8345035606b4013816b0915009e5c082fd114d0086217800b91ee002c2e88003179e28ec12c86c5084a007650188a7162e026a005c8f70015006e0e782530551002e19c8003179e002c05e8a0d0d962ae2005cbcf001a088c1148bd5141e15740d2800317022834005878912ce005c58b859b03be17e200bca3b0d662f6a007c65913aa19747ee86671fe2402c153400b801a) (ReplayFast.packedGroup 6 0xc5c3e68bcd142e40440008b3b114a3d6c5e9800717b2068c5ea85911c8638b460f8e6f0afa3c3477b8d5d0932139c0378ddf1be60c0c13e801a80572f4c0038bd903462f540158bcd034a007a015c01514b22c5c24c8bd3000e2f6460f843f0886328c2cc8ef700023c347378bd3000e2f640d18d5d0c4638b413f8bf5170a2a240298bd71e0203ac03a8f471e9e00c42be80370802194c5fb8065062e3f541128f5b1ec6119c5e68bcf114a35cc5ea85911c86307c5e8803d1be61f346ef83030072065200acbd3000e2f640d18bd5034a2f3400f801520223fa477b80011e1a39bc5e9800717b2068c3118e2d04fe2fd45c28a8900a62f5c78080eb00ea15f401b84010ca62fdc0328c1f1e8e110c2338f4f1faa00c417d88f90cce073c01582f10fa60a8a00fcb81005900565ec8bcf003e10fc2cd8bcd06aa15cc2648007034a2f640d18bd5179a2f3c21386b31446307c5e9805910422ab43c48057002a2d7c0238685011a21e40fb8802805b288c5e788e5104227d45568789022e164c342808d13c625ac43186d708ee279c1c0401f97b210fc2cd8fe91dee00047868e6f17a6001c0d186231c5a09fc5fa8b851512014c5eb8f0101d601d42be80370802194c5fb806517aa307c0d28bcd1e8e00542338c911e9e3f54264803110420bec47c801f00573d6c0008bd3000e2f640d18e6f1c5a014c5eb80eb1e9e3d8c5e68bcf114a35cc5ea85911c86307c2be8f0d1dee357401e8ddf17a237cc3e6830304fa3f7c3148281005d009e342808c8003001c00081a317b100062128bd317aa2f3400086791446001c0d28b81114e2c5c5ec86dd004e1114476853b00f60ce44c283b50f72164c40a81530dae17c41508a010ebe143c616859b1389009e5e68bd300022f5401388ed00f626141da870911fd009e476868f005900060008007183e2f62000c001179a2f4c5e8800517b2001c4768a1703462f545e7801d8d1e0034082868f0d7a003407e8ca6800300ac0008bcd179e01fc50b800717b2068c5ea8f47202239bc7168df31c86027c77b8bd10c46064c1618f0117a6164419d8b6d1e9e1f347c286b304fe2fd45c2834f00c2279401b84011096118402d831708862f4c5ea85911c863f540138fd517aa2f3c3488bd30b22390c00381a511f2087c7f48fdd1742098c00e8068804f007c0e782f1034e153c80480270fa60074309400188862f4c5e78bcd0d66312c015800717b2068c5ea868f0e8a0d045e881ad162e14bc00087450682068c5ea81ab035a080406183e30f822c5c5e78a370d661a3c4768a170d222f44297869d0ffa0a2c62f88470a7e22a41368237182614ec124856b0b1a134402a86d311b221e44fd8b7d16f20792000c04f07621a7400087fd115214ec268822f1636113a027cb1717a62f343598c4b17aa1a3c4768a17000e0694120804f1002111418a847f0386249c11780a109721d345cf8b8d10421dac5be8a8b03e61752015c07f20223d1c7378ef70c46001c5ec8e2d006e10045e981a304fe2fd45c2884b08c22f446f9819305860d3c7808bd50b22390c04f833b16da003c7c28bd3179e2f343598c4b084a105c5e88f471dee2f6400386231be6064c1618f0117a6068c5ea85911cde390c7168bcf067200dc200827f17ea2e144258461069e016c45f81ad00fe40440d28bcd1faa2c5c2cd852f051e1e0c47f8c3511020ed404a8097011a026444a808b00a202247f48a59159e1c6c356823f18da05bc125843707ee01ca007c0a300b63d1c7a78031062e3d6c7b184670a8e003c2128fd4803b2f3c5e98ef7179a00ac0418ddf10ba0072041cb170e81011e58b8bd3000e069440d804680ff2f6400381ab035a307c03f843506ca2f4203fcbd900fe10fc5e68007035a06ac58b809317a6068c5ea868f11ee13445e78bcd000e06b40d5809317a6068c5ea868f034a1acc6258691010a2e842488acf010502165ea8691104a328c0948821010a19cc40a87211106271c2ee40a197aa2f4c00381a5179a1acc625869101a5020e3a68bc080ff2f6403f8007035a06ac60f843506ca2f4203fcbd90142001c60f8bd10a52020c19c8bcd142e06ac0d682bd03462f545e981a5087e166c147851f01aa328c5e784f9190620843598c4b007a12e411f874d062a19cc29581c50c6617c411682390a4e14fc03f816117f60ea2050cbd3000e2f640d186231c5a09fc5fa8bd11be6064c64c8ef71e8e0014161834f01463f542338f5b006e192c42584610cae0bec7808e6f0f9a14a45ea85911c86307c0d28bcd1fd210fc6518bcf013e20843598c4b007a0cec6ef8b6d00563d3c30987730c2223e414186671fba3fc4805836901424012049c241012614ea051cf5b08ce1df2050cbcf1ffa3ffc3e98b4d15c202ec11c8846813f37cc0228bd0813b10441a3409b8f9a287a048c2d911da2c5c50b8c030d720e72003c00717b1023e596889b0a6d00f65e686b31896285c476803c8087010c5e7401d803a2f32023cb170e26301c023823f11d61d7c36f408d8ce61c843a5401d8ce60072042c6e3047e228c0eb40838476303a01ecbcd0c5e2174306803c80a32f345e788a51ae63d6c77b8d5d1be6011419d8b6d00ea0bec33181cf05e2069c2a7900911f200c43b98f4f176a01447a3407b962e285c4fa88a70c4a026a016c9890059))) (q (ReplayFast.packedGroup 6 0x5473780111e8e2f4c34785911c5a23dc80888a51ae63fa46ae8467084a3f5417d8663039e0bc40d3854f201223e45f486130042377c2748b1910ba1d9c2688b37041e25e4167878d0e4e2de427f803e802f2f4c5e789b9112a207c013802d10e2218c202401597a61a3c5e78691001223dc51d86b3109a21cc00e81210e1e28c42148a1b173900465e98989170228941ab845f004e2262007cd5d1ae62f345e788a5001637cc2bc89431c9a2f4c2c88e2d17a201144958f0d1eb6001423384250cae39bc7ea833b1e060b1403a87cd05f63c346ae8d73179a2f3c452800b1be615e44a18e4d17a616447168bd1008a24ac0028e6f06760b142338f5b0d6628ec0218fe9001e2f4c2c88e2d179a2f3c3598a3b008622946b98fe91aba28444438ddf05721dcc47c8667039e0bc40d3854f201226e444a881f0e26009c438887900f9003e7a38f4f0062007c47c8ddf0cce21740e7802d029100365ec833917b200942b8858517a60cac5e8800f00562f3c0048bcd0d6628ec02188f70002166c1a8800d1bbe13a458c8b250b8221743b389a511ea2a7c0438673115208fc0d88ad715ba1ecc411898711b22cac633856b047232bc1bd400d88ce2f6401285710b0a3f546ae86231ae62f345e788a50016224c6f98579128616040e98bd10f9a2f4c716847d09360c04142800f00563d1c2308591001a39bc53a81fb00b623dc3598f0d075e0b147a7806105f600547868d5d1ae62f345e788a5001637cc2bc894308fa39bc53a83af058a3d3c5e88bd90b3601b400886b31476010c7f48b4b0f82390c63f8021009a184c44a8022802b3e1464b80790029003634788f7179e003419c88730f6204844ce86ef0656005a015cbcf179a1acc47b8bd903de2b942ba867917020d042b8836d00560fb406080c30d3a2c4a015c68f0426189c18e8480804b2f345e78a3b0d662f642e888d4801f119c6ae86231ae62f345e788a50016224c6f98579128616045e98bd1000a39bc5c2901111ee1acc51d8591004a00ac7a38bd90b3638b419c806d06560d440088571084a010c3e6847d14ea07ec051800f1bbe13a458c885d0ece23d454f815716622322007cd5d0c4635cc5e68bcf114a002c4498df30af2250c2c08bd1000a39bc5c28f4708fa29d40fd8f5b03a60c0414284610cae3c345ec8fe9075e0b147a7800f003e3e145a58e4280572f647168d5d0c4635cc5e68bcf114a002c4498df30af2250c2c081d317a200147378b8506020a142128fd508ce0ce47ad85910d6628ec0218f0d1fd228444438ddf0f9a0ebc43d8f03058a2f9c00382cb00ea195c17d802b1e1a35746f98e6f1ae62f345e788a510f60ebc1628bd117b2166c03680111fd21f045a586271c861c4c01088950ee600d2015cf850fd201ac4d88027112900965e68bd90ba2235200fcdf317a23d6c0028f631cde2fa401083170c220a0c5d1801f0cce3f540a340238cc62fa4025401b942e2a1200acffd1ffe2b843e98bcf0d22290c02183d30091002e02e8bd0800f3c340054001800e00040d18bd880032f4c5ea801b002a2f3400080250eb2008a012c001000e2f4c5ea8bcd109a069401240238d1e024407e820e803700045e6801517b2006c2e688d680372f645e68bd30002001c00a81a517aa21340168b17087e0ce450b87411012148c0cc8bce802b00045e9800517a1000600088e517a6001c5ec81a317aa00ac0858015034a006c5d08b3b00be2f3a00dc01b1f0a008c0178fd480473fa401587d31dee00047868e6f17a6001c5ec81a30c4638b413f8bf5170a2a245e88df303260b0c0758f0100462f340d28bd5144a3d1c7a780610afa00dc200865317ee016c4f283170cc620842648c1f11f240240e3854f202210fc648401b80361092017c00717b2307c221401b805600540038bd903462f5401c80010afa3c347378ef70c46001c5ec8e2d006e10043298bd3034609fc5fa8b8515122fdc5e88df303260b0c0758f01004600545e6805b1faa06945ea802b144a3d1c7a7806105f620843e985911c86307c7f486630036001c5ec81a3179a06945ea802b104213241a08c1f00c5006e80881cf05e2069c2a7900911f21a3c0178ddf00360cec307861308ce2fa201cc76f17422b4459d8a59100d00be58b88e50816023c54188848057109400a800717b2068c5ea8bd3034a2f344728b1700562e0457d85250a561b84203402b805640440008e6f0c46001c5ec8e2d17a6068c13f8bf5170a3d1c0bc8bd50b22390c5e78d7300a6027c5e88df317ae0cec3e680eb0c1e3d3c3098061000215f47868e6f1dee3574311800717b238b401b84010ca62f4c0d1827f17ea2e145448bf7002a2f347a3817900b63f5417d8bd50d22229447285911c86307c0d28b5d007a0094004808d1bbe216443184050a8625ac3ad80be805b19cc456402b97a62f3400381a500022f640d18bd5004a218c42c801517a22d74344811711ca285c5c98a35179e1acc004808d0d0e10142b5896b166a257c4e185210141009658b88e5142e2d74012812c803f2e8c20882ac80372f446f9809a802b001c5ec8bd303462f540d28bcd003e00ac00080151dee3c347378bd3000e2f640d186231c5a09fc5fa8b851512014c5eb8f0101d601d42be80370802194c5fb80651ae62f3c7ad8f4708ce3d3c7b1803117a2) (q (ReplayFast.packedGroup 4 0x1c5ea8bd117a60024002800b179a2f3c51d838a8017174400e4009979a2f3c5ec80090ba21acc00d400997b2001c5ea81a317a216745e78bcd001200741a8801680132f341be800717aa2f3c5e6848f191e3d1c7c28d5d0c4622946b9800b1126074c4588bd11be600cc007801900123c345ec81a3046a2934093859d03b6010472280131fd200047378e2d001a22cc12a87cd0426086445081fb14ce0044014817508ea125428d852d09061a6c0a5818d0afa09bc1638ddf00760a942a98325002a02041cb8570803b068c00e83e914dd007611a81a30b3a15bc03684470f82084a00ccbd9000e006200bcb17003d001e0038bcd179e1152009c00b0269001e5e88bd9000e1484000843f1215001e0008bd9000e17445e887690026262a00ac01715f21df44f2831716c62d847b189d51746199c00a801d05e1007e03888ed1956040200ec1a7003a027480583a2803b40241d140179e0622fa00ad011039d004603b8bd8801f002c176400d808a2f42004c3010509001e5e68bcf0d6628ec021800d034a2f648088c1f0346390c7868d5d0c4635cc452800b112637cc2bc89430b0232647268bd30b2238b45e8804512562f9c0e98301050a001c00780111e8e07ec00a8e6f06760b147a7806100b61f345e68bcf0d6628ec0218009002e) (ReplayFast.packedGroup 1 0x17a600040018bd080032f640038001000a0acc5e68bcf08a9001e5e88005000213ec2e7880e800b019c5ec8005087e001c0da400597b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40408200800a00000004000000000000000008000a000000810240040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40408200800a00000004000000000000000008000a000000810240040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40408200800a00000004000000000000000008000a000000810240040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 45, 52, 59, 85, 87, 103, 174, 205, 207, 219, 229, 235, 242, 250] 0x40408200800a00000004000000000000000008000a000000810240040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j11.mp hpred)
