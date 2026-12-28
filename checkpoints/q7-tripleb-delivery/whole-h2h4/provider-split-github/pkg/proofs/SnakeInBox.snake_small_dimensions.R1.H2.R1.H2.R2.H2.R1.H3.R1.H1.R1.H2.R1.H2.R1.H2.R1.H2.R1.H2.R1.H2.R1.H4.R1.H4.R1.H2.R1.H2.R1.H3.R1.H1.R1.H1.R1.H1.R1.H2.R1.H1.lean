import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14e8ec)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c6588f)) (.fork (leaf 0xee1d439853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d22a452889) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da39452865)) (.fork (leaf 0x1ba2f45089d) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x184f022aa)) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c48851)) (.fork (leaf 0x1ea1d439835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba334658c5)) (.fork (leaf 0x1da1b43284d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19623445883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 53 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 60 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e72a2)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619431823) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xcd593242))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c4748b1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b435865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c53867)) (.fork (leaf 0x1822844e899) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0x129822))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2bb)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635469893)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622b448831) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744680d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(start h 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150870)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1cc29833) (leaf 0x120890))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1da2b45282d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x2023e4748b9)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1578fe)) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1bc34867) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d639c71863)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x10e1d1)) (.fork (leaf 0xf21dc33837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c457831) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc2782f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x4e01c)) (.fork (leaf 0x1822e45a8a9) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17def42a6)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda19431825) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x116a2b)) (.fork (leaf 0x16e2644b893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c63897)) (.fork (leaf 0x18628c41803) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1151c5)) (.fork (leaf 0xd219c32849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3a472865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x109151) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762d459833) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b634c6585b)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x18620c21803)) (.fork (leaf 0x17e2ec5983b) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f8ee)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842f851) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a625449883) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61d439853) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b435863) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235462855)) (.fork (leaf 0xf61cc3583b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722d452895) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1568fc)) (leaf 0x19631c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d42a835) (leaf 0x124818))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822c4578a9) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0x11b806))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x5)) (.fork (leaf 0x1722dc54839) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a6ed2a4)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c31843) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c22844e891) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3646b897)) (.fork (leaf 0x14622c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1dc33847) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11519b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021e43b875) (leaf 0x12681c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19a3144684d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 57 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x173ee02a0)) (leaf 0x1822f45a89d)) (.fork (leaf 0xe61ac32863) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3546685d)) (.fork (leaf 0x16a2644a893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61ec39833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023c4768e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17e2dc59897) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2b3)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744888d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x6a054)) (.fork (leaf 0x1f22e45a899) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1816fb2a8)) (leaf 0x118a2f)) (.fork (leaf 0xea1a432825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d439835) (leaf 0x123816))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b42682d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c629451883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21c434865) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762dc59893) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c437851) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1722a453889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x19222424809)) (.fork (leaf 0x1f62ec5989b) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 59 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16c6d129c)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12e25449883) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be344678c7)) (.fork (leaf 0xea1cc31853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d22c454889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c63847)) (.fork (leaf 0xde1b43584b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea39452865)) (.fork (leaf 0x17a2744a88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x185703604)) (leaf 0x1a631461883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d639471863)) (.fork (leaf 0x1b22644b889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1e638c59873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x19a32c6288d)) (.fork (leaf 0x1da1b42682d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19623c45883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023c460881)) (.fork (leaf 0x1822e45b839) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x152874)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c31843) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xce595242))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17e2c45788f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43582d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1422744c821) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc758db)) (.fork (leaf 0x16e29c4b837) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2bf)) (leaf 0x1ca354648c5)) (.fork (leaf 0xee1bc33827) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635469893)) (.fork (leaf 0x106a0b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x16e2d4598a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d638c6586b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15e2444788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2ec5983b) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x172ede2a0)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xce19431843) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61ec39863) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3945686d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2e45b897) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x18c7112ae)) (leaf 0x19a324628c3)) (.fork (leaf 0xee1a433827) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622bc48831) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ca2b452825) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2344580d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x5b036)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x154878)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xea1b434865) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d439865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21b43284d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14e29451883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1161fb)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a433865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62d459893) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c43786d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15229c52889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1322240c809)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16fed829e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842e821) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16625c49883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be3446784f)) (.fork (leaf 0xee1cc31853) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1da2c45682d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1f61ec3985b) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722d452835) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x188f0a2ac)) (leaf 0x1a632c61883)) (.fork (leaf 0xee1bc34867) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233448851)) (.fork (leaf 0xf21dc39867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622bc54831) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7)) (.fork (leaf 0x1722dc4c839) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 61 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x153876)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122894))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e29c4782f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1822844e821) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c69897)) (.fork (leaf 0x14624c41803) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433865) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b839) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762d459893) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba3344684d)) (.fork (leaf 0x10616f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12620c09803)) (.fork (leaf 0x17e2ec5989b) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee62a2)) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619431823) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16a2744a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x121812))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023c4768b1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17e2dc53897) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2b7)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c456891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63b47586b)) (.fork (leaf 0x1171a5) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x72064)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15587a)) (leaf 0x202304588a1)) (.fork (leaf 0xea19422825) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce394718a3)) (.fork (leaf 0x10d197) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc32835) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c62cc51883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a432829) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394628a5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c436869) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1622a452889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xba1340e80d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16bed029c)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1be17c2d81f) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c6584f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722c454889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a432829) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1857032aa)) (leaf 0x19631461883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d432835) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc56891) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1da334658c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023e460881)) (.fork (leaf 0x1822e45b899) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1776e75cc)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe61ac33863) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa25449815) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x1622bc5388f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b43584d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c22844e899) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2bd)) (leaf 0x1ca334648c5)) (.fork (leaf 0xee1bc33847) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ca38c52865)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e6354698c3)) (.fork (leaf 0x105177) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a23344684d)) (.fork (leaf 0xde19c2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x2402803004003004)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1508f0)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619c32863) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e61dc39853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3946686d)) (.fork (leaf 0x1da2b44682d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722dc598a7) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x18bf102ae)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1a433847) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e639c718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e22c457891) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44688b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5602c)) (.fork (leaf 0x1822e45a899) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 62 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e6f52a6)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xca18c22825) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2644b893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21d439835) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10e1a1) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13224444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x10ea1b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32829) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d2394628a5)) (.fork (leaf 0x17a2744d88d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e434839) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10a16f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f636c6985b)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12222408809)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 58 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16f6d729e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842e851) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13625c49883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be3446788f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac2582b) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1887092ac)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1b22644a889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e234466891)) (.fork (leaf 0xea1942a835) (leaf 0x124898))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3582f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a473869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c6a859)) (.fork (leaf 0x13a2444688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x85)) (.fork (leaf 0x1f22e45b899) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 61 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17aeee2a4)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x122814))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac3282d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14227448821) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x18622c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc33827) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744d88d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b869) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762d4598a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3746684d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11620c05803)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1518f2)) (leaf 0x1822f45689d)) (.fork (leaf 0xd619431843) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61cc31853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c4768d1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c71867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16e2cc53897) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2b5)) (leaf 0x1aa334628c3)) (.fork (leaf 0xde19c31827) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae35469853)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b454831) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1161a5) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x6b056)) (.fork (leaf 0x1722d44c839) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 2 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x181efc2a8)) (leaf 0x2023045c8b1)) (.fork (leaf 0xd219422825) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce394718c3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c234467851)) (.fork (leaf 0xea1cc32855) (leaf 0x123896))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1b43284d) (leaf 0x11a804))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c728c9)) (.fork (leaf 0x16629c51883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19226444809) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1722dc5a899) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a432849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744a88d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437831) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d22a453889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 59 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16ced229c)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842f85d) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16625449883) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1cc29833) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc3686b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ca31452865)) (.fork (leaf 0x13a2544681d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235462895)) (.fork (leaf 0xf61cc3585b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15687c)) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d432835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622bc56831) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc35867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19626c45883) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x20238460881)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1528f4)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31823) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xced96242))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1622bc4782f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b435865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844e891) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3646b897)) (.fork (leaf 0x12622c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ee2dc53837) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x63e)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x10d19b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c698c3)) (.fork (leaf 0x108177) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1181f5)) (.fork (leaf 0x16e2d459893) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3346284d)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f62f45d89b) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(finish h)⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1736df2a0)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xce19431823) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d234464889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021f43a83d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722dc53897) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x18ff1862e)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0x12581a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x6604c)) (.fork (leaf 0x1722d454839) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1548f8)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xda1a432825) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d439855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43282d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16629451883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19224444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1822e45b8b5) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c437869) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1622a453889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10c15d) (leaf 0x15222414809)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1706d929e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842c851) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16626c49883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61dc39863) (leaf 0x120810))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1da2b45288d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b43582b) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744681d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b23544a855)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea2d452835) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x15787e)) (leaf 0x1c632c61883)) (.fork (leaf 0xde1a433827) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf21dc39837) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822c457891) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d239c54869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x87)) (.fork (leaf 0x1f22e45b839) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1538f6)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31823) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d439865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c22844e821) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ae34c63897)) (.fork (leaf 0x18624c41803) (leaf 0x12a824))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xf21a433865) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422744d81d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43a869) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1da3344684d)) (.fork (leaf 0x10716f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x14620c11803)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x176ee65ca)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0x121892))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023c4748d1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b9)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da394718c5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c456891) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235464859)) (.fork (leaf 0x15a2744680d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1558fa)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13225c4a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e234467851)) (.fork (leaf 0xea1cc2a835) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc568a9) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d636c6588b)) (.fork (leaf 0xda1942682d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c72869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11e23445883) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722dc5a839) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21e434865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da39462865)) (.fork (leaf 0x1422744681d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12789e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62dc59893) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678cb)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722a452889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a228448889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xda1341680d)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xade55e8ab9156e2aec08586a10d462fa215acfdf157e3f82159c9df13c2042a158c74f17d10abe085800503d90ab630f8694855727644e9810a854326e45ed429d949e293408242979c2638a2125ce5f04963982148c99b17b10a3e4df8c7713790a1636486be85071bb4554411ba022046c80942818d92041207fc29b01fd039605c80e4844b203c11240f9981e03e213fc3cb189e0f1a13ecf451ead09e67d381191f51098e818826284cf3144294411d823a40ea131c11d2071083e376820e84bb14ac617852084b3098c616825e84af2e9c578423796f208da12ac6cf021500de01b8bd684a721dc4de42518ed61afa127c53f0a4d09363a0873884831d043a28be8846f220c4da411da06a047481b423398a60f3a118c7830f020412113c971044d08be5ce8bbe845b292c0b1422b97b6289c4de422983be097a05ec0bd0e2d089e4b78104844b20940e9826084471c5c5e9422196d62dd45f440e581ca042a06ac0d517b1087e36a8bdc842f0a7c134421385f60bd407b420f82261dcc36386be81b72f4413a808d01b5083613a81d304c9082608986c70d7d081e4de8c95137508165ed8b7912ae26d2101ca5314aa0412100c69917a107fe21181fb8aae14820f9c9c503e507e61f183c903ef0dfc1c080f681ab03544cb81f39392042a0f8c69d17a107be2ab80a9046907b60808103020d07ae61b879083d32de45ed41e792aa256408241e5847e307411d41e187c62f420e2c40317b627144df40d597b2264c06a899683830ddc1b980f6837f415c833415382a63b020ddc1531d7d06de0a98ebc836b054c75d4125824a37620d9c1251bad06be0928dd4835b04946e941ab824a3742097c12f1b9506a60978dc8834f04bc6e341a5825e37120d1c12f1b8504d609a8dac834304d46d5419f826a36a20cec1351b4d066e09a8da48333002c6ce414f829e354a0c8c14f1aa1063e0a78d4e831b053c6a64133826634ca09dc13b1a45062e09d8d20827b04f468a412d827a344a093cd05024e04b467b4189824e33ca0c3c86d17b9058e5bc816191062aa20afc95717b505761ed83c882b72f4402580d682b31b9c39c41578e7e1b3438e4049809203da0aaced31daa22145ed41539d6a000475b415194ae2964082402797ae0cbc0138336827f2f4c38e8c6b0e3504de6958d2d013f18b404f8bd8826b36840898da2825f36fc3798dc0825336bc60b8db0824b373408b8dce8243363c6c68d69182235aa005c00b1afe362a005c15102a6053c6aa81411a8e04fc69b813b1a5204dc0928129025e04d4090800b20ca418c65c400b8016331a090c12119a904d609a8cde825f04bc6764129825233f2092c1251a1904de09b8d1a82a7355c6b34151829e05040998d7b1afa35a46b58d571ac6354c6a28d331a56302c6964127824e33840878ce2824f049c672414f9a9204546a54141826604fc69a41338282053c099812d024e341c6848d0119ea33dc6788ce50106338a0a7c13d1a2d050609d8d24827f04fc09e81371a3104fe09d8d26827b343c0018d10827734740888d1e826f04940998d0a824b04a40928cfa825304bc0948cea825f04d40978cdc826b04d409b906320c232da09bc00b198904d60908cd2826704940968cf8824b04a40928ce8825304bc0948cda825f04bc099906120be32d2099c00b198504be0908cd0825b04940938ce6824b04a40928cd8825304a4096905f20ba32ca096c00b198104a60908cce824f049466b81270252416c82c8cae8253002c65e41278242332a092c125024e417482d8cb0824f002c65f4125999a04865e68cc880172f2465d4009801231a4005411f8012319c005411d80123194005411b8012318c0054119801231540054007801230f40054005800a2fe40034117800a2fdc0034115800a2fd40034003800a2fcc003400180022fc4001411380022fbc001411180022fb4001410f80022fac001410b979e2f2c5f24107979a2f245f1410597962f3c5f040f797922f345ef40eb963e002a074cb1d0015039644c800681c7225c00340df912a001a06ac891000d034e444800681a3211400140cf9086000a065c705000d031e3818006818b1bf400340c38dee001a05fc6b9000502f635a80028177191c00340b98c8a001a05bc643000d02d632080068167180400340b18bfe001a057c5fd000d02b62fd8006814b17e400340a38bee001a050c5f5000d02762f98006812b17c4003408b8bde001a044c5c50005021e2e08002810716fc0014081800e16f4002407f800e16ec002407d800e16e4002407b800e16dc0024079800e16d40024077800e16cc0024075800616c40004073800616bc0004071800616b4000406f800616ac000406d800616a4000406b8006169c00040698b2e0022033c5710011018e174800480c30b9c002405b857a000202cc2b1001101560ad800480a30564002404f82aa0012024c1210001010608d80008077045c0004039817e001201ac0bb000900ce05c8004805f02d4002402d81620012015c0ad000900a603c8004804f01cc0024025805e0002011c027000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3d147ac43ed9e463cda1f5cf251e6d0fa67928f3887cf055478741539d0a054a1eece8702a50f6672e8e70878b396c73843c39cba39ca1e0ce311c89002e0058e20877f002c70f43bd9b06068a093c3bd024e35721decd591ae1053e81f814e836740f40a741a9a07e410a0d0d03d208504ee09d8e08831304ec703400b8276002c705413d831237c209dc3bd034206cc0d4813d027636ea1dec1891be90ede0c48df2829f41040a7411da0660472191d02106450d3680e834c82373ff408d43b59ff6046a0ddcff903750ca67fb81ba836f3e640db41b59f2e06d213ccf9504f20ca47d0427984f23eb20aaced102a906b676781ac834f3b340d341a59d9206920a9ce9702a5067674a819c831b3a4c0c6418b9d1e062a1a1ce630673393419ace37065b389c195ce11064b37f40d5c19b1bd5068e6c9813683370c8419281ab034636cc6c8819a864b376c6ee43219b0206fe6ac8d6c825b33c4096419199de04b20a7c1bf029e0644826414f829e41520dfc1bf064206448254321829e414a08dc11b201e0c94803411b823640620ddc1bb201a0c9480241bb8236405a0dbc1b706523e920dbc2791f6106d60da83291f4506d613c8fae835f06bc1948f9e835f09e47d54155835e06d40aa8ede836b0cb477641af86563bea0d6c1ad035e055476e41af865a3baa0d6c32b1df1069e0d381ad02aa3b6a0d6c32d1dd1069e1958ef6834b06940d381551db1069e1968ee6834b0cac77a415382a606941a18ea4834b0cd4759419d837606741a18ea2833b0cd4758418d836e06341a18ea0831b0cd4757418b836a062c1a18e9e83170cd47564189831206bc09e8db7034d06266ed8de0826f04dc0d681a5033a36d209bcddb1bbd04b60c68321026e062c096818906710ece2ef804b17a10ec67c883e51f1d0ebe5178bda8563271c4e182b103e50eb62ad82e085ab044405482d48247044c0bd814702450eae088861b0c290ea6088808d01090c665e987430631087608880a90109086e1228131043608721d3c1db0536163c0c1826a857b044c14242b982860af215bcab715720ae415b422f944e28bc1e74009801208ba156cbd10caa0ab20abc15717a50e965e8869718e607c20cbc261184609920cacbd3032a304c0cb40fd8a52314c29240bd817a2f4a07cc0f901f9083e52a820e8183045406043a38e3e2f4a1cdc39b17b10e860008852873f2a345ee439d800a226a08fc11f0b310e6634a8bd0872f1a5c5e84395937a2f6a1c9c9b717b50e464df8bda871f26545ec42bf80020afa1c6c99717b1046608c8a348717044c0914389873e2f621c3c1170e11035e06b8bd081b303645e840dd81ba2f42197c32f17ad0e16087803082cb045c0b2437d832a2f4a1bdc1130d7d0cde19b8bd686630cc45eb437195222f721b7c71b17a50dae38e8bd286d31c5c5e9436595262f721b0c11f17710d7e4dd8bda86bb26d45ed435b80122efa103c20717b5067e0888614831f00242d2404b80962f5a09ec19f031e365c0908d991afe360c6b78d570279063e6bf818e86b3071c1aac29b04d50aae7b682ab1edd064e0c98bd2840b2f6c441820486a738343a38e0e82b31cfc0ac43398672340a0c7c18f1b0d0c8e191902a869b0c8c8144137826e34ba190c3211a7900a65eb804500520cc21a5c301060a2ba218ec1d102220ddc18e43499cbe1efc73043479eda272c7b7406197ae0cbc0308330868b1d540e1810b000a041a1a1ce9b05463a621a0ce6d1cde397c7308e531872392a199c33317ad078606b8bd082b707840ad433f96022bc219ec58b04d50cee1e68c47078d087e1688ae88333271c4e18be88283255c4ad81fa8273090c11e413589ba05b424f41338de21cc2097c17504c104a608785c8824b04e410f8bd2801704a419d8125025e04ec6de81350016355c0998d5f033204846b9400b833204840a08d771b12002c6cf433b9bb63792094cdf91bee0cec6f381291bd10cee09d8db9035206cc0d0cddb1bc504ee0d0833b031e362409d81411af10cee6cd818f1afe361a0c7c13b1aea355c09ec1271ab504ee09381331ac1049e0c7833b067a04ec09e8339024d0cf609b8d3086770c8469f433999fe17b468043359d4e001c754432d9dc20014771432b97ae3bbc1828ef086533e6c2018f9c864b2f5c1928bdd1ffe2c54800432597a63ffc26290008647409c2a090248323411c08f9048829f413c0049050828304cc6b2814f064205046a1413383220c8c09b813286470c846a041379a5604dc5e8809b1a590c8669c80ab1a750c7e6c68d8f0d561a94085431d8122021218dc10b022a041a18cc5d70e3d0c5e51f830f96022bba185c2eb05f50c2637980ab0f4a08d217fc36b17ad0bee45a88bb079102ce39a82f30166042a17acbdd151e324454842f38e62030c39a42f186da0d8c08342ef9482290c08242ed8e322f4a175c3e317ad0ba61ff83ca85cf07240e580f685cb163c1e542e3894612b45f342e1910626fa16fc69b17a1086e606821a843b0914098821c85b307b4083804301c10b5e0ed81830b1e0a6c12f42d583960212168c8b311720412167c42f085a03da166cb5105850b265ec899719222662163c26104d630ec40042c393262f62072cbdb137e03944da42bd848a08f215dc2350476013c123c247020d0ae635386a917d1) (ReplayFast.packedGroup 6 0x9d40bf840e80e701cc273414982ce05221d8c07507610ff649b82f112820ff2004ca2d001114163b586c706f506ae0c881aa8a071bcc378823f053513fe45f88bd02090f361d78a2707990b865ed823b170e0b82147c28f17b506d67c381b489fb09dc1368be689f70414375876509e913e61d9832e89ef2f4c2e7847089eb1b2c1bd44e780de255444084e689e7162c29344f194220462277c7430e6d13b614d81e486c32d7c1b044a787620412233c5cb0251100e1ff83d2876301c4036876508cd0d9e1d8840285ff3bfc783411186ce0bfc5f3408f811e044414b84531bf500b65028bd8805700ac016821884f328dc1a240399ee600d62538f8304f100ce0198039043100be017803504310aee00f801905360aea275cbd1040231ac16f41378e8604da274c7790eee0412086cd8f021a363217fcf2705fe3ca2273c2ef10be0e821b3cf291e4e0d9c5eb432d9e4e313479441af865a06ba272c96d17b5042608486a517a1137e0b7817301ed0c161828bd689b3289c5ed4247848a091a26ac3750a7e14b2268c73f0dca1ce2183c557039a03f20f6c96712d60412066c185001a0c1c01e84d081930324066806103d913461c280f6899f17ac266c5cf02510cce5e9827b06f90cc65eb8333187e0cc223ac20308e900a60308029020d13262528fc68983189c08544bf83e62f6a25ec77b16fa2d1a25dc61f10be04120c3c18717ad051e0a38234873f0e7c5ee409f901618ac1cc409b8136027a25ccbd3096212d225bc76f16aa2d1a1cfc39f18fa0d9225ac047032512be44083a0847308f460782388957289c17044a9947211d65bc8b4683873c4c7988eff034906f67068e0f037a070c0834055842a015410c42cb97ae0b2c19b447197a61b4c5808368886714fc1cd43fd822e042a148cbd905220e3a1f3cbdd20123f64205847508650ede804843287630ec41fe41af88e20ec40d74279876209e20c8c191076d062e221818a834f110c0d341ad888606b20c4c44307cd04f60c881888277064409e412d832204ea02fc12d0322017a0cdc191025a066a088c191025a0442047c191025a023a090c191025a04821e0c00b07810ed680483b48237402408d41bba01206ea194d009065110162388404880711c420141b5876206d20dbc3b11f1a06da253c4711f7112962388fba8943195432c8104854f15742698401054e160c0c7449d8caa19640a8449982960e2a246c17902fa03da245c14d047912260c1818501ed12161258e6c88ff2bdc57e8be886332f4c18c85d70e8611fa241c10b06c621e4557448197a60e8c23fcc7d05d911f65e883e3007a035a23dc2fd060603da23cc635054111de222842488eb0ad47f4447385360992237c12d0322023c1a98296877f289c4fd40dd97a2036460380dc832f09d42c58196801706441df84751bf611cc237800a88eb0624005447388a6379a238cfb314a23ed20c8cdaf024a36c2096c471025a0ecc0c8447197a62f5c0c8804d0259110e2218bd687630ec45eb446f827a04ea236c4d5093d11ae1a98de881bf034c06f839480af015c01b838488d30f7c1e94467820a0a743778208852331cc148446589ae127a231c8831569117614f825887df11741f78bd688bb28745ec445b807e0e12220c73f0dca1ce2042c0a9010900265ba8008826f1cfc08540b986ba11041c880b90215049e42b83a08243049c090813688b30c0c17e81d088af3c1c78d44559c1a1d6c70744539c1a06e470744399f8a3f4a1b7c43906dd112e09986f108950ace71a8e3c83bb3db41598f6e83b7076c0ee80f683a3073c0e880f688a338343a68e0e887f10fc5ed444f872202e41ae444d8de204cc225c09d0e7111261bd8104888f3d947bb444580f601dc05080b288873b0c0c38ec488832f6c43b839101be249221fc43d03e60d7a114c29b045110f65ed8c770c6a107221dc369014a0daa21ccc7b05d910de7eb8fe8886b220c4924433876a0ca408e834d0342098c0d944318f76042a214ce3d1ca510862108c93084b17a449144218bd2248220fc621033d10765ed81f3021621dc1c8441b84be3084132441983a6105e29f852285a7203c4004187830e0b4c5ec441596a215040e68526882705c407b441197a20adc1b185d70749103e14c826a829304ac0a4838a881b1b4408543bd947628f4082436d84ea071c135412381ee0b9c091436395762af4085409f813e2f421a2cb0115e90d0e215842901ed0c5614c827b02d209aa189c313062a03da19cc87d07410cd67e18fd4835f3edc7c981ae865b3dc47c0432b9e9a3d7a192cf2b1e7d06967818f168317062c0d243239cca39e2190ce651cfd084e71c8e4e8223044471441ab9bda381202fc05f1bfd068e6f68dfe8337066c1a18e7a8337066c19c8e668337066c19a8e508337066c1968e3a833704441958e2a8223023c1928e14811f017c0d58e0080bf068c0cd8dee8063003c006810f00be084c01840858222023c0ee808486370db449b894106c60c6a142c74d037a0d12128ca3d02261bb43658250837f044c52487810509049e09383bc826f049c6c18137064236520d1c127034606fc6c2411b82360c8a1dac3b50645102e7ee8fee88133f747f644079fb63fb2202cfbd1f99100e7de8fca87fb3e2c0db43f99ed23df21fbcf6b1ef50fd67b48f7a87e3))) (q (ReplayFast.packedGroup 6 0x16745e98497092608b4144880f04c108b62ce846b17b6124424a8493045a2f745ed8bd312ae2c04288831916a2170426a8556845b08b45258b7911061b9c5598bdd17b6220c5bc8957063200bc072446b8b3a2f4c235880f092e0a242b3456b875e171a1ecc06b07b111ae0e9846a88f32f6c4e4847889331de42ea446b97b6124c248846b07060504290859d17b625545e9895917ba28dc2b286ed0bbd11ae235859d17a62f6c2498491082e121c24a84970ad62f742a08b010a220c6428681f30216130414883ef10be13e411181250d9212642f0810f020a18cc10345df85a217ba235c59d17b6124c24884170bbe16742498491082e121c24a8bdd17a60fbc27c8bdb1602144418c8a3709020da43a087450d9217c45ed888308d607cc50d8a110bca18cc51685e68be30b4403985ee8bbf177c31385f117b9177e2ce8bdb0926124420b85df17b917c65e98b010a220c6451b810b10f611aa2f7c4cf0209179e1508b6f17d1177e5e98b010632177a2f2cbdb03e611ac2f1c633040d17861d785c688d7042c1b1850d08d62aca2efca37059207cc061cbd3157a1b3c2b880c3027d177651b834485db2f4c3a185d705d911ae2ad85410a5108066fd846a8147028c10043d787f60f5c1e545db82260b4432c84a103ce17122ecc3ef140a0f222b1c6eb0ac5143e441850e8bab18dc1ae45d38bd6079a2e8c29f0679173651b86ed0ae229bc1bd446b80be11aa2e5c1f30c4e0b222d8c65d0b6117262f581288b8f0fbc50283ca8673217c52083388b8b217c19c454392ae150a235c29708d6023a1dfc953077d05de5ee886502ed170e42f887f0741170628684c088cf1d343aa810a839304ac0e4438b8bce119c08242df82560e2a052c5b705be022c05287348b6f02540578734893307fc24c81f6882f0dd420b45a3822a042a029c03700a516662db8104805f289c0174549926e042a212c54905390d36058842484c70d34131446f96a22f721f3c5a307cd023e2cc8d57011d0ede2cc8d5708dd0de62d183b6864b0de419243f186f20fc213ec37904f9017e6ab805e8337355c2cc819a8243355c09042978b320a5a1e0c5990781002e2cc800b1c62391a08ec5a30239098e2d182628b7f0de47a045bd8b3238ba2ddc5991c5916e61bc8f42877f22d41df45b7853a1bbc55445b5970a28dc1c2c8831565014e02983848a5714ac61985228b672e1c06045b187fe0f1a2d7c3ff078d16b64d4835c8b571b9c55e857088631ee421845a9807e00c2287cb850a1d169e01f8030896b00fc02e43bf940a2eb432e83be86432f5c2058b01096a2f4a0c6c321031916961968f128b472f6c8168b87205d0de679d83791e762f6c4ad8f3c86f32f641bc8f3c868339641a045999c46075471244859c96395c242441387c60f221abc3e30b310116022835706610d962648fd682ef2f7455d836481c705dc209404d876601345e940d381a6038c55945a18536106a2cfc29b02ea09ec2c4826a8b3b163c16d417982f205f40fb459b87fe0f2a2ccc3ff079d165e1c183c68b23091c11f457d9aae15f22c2c28d1e3d160e3fe8e748b031dac3b681048afb35fc090457b95e2327457744bb97b20a4425d82c88aeb28dc577457385461fc412c4571955e3254558456f82f606040fb456d82ee05c40fb456b88460c1a097c27303a604ba0c9c2df040213ac026828903250bc679382f11e5115a60c68e691cf90ff679383fd1e51159e0e9858b04c113163788ab4884f071c13442c397b218ac161418d884e06320c5c42703150676213819c87bb109c1ee4153884e054a161cbd916aa0b0a205c4c517ad0f9e7e781ad1fae0f9c2058fc5076e3f0415a8fe885f72f5c1ba83db05f5017602e83848acb2f6c2ad8160881f09cc2074563948613d21a4c3471eb90ace736834106920aca2b0ca43067d13be2f484ee8abf2f6c5c286370181157670687611c1d15665ed8877138a0a3a2a8cf2712823ca208fc539023d152e45b85498bd62472259c4b317ad151e5548ca9155515162f48941123d150e5a884a88a7b17a43a187348a77134421f40b3920202ca260c4c117b114de09b86d3027d024e04980e0809f0a6c11d804f046914d65d582310951130626080d48a1b2f644e2850c85770d8c43d8ab28493029c15d42438492090c5f3452f8de608f21d5c6330755051612281450471147e3b9877502090e1e36687b90e7e0e1a28ec2a3105a083228dc44508411466377837a898b13145ee844396022f4a213ce8b05123a22096c443025a0f44701412d825a386a1e8ce0d1c1e30a46fd42db84e605d41ac41c98392109c24c42bf85b60afa1c9cbd3101211c21aec61f033d03065ed835d193e0e4a04bc3af144e0f42017c3af078d00ae0838247012e00bc019802b0181114e6f481ab17a6385c70c84531bf6068a1c6c38d0a2b0f945eb43c385ee0f0a207c1c7081d14465e9873f0d9e0daa287c6f115511436432829087b30b4426743c387b60f421cbc3d90786397c7308e571c9630e205dc39701760e62285c275094b074c135440583be11ca0dbc54116a20c1a0d3c1b7080906360c681a6827b04f470d4443825a3872202c4a5080906b62528fc882ab06b422181551e21141e0d68f0c851b06b4785428985122f4c146882517a113ee17784fa89cf22fc57441678b1e) (q (ReplayFast.packedGroup 6 0xdfc1e58b01064e10bc167838b00620ecc13c846b06d10c9e32c8655093e0bbc193805d0bb603da145c57705150aa6154818e85bb0b741a8834e88232024369836a878f2f743678abd05e90d5e5c281f30bfa17c219cc6290b4d0a0651d861c82471b2421d4073975a0ffc186858d17b601cc2178bdd0c92165c2b781f71602043c02e83b306ae2f4440785c7055a2f5c1c58ae706720a041b440738b1a0f1c1bf856f07022b9c16a8bd1024613741868bdb0ade127c1ff83cb17ba01cc5eb84a1064e044c327412397a20c342c683ff0796171c5ee8bd1101e0c342c68ba315c62e6c26e849f15ba2f5c208832705ea0174091435786ae2f5a091c1250245194626a85c08c9f01740fb464d97b62e1423c43c7861a16341ff83c684ab2f741b1837102ee0952325c4ff0bb9191e0bf858f093d06060c08646864b108c19244ad854a12b20a4c1d7029113ae2a782b8815f175c1d280af0901104620882b70c4e13aa1d4cbad0c9507660ec83a88c9722d413c44ad8aae053411a448b8aae122a09ac4b102690a2e256828a8a1706ac1a985cc85ab1624285417b830205ec16a80f68c930ffc1e3464782f603da285c17f053e142a25eca3f097916a62d484c2833b39a40ce45f5881617d4577464580f21b442d346438ffe2ba2320cf3307e10cce1998bd2800f001c088463f87fe0cea31ec3e3079118ee151841a8c1b0704306463983e61d4c0cc463194522e0c41a835a829f09cc0e88260823b04740a7435f86be324c15044278532109a317c5071e3d18b600181f28c4b2de42ad824e839305c40e44623820a17ac41681328c3b217c25745a78ec610c43c843858a822d4429141b396f20e120d0c1a10365126637884988717169c1c5461b90f6151a30cc41718ba093a30acc5d0a45184e17b84028b3f29042cf435d84f605a41ae46119e6616f2307c3750c1b0f6c1e4460b86fe0e042df41fb83ee07ea127c375049d15361b18462843314fc04c8218864b153419245f994861ddc36286e106f516e60b785f8892b05a424a4499970a220c2a341ef9ece3dda0f1c1e3054a07ba1f9c07d00ee13021eec65509310a161428e0c87170ffc1a1c1f7067508ce0f7834280d71964035838a819b28141194011949e1dac1f9400f8022003c066415587ba05520a9c15302a906261ee81888353054c0c4411d823a06a20d0c11d03410fc62dc83f08b8b16e47aa45bd8b723d4a09ec13d0b7904b609685bc833b3a0c0ce45bb9c3216ea29ac9690a69170e51d85c28b3f25542e243d980da0f62022c04517ad15960ef859e8987155c2b242db8b1e0b6a0b3c1c702cd047e261811e8ac71d942b146098eee28f437782bc8b5301c4036829c81cb032c07244f182e616a225ac5eb105a04ca10ec08d04390b5605480f482d70c0c0b5409181220b5220fca2509e1103e31b841e806b406c01a423f82d2103a11dc23b047e1bcc2b2435785ee0f8c1ab8c530b3505ae0b584b488ef1b440f543e5905a1d8c400423387ca08cc2e3418d9cd2063201acf6700690f9e4148476806b3ddc0da81a707ce00d47b98f5b1ec117c60f983630be2042a210c2310a850d361a68421015a07c2303c005048d18161ba815c8c07077c14d833c813f027c5e8460186c62aca213c273084d17fe10d853f005517f631a89c08bf7071c2d042e985ee0ba22fcc17303ed17de14d81df08350f0e1ba83c28be7162c2f945f5946e2f722f9c1df0b4117c643d88650739114e22985ba8bdf137c1aa45e78cbe13fa2f2c47b08b50d7614f826a86470d74082418b8646062a2dfc4df04c1154655d88791565103620682f48a932eb41ccc8b50b3909be137826a864713e4191432d9e4e3ca42a885488147028c1cc41c38b7e0cb40e145e18a8203f214ac29502711746740819c8af30d0c12e43e19fbe2afc7f0411f8af20f8408f45cd9c2e16ea2cecaed19562ba22b3c61f05910b2e1a882ca850b0a1470745459e5e16fa199c04706650a5e0d182968a67075c0ec80f68a0b0a5c71f44f9852e084a25bc47f15e1125e79785bf1e9d10de1b18aae850f102c2bd411f850e047a0cdc19b03150de620384c9086e0de224ac27303a61742249c82d08810d165d38a3f06890fce36186e306f50a2e14583f3023d0d6613a835889231bb4282448794962e9c5bc84b688eb153c192c5330a5106960d2832488df219454a436d879609fc1c642098dda082219bcc810e6908b619b8491092611bc1c1825d0aae0cdc249822d06da2f6c248846f070609742ad865903ce195414e86ed02c111be249822d066e0db45ed86550b3a2f4c32c84910ff6074c3ff841717ba2c041778af508de06dc2e682d088df16745e9822d0cb219541778b0115ea124c24b8225063213545ed85c10cea088c235c6c905a10db624b849304510cde2498497045a057c5ed829b04b22e9c32c86550ff611d4237422d845a125c2498259053508b62ce8bd3101e0cdc1168a05092a0fbc24982e8866f08b45028487092a0fbc19b859d17a613e4235849709260b9414d8bdb02be0ebc1b6856716f2220c1028545083a02d41d245df814e041a2eac29b04bd049e43a8126845b074c2ce8bd3092e124c1168289101e09822b3c4d517b908b62ce822d17b6159c5ee846b0b3a255c18c8b5106ea17022b3cbdd09ab2f4c5808510845b) (ReplayFast.packedGroup 6 0x84a0d5c57d035506462be8190862b1de43bb862285bf0c0c22d40af815e2f42165ca4d095d03de17b80f682e305c416f429785962f5a140ca3f0c39084604085f4826b2de422a406d8efa04d2035c06d00d507864ac83aa836329240d841a992aa0a020a9c3970b7e054a090c30105c9035e06b812117a605d42c583588243035c09081a90b1639d40f088b5175a16745ee41e197a60d640b9816f0cc9048606b8de9027604b433b84531afe048206bc0d7025a15f40c840d78016035c14b867b031207840b38210852f0f140c48649052e390a06bce41072e0624159858b03a635fc090819101ae19841ae8de680bb0c0c02e4297838e162c2be8314842319e472183411c7e0b6c2be829683c319ec0d48e751c6a19fc0e3876304ea07843ff8bdb0422143c3338bdd17b20c3c2b1840f05a10786404827507ca133c52883e317b62f7424c8b010da61584520830709ca12840f044cf867e2f72108c58d0ec620245288ae115aa105c5ec840f17ba29441f184990da60bbc18384e5099e078610881e08cff2f7433ecba7147e0cfa33dc677038e162c2be83158322035c33083151bcd19960fc81f70cc919e633c82db1bcd1926725824b0c9119e62be80d6878b392c005824b078919de0058e43072d07a65ed888303d119ce4ab8bda84a7094c5ed467186ee0242257c8b3095d19be240808b0e6914b61f183010795145e37380b9814202e226dc53d02b2042a1e7c3cf0a2e0f2a0c7c4db031d1396025804706d103f60e980fc8143028448e41c383861512016c8b509ca0dd401689fa8383197412f415d802600340e0815c8807161c211852c82f716240bd40f787c6100a01bc03701ed19b651b830e8cd70c042c3849e85bf10bc16f46698a7a320427743fd85122024132421d85ce2de410e41099b1e3634086810907f904fe5e98b01027d199e2ab858d039a093a11ac461046915ee211857a8ccb072c23d466382d211722cdc3e305ee166a10bc169042d0b1651f8af082030b145ee40938202024a330cdfb06a6195a2dfc2b30ba1149613985be8527149c62f8524845702ac115426f852609ba32fc4c709a62f9a100c2010425173e5e985cf090111ae441854a885711ac7b64149885605221f5c53f17ba167c5ec43e987d20fac2d28f1e834715f40d1434382d60d0a32dcbad15d1195e70185cc8ca712645ed41b180da01c403a87810361193e5288423156503e62c480f88c97220c5ed46499cae39b21c3c6e5070d1576513843e837b15740de464596022bc230ecb0104ad185e18282f90b3918564a98bd912d225b420c40a18142249225ecba7097910c608584310c6a1ed22bdc557043911b62bd8bd287372f6404c853f073511ae2358f6e8327064c5eb42098ed6293c10440c7884611b2062c0c5018e1e42305c589025d17f61768bd105d5168e151829f08991156173852903bd0dbe31a89c9138106f622a85a30379065e0e9819686bf0b44577406986be2f6a033cbd3026e0dba02cc05900ce01a45f345f597b607cc43b8953076511b625882f908d9121604c848481c70c0407145db8602104a2d9c42f03ed16c6151829f0265167e459859e894b1854293445b8bda116a1dbc27309490e360398bd2865f07c4026c04d17ad08062be8200811f0edc0478bd285cf2e1c5ed4237871a061c19740f58bda0a6c07a421b815608dc5ed402b843600aa09ec13d1c1a04b409d8de91bce309c70740df81be2f4a11dcbad0c9502be0578bd283cb079411d413580da04d20c0c18105cd169e04086448a17314c305406b80de01aa243c4b10be9103e4ac840e87e701fc1f9426792ae121a10ec2670a41072e0e5821c87bb25641ee40d78a16114a02dc5870602183a024c04b01ad009602d802500910b361b1810b10f62aca0cfc617033d0b160c382c5059a2f622bdc80f0a210e6e1cd8bd88ab72f4440780a283ab07542ad8b370a4115de367813e8403080414b41478532051a224cb0104a907a60f48390848b0a24407826483631b7c3628448801320c40044165848a06c40b242bb80fe01ec15d402b84e60114015439b858a0e6a238cbd3103a11c226ec58f061a16ba0edc29b03b6097a060cbdb170a18d406044ab96022f4c0238bd686672f4c258833288fb11f407b44a997a6203c18c421b838e09cc10d42979bf62f4c6f38353052d12160e9853f00a90a0e527828288d7273c4eb8be8858328dc2bd42bf8ab62df42904103841e041206cc2c1057d010e5e88043020603621d9cbdb144e0a3a11bca27046d0e962558bda871725a42544351905220c40cc42b39c7a121472c82b2869f1bcc37882348627289c45a888312390b9e07b831300b9067e319819e837b06f41a98bd2829703dc173814b04790c9e5ed88830b65080e13a81c708e505ee244835881c7038c258849e80e70c3403941358406146207cc1f70c91037e21d825481772f745808a37078d02a613e83f480e7161c5ed82d517a2203c5eb8bdd064e0194152807314a210b41a883ff02f603d406680f9160202ac05483c7059e00c41d983a501761aac08585f1121a037a039cbdd146e0b545e8807317ae203c5ed8bdd064e0d3c09a80af16020f1c0f983ff054a019413c8915040e02ac07a43518706254c324434f92a60ffc2cb4327901e01cc26e865d0caa16c41ff856f0702)))) (q (q (ReplayFast.packedGroup 6 0x2d4419a85c7075e13540f981e8866b13542e042ab947e0b445808af4839f073c2c585fa84b33f1419a82b51fc9073e5ee8bd3039e28fc07941f18b1e061412c41cf97a2017c0068bdd17ae163c5e981c705360b5c0af85d5048a061418c8bdb06022d4451c8b0103ee0f1c2ec85c0801b073c5ee800d174a0e62006c58b03e2073c5ee8a3f00be2f441878bd7060a00340af827f17b60ebc0e9829b048a0c6426a81f303d107c65e9800d17ad073e3058bd317ae016c0e88bdc80bf162c5ee8451039e152422c8bdb09322f647a58d69032238d409684270566084c77f81891c7a0f041cb827d1c96394c0f881cd049628dc2d58883019e3d6c5eb82b51f9e3dfc7f88dfb17a2183c312830508661544336822f17360c7c5e98de91afe3efc02f810d031a14641bc82ab07ce10aa22ccbdd08a2073c2a48bd903e22f5c2c58015802a183a228c1cf17b22f745eb805b0b12074c14d84cf07522f4a0f8cbdd03e2073c5ec8ba70b3a0c142a48bd70793162c307410d9ad22f4408684f883e307c45ee82db03a22f4a0f8c58f03e10436228808f021a01fc18f437784821ce20f8cbd908be2f5a0e7c1f1039e2f742088bd30be5073e0f881cf17b22f740e9858b082e29441b9c58b05f60c3c5e9800d17ad07c60e78bd90b12074c20b849b0451073e0f881cf17ba22d451f8ba50c162ba20f8c1cf17ba07445e940b1816207c218ec2b51fd1074651f88b5174a2c0457a41cf97ae073c264415d87b605741e483730a49073e5ec858b001903ce5808af0801b003422c82fd0836149418e837701e20cea006c3db079605741e483730a4a074426f81cf001a03cc12c44c997a613245ee8b01147e2bc42ca830f060a2f5c3078bd889932f5c02d8bd885cb0fec17241718bd605c222fc3010c09109e0c8850e846b117c11a436f92a60dba1e2c3651fe20f121b0cb9906c10dbe5c2836e88232c0416043299fe20ca2206c8b515d10fe60dd811b07f1019e056806686c3280c40f836084a72f6c4e282528813132c323436f9106289c1b7435d97b6254c0b142ff85fe0d721dac57d05fd065e7a782a91ec2068401c83b504c502de05b819687f3098c0d0432d9ec20cb424b437987ea111c1b38378878b0aa47f483c503410ed61da8328878b0ca413143b59fd20ce67e28338872f3bfc14641ad835a10221c9c1ad1fb10db62648408867313247ec43119eca0fe2165cf651ef1084e10983968017002c1cb42a9a0360ed208dd01b0235098e80d8262847329441b640d1853a0342006c00d0bc900b632e802c842315fc15441d785962f62032c2f700c905c632c84cc80af0c4402b407b83ae05c2038c07b042101b6038806c80d722e4035408586ee021205bc0b717b9033e5168ba31062033a00ac303002902de24a80b6845f28dc57b8aee82cf09f41fb40b797a6059c58088090da610ec1c98bdb064228dc5eb85950cda0f8c18280871166160417d8bd916c20ce40e683c500220dec21386f30c521e440f580b7047208bc19343c596c22f4c33688b30726021c2c0830517ae0f8c51b8b0108222024369843b06be079c31080c503e6109c11785e286732d8451b8bd316022024369843b094e0ce431085a7084d08be513822e867301fc19c41e3829a078a0e1c91f1936248a0cdc5450336070a0bbcbdd16c205dc1b1840c86bb0d7428383c4864328dc19f421b84f60c820cdcd7f0335005600a821a833704240cd45539e123c6c0e140218042007c178432d80ee01e4196453380fe0204196401b8032006c17845199dfe0d0226bcde703550b165d382c486f306d480d837882db135c211816d0b49145e0b581f68a0b0d8c26244f597b6081c1d6830889c71ff4574444997ba28dc22444d98a0a0f0225fc4230b0e07ea00ac017002a11ec3064433860210ca154c55308020aa2257c61106ba3d242a2860f1e360bdc78943419e0e0d021f4c4af03f10256227860081170254045434186820fa2045c08b03e111be51e84f4886f28f415e4433860a2ba2027c1df009d00b626c802c874319cc5a3436d884610dc5ee435b86ea0f6c309422b897e08aa0c5ce4b0496062a16ec1e1026d0b2e04c8432850b165c1b6421b8a661862068c5190209033e5bf835a80eb162c25c406f97ae01bc5bc8bda80df0a6c0ef806f0aae01d406880cf14a621fc142821b069e2ad45ee8abd02c50a1603a805b17b2217c5ee416388de2f6a03acbdb12de0b2a037c06f00ea058c142822717b50a1643f8a5311660e820b1cbd701a2033c43f8a5317ba170c5ec805b17b62de40b18a270a2d043604784f9021a0a12134c269184a0992032c4e300ca0ffc16e45918bbe16422ddc3010c791696258866a85e30bc45eb457d8c82141c1d5450f835619846f443e98c220fa4283c5a51e35133e0ba827304d5015e0c2805687a31b4c5ee41ab835617342dd83d1034508be1d7822f18a60f2a25cc29f04bd12be23d830303ee072a237ca270171116e17385571565109e085836308dd0cce0b4842680a30ccc02884b888ab2f645b0838e88a7128c27e441188222f4a207c4ef03e50fc61bf848904510f06725824b1ca606720a9c3c102a50fa679a85bc878b3cd42e243ab9e6a0fc21aecf330b890d062838f20851b0a341f4413d827a3902005c13d001504b60968e40842704b4005408f811e) (q (ReplayFast.packedGroup 6 0x4b4109404183a6186201fc3ff04fd00d61ea83d2803f0e041f8401d8306061407c400d8536071c00e801f049230742c84009838e0102003c58b0012001c006860b17a619a45ee8bdb00be2f5c1808883146e2e1401a84c4802b172c0854009800e0024006805f17ba2f6c5eb829b03a607c418085d505ae09a40fb849b0a56097401781f5064e28dc05581e4801b2f6c5ee805f001a00fc02f8bdb0012001c5ee800d17a2074c139801507322e845cc8071116a254c50284990c32142c20d84a50546150428d84c10dca1ce43a4874b0332220c1d9403f97a619a45e98b01110628dc5c28575098a0c1401ac363018219341c1802e802b001c0e982730a16005400381d317ba2f6c006841b00be0ebc44186f1146e2e142d180c10a99005619d8bd6801b2f6c5ee81911c6a04b421382b3000e39d42e881530012017c71e8dfb1c96092c72985690bf62f4c6f383530346062c20883471eb63c4c317855305fe111c1cb83b507ea074c7bf81b5034e005430c8557001a3efc7a48f4f1dfe3d8415a81a500720db41958fc5035e0e4c12c831d07f100567bf8ff1006a28dc7a783731e91001e5eb8bdd00be2f445ed800707ba01ac5e980150b1a161c2ce856105a100560358bd3000e124c5ee8bd109522f6c24c805f105a00241df8015007e108c03c403f97ba2f6c0038bd100be0f7401f407983e612640e68141036e14342e0810b1422286c31a806916e22e0c3d3837680d700245e88bdb00be0efc08f806b060212c45ee80070932108c2c381d3064a05d41eb826f0cbe19aa035c05f17ba2f6c0038bd107ba00fa020c2730bdd00fe2cf882d110628dc3788b850c461134099831506f6118c53483630aea244c0604007800e00245e8805f17b601042c381cd0af600fc5e9880f17ba12a421181410aae14a42a0850d064a07fc1df84d506020dfc1c081f309820a9c14883ef030e08b424482e506aa114c24f403f97b62f4402f8007001207340208587084605045ee857b0aae14a42a0850d039212c42c38557039a108c29485390a82050419281ff0af60efc180837f070215b425f80e305be00fc11684c709a6061c14889c900d604dc233819480d71cd439b82a30de604e41eb8be68083162c004800717a22f6c02f83bf1f7e3dfc7f885571ad2064471a812d084e0acc1098e3d078205541cb8e4b1ca60734125834717ba3c4c6fd824f1e9209f47ad83f500820d9c5e98de706a6068c27c818d1dfe146478384471e3606d415a836d0336065a006c145001901060048007039a09cc14d860302de05cc0fd84610465001e2c5805f17b62f441df800700b60104035800705b501ae7bf8de717b62f7402f8fcf056a0d1c7ad8e351ad2109c71e8e4b1ca6092c1a98dfb034613e40c68191025a0acc1e08f490a32111c789862f042605541cb83b507ea06d40d3840700123bfc7838fbf1e360d947f483f91fca3f4c7e280391ec2066c7a7404197a60b6c003cf5b17ba3fc42a48a371efe001c18783050c1e3d246bf8e351ad2109c71e8191025a0acc1e08f131dfe16147258e53049602f402f8bdb068e064471a812d084e0acc1098e3d078205541cb827d17ba0ad47e7800906f23efa003c07917362f4402f8bdb00d638d42138e3d032204b415983c11e262f7477f8585146e16ac2a48f7f019e167c7f88f5b056a220c7e7821302aa0e5c7258e530012073412583471bf62f4c6f4811f034604247a4860f049e189420b8671060a15542a7845b05760a0c7df802508f608bc28d848715720adc08584a1008235fc313810d0326063450883b51e0e2fa41bc8007095d04266fd8de903462f742a4800917a6017c5ed8e35084e38f40c8812d05660f047bf8ff11eb60ad47e7821302aa0e5c7258e5304960d1c13e8d7f021a063428c83791f7d02f628c8611031a0424100407997ba152451b8ff11eb60c841a58bd31bd238d42138e3d032204b415983c117ba2f6c7bf82b51f9e084c0aa83971c96394c004824b00be0d1c3078f4904fa3efc1bc851902be0632035c7f71afe38d42138e3d032204b415983c117ba2f6c51b85491efe3fc47ad82b51f9e084c0aa83971c96394c125805f068e00246fd832106962f4c6f4860f034604347a4818d04fa14641bc8fbe801b0924178400994962f4400680bd00d6017c5ee80090462167c5ed400980be2f745a8800d174e0e8405e8bd1095217a403c8009001a2f745e880bd105220c402f8b51174e0e842548bdb16d60b6c1628af715fa11fc0cc8a110d520462004c5b7088a1cd43a9874f05b60b145ed8afd001218e420f8220823324e45128118817b00345d38bd100be2f7451f80bd001a1fc40e740bd817a1e0c3c0821f05560b6c5e940bd97ae2e9c51f834b16a20e8414d8bdb12ae167c1df858b079202f416d83b70b3a05cc0b788b903ee17642e081b1043e12842d684ba817b2e9c5e9880f16020b4c26a84a10b8206fc33a80bc839f017c5ee800d174e150c5ed415f9bf6068c7258e351afe0432006c00d039e16542fd400d801a2f440e381cf0b2a2f745e987430bae0a6c1228480801b073c2ca85fb001a2f4402f8bdd17a60cd451f830f060a071c0e785950536057c12284d516a22f445ed81f30b82171c1d781e8866b182c02f8bd117ba2f4c00681cf0b26071c14d824506322f6c5eb830102be) (ReplayFast.packedGroup 6 0x9645788bd3081600aa041cbd9002200fc0038bdd146e2f445ed808317a612a440786450cda2c04288858d060a0ffc48185f1039208ba059c039016306b411081a104c6088c19c8fbe810700fc5ee8083175a0e62041c58b17ae004400382f7039a04e2015c2f707b600aa01fc03f17ba28dc18785f317a500fe0088bdd010610442c58305000e00fc008808317ba10442c58007060a2f6c0e38bd117b202c42c581c70b4102c614d85af04920e0c122831909aa00540f9887b15762194481839c81072f4c2f94011823e00445d688b5010502960558502813f3efc0b3821c81232f442cf82510941022e045891f015a02c2043c49517a500465ee858b00222f5c1ba860505fa0c143368bd301220022041c59d17b9004608f8bdb17a22f6404187630022021c32c80ce810f2f5c2c58bd912b602945e88bd912aa256c1ee83050bb2027c04384fb17b9029631f823e8023047c5ec808300221ffc08f8bdb17a20f7410f8bdc80232f4408f880b17b62f643158083002202941f28b9b17460f745c286f1105a2f5c4418479016602f42f581710b921cf45e9804d0372121c0b48194817b2f6c5e8811f07ba2e1414e846306c62f72059c883170a1bc441681330e7212d414e8aef08c603a406582b1017a01a405580f4814b028c12481ea80232f645e8880b07ca20b456d80a501662f441ee8b850b162f5c44188b311720b44253811300222f4c0b281c5068502ce5e8880b105a0f9456d80a515c22e1437881330e72220c231891301c902965e8844b092a0bb2041c11f17b62f5c04182f702822f72041c11f014a09840418bd1023e02940598171092a2f4a059cbd1023e202c5ed8bd90c5602940f5829b01662f72130cbd10cb2195414e8642847f220c2c58bd712b6255419d83af123a17ac2c080ce8167077c5ec8bdb023e2f4451b82510352138c059408381062f720f5c8830699020e08f8bdb03be0a6c44180a517a22f64315858b17ae28dc1288b610b3a19b40d484e30fee2f4c28d80b30b92020c48e82f3075e07cc142833b05fa0e0400440b397b22d84315880b03ce03e4082850d01560784085847703c9029608f8bd1116622e42c080a509421bb42378bdc814b2f6c08f8bd9117222cc2c080cf014a0a6c0ef81eb0fee20a40598bdc83d72f6445c88b30b02033c5e8880b10022b6c0bb8bd1092a0bb20bbc58117a22f740bb8251033e0412052c305023e2f6c0528bdd0283162c1ff859717b209240ef8bd1101604e400c40a597b6047c5ec8bd1116622e42c080cf014a1284376846f17b9029608f88b911662f6c14d81df014a1fdc41480b317b9033e0f386ed08de2f72059c11f0b022f6c0678bd117b218ac4058a3704a22d840a080f9015608fc0f2845514fa07aa052c8b9116616045e8880b10022b6c441830517b218ac5eb8bdd04a22d8428682d103c205dc05985e9014a247c1d780cc84bb289c235424f946e0c3a10ec367049d047e08f821d08222f7208fc21d023e2f5c5ee8a37061e0c141e44259946e03ca10ecbd30be505de5ee8a3702ed085e10b83490439093e22381b50459047e08f824f08222f72105c3af017a157c168411f8b162f5c5ed824f17b2077c14d8265023e255c1c1895906760ebc1ff88830416293c12e420b97ba0c3c16886ed0986082c293411f823e28dc5ee411f97b62f641308883049e17cc5ee8bd11436284440e8bd7061e135418c8259060a07cc3a08745019a0ebc08f839084c3093c5ed85f317a2207400c8bdc84bb0b4421242598da604fa127cbd30be509265eb8bd1140a14542c582e8843f158c51b821e845b2f747df82b5045906662388675003103ae075819884832f4c5808536847f271c4e184b6846f2f4c580823397a604dc2bb810a84630bbc0a141bb9fca06ea0a1c4e9028508be5ec807d00fe0ffc2e38014845b101c1e241bb9fd606ea08dcfe90235088e7f4832884433fc4154421d87560c4210bc3ab07ed01260248bd082cb1d8c0b24127838e049a071c29d01c5034627480d0842320b431d42018b160d6a0fdcba10c6107d6582836083e31384108415582aa0e5a0a7c4f109be053a0e7c3ff078507264a98596837f2f4c40783190a2217020cbcbd117b62f645eb83ff05ee171c2e0801516ae2d6c2ac8a2d144a246c1208196802b00545ec41b18d9e134439f863b027d050e0a1810482fb13c40fb85ae82d7077c2ab81e300ea05f42bc401f8b12077c14d8557003e0994105840282af254c2cb40f983ce128419140d582da05ac07c867d0af100665e98bd916022d845ec862b02ae0bb406a400d80320032062cbd31602255c5a8850d0c562074369847106d610ec33a82c30982217c28f80c4835f08dc1c741a597a6207427b419b8cd20e1c0854197866e1cda0c9c6e9170a062e55e8a3708c5050e37582bc8263050c09841878b1e12e20bcc29f091a097a0b2cb850de220b4218415f910616ac3738a51043a151a0a9c5310a9e0a4a0a4c58b047d050651b8af0826304c40b241398b5e16e4093c27306a9047e5b78b7f17d10466173864e821b1b3c111406d8d9201b2084c289101e098200ec30d003903e60a4851680eb0dfc1c0848d00e900b65d6802c81c704141688126817b0ebc1ff80b8806b0fec01a406b80d6117203cc273042d01ae0bc85ae80570a5c0e3802a80bf))) (q (q (ReplayFast.packedGroup 6 0x2f6c2a5805b02be07b420b8a51085a0b3c04a848906aa003c01e82e704e217b4077804f05c6247c18d833080cb089c05c405f92d2058a02dcbd30e8617a414d81c307fa02b41d1404594a212444048bad0b12126c5ee85dd0476179c3b68275058d00fe08581370cdd00de0ef858904ea11ca00cc8b503ea07ec0388a2712a62e141b786f1086a0e940cd801901d5007e7a4834108ae3d245ec844705960cb40ee401d83be15ea00cc82b0499005e00b801d002e006200ec0090b1200745e983d10012162400e8bd3038e2f6c5eb8625040201945ee401d801205d4093401b84e605d4135401980122f6c5ec895317a2281416d8bd3103a00645ee4017803e005c00e801a803f2f5c02d8008803b002416d80448037006c5ee8bd100120b6c5e9881d0b1e2f6c4418bd903320694048895b03ce033c00f803e80372f4400482db17a620742c781c717b218ac5eb830100be2f445e983d917b22f6c0048bdd017611c42cf8b0103e6013400d895b03ce094437685a90026148200dcbd917ba2d845e8862b17ae00241808bdb035e05dc01b401797ba2f6c5ec82670012163c5e88017025e0694062401797a22f6c5ec895716aa14341338009003a2f6c5e885f317a606941208017033e006a00ec58f003a08a2035c48306c6116c1a7402187da0a340108533037a1362032cbdb00122f4451b831303a204fc2bd872302c1017e5ed888317a2028c2b5808a808b00245e88bdb17a620745ec82490b122f5c17c83ff039200645ee403f8506004c0ea4037891e08a2017c037030100ae5288a390831006e004806f0205005e004806f0a3d004e24d8228801704f4005401197ae002418084a3081100265eb800905ee00445ee8007060a093c043400997ba00242088013092a2f4a009c011000e004c1008bd680270024009841117b9004e5e984950012004c5d68bd117b2281400d8bdd146e0b0432d882d09ce22f42268bdb07ba254c27f80d10bf229e42e0401397a62f74004801b17b2074c00984950b16106c37882110b4604cc5ed8953170a243c48d891903160d5a009cbd117b2004c1df8bda80272f4c008800703a601e2004cbd707922f7451b80131602006c00b8009005618245ed8bd117b20f741af402b8b1601aa004c01717b2004c00d8bdd146e2f44187800917b62e14017860907ba20b4254802a805f005c00d801317ba28dc079858d07fe2f440e985970362006c5ee8669032d00265ee8a3701e60022015c1330112050c0f388810c9a141200bcbd900222f740098b010056006c51b8bd1000e005c5ed802f0c120f741af402f97ba167c441801b170a2f4451b80450b1a2c040e9829f048a01d4127802f117203042af859906be1294364854101bd005e0088495000d004e5eb83c917a6125401f40098b1a2f5c0be8013002e002201fc03f17b62f4c5e881d300361bc41ff8bd9170a2f7451b819308c6162c1248abb0b2e08442268014807f00445e98495000d00ae02f8bdb00362f74015806d16f6255c5a884bd03a62f742c58b0100362f5c5e883c90a1a019417485af04920e041bf83f3029e08dc2d1803e80cb2f5c00d801117ba001c0c98883041601d419d405f97b20f245eb403f848a17f2015cbdb00562f641e48bd680572f4c00d801117ba2f5c5e8895716a212f42c581d30cc6057420d80070b460ffc2e381930b81006e00d802b08222f72015c01b00562eb45ee8a37081900ae5e983330055006e5ee803f00362f5c02f858d0c1e0c14127405f97ba00fc51b804596022bc201fc02b092a2f4a00dcbd9003600fc5e883bf17b500fe00d8bdd007e10445e9403f866600aa00dc58b1dfe01145ed803f17b22f7451b8bd717a2006c17b83ff1106017c015814880bf2f4c4078b01064219b448a890300be030c3ff8597015e08bc2f8405f87fe2f5c17b802b054a0734256814d0aae05140328157015602ec2c8862d0729006e0c880111c6a04b4324805f0312392c125802b01660a341528bd9068e07347a48bdd146e3c4c4418585010602f43088f290042006c12381e50156029c17882b908b60c9c55f88ff0262110c57740838322004471a812d0c92017c0c48e4b049600ac059828d054a07347bf8f4908ae0d0404184970042006c1238f5b09163f3c04f40839e92004472581911c6a04b4324824b005602cc1a0805f03120a342c28bd908ae085c7bf8bdd056a07bc7ad81b5010502f65ec8f5b00222f742cf83471efe3d24015824b1c9628dc71a80bd1efe00ac5ee8bd70356032c6f48de703c6155c06a40cb9f9e027a05ec4290ad212545e9866d0c8a22e42c180bd17ba2c040e6802b146e2f4425680ab01f21b2415e8aa105e902f67e7809e81633dfc0da81a7016102ce71a819d0852125426b40839ec2069c0594045807e2e9c0158bdd146e03cc0a48bd2807f3d2477f8191002238d409686491cea17441258e4b00560ccc6f381ab085215a41a0805f03120a342c58f7f17b22f6c1a38167007e00ac1998bdb17ba28dc5e9830f060a03cc14c81cd17a22cac59e8bd30b162f6403a82450bb20c64328403f9eb6111c0da81a7045205ac7e7822c8057004401f8bdd00562eb4041841117a6001c5eb8617146e0a1c5eb8045039a0f6c14b82730bfd00ae0088083000e2f5c015858d039d00ae0418bd70022001c29f8bdd146e) (ReplayFast.packedGroup 6 0xdfc1c080130912006c18183b909be2f4c00e867d17b90076009825b06fe0e0424684df17a62f6c1ba8bd90706007441684410cd207cc00f8b8500d1007e0558635055e03ea00ec38106fe155c18381fd0295006e1f1837f0702004c24684df17a612245ed837517b20e0c0e9858b0536083400d83af003a14040fe8bdd1602007c5ed8bd9105a1104334843d03e6081a00fc14b09da08f401180ab01ce1bcc06e84ef08da07cc103401d86fe0e0400984890b16137c5e9829b041a2f74140830680370f2c5d6839917b900565ed84410cd21572009c58b06b100465e8800917b6005c5ee858703a601945ec8013070600740088007003e07dc0168031003601ec57282a30de61ce42b88731157602741248014806300440188bdd17a212a45ed80090b0e00b400b800700260e0400f82cf003a0e0c0328bd915ca09242e080150a8204d415d4031802600242c3806d003e0dfc0ed402d803a2f6c5ee8a370b55007e00b8011000e0074009838300da0194004858717ba2f5c5e8810f00ae13c40188bd3009a08940168077003d00b65e98adf0219007e5ec824917ba2f6c5e881f3002a0b2403f887b0c3e17c41de80d3170a0a6c01a40118012161c0e98bd100da12545e9810917b601945ec801306fe0e040bc8883053e00741c18bdd17ae0c1456f8ae50b3e030c00885b300a6017402683690d920b4425082ad07ba02bc06681f3006a0ebc2f140118012161c0e9801306fe0e040bc8ae717b62f740328bd90b3e22e4210830517ae2f4401683d700da0a7c19e826d04ee004400f81d308e9007e5f3801e803b004c1c0837f00da01945ec80090b0e074c5ee8bdb17ae0c14211801d00222b9c45a88b90b3e05e40f8829f07ae108419e832509f90076004858700da108c5ee8a3700260e0c0328bd9002e2f6c5eb8bd1000e031c5e980bb049201dc00a85c100fe15045a88135003a03f200fc587080215540c740138012161c0328bd900da2f4418285d900de074c0c3849517a60a7c1228079067a09b413b8de717ba2f6c5eb8adf15ca2b9c45a859f11723bfc7bf833b084210047ad80bb03e601f45ec80bb1f7e005c71a8d69032204b40d582b3001201cc7898bdb11060d1c7a4821317ba0ad45e886090d92392c17a824b03fe00dc2148abb1f9e04546bf819d063e023c0aa818d0152115c00f8367036a101c1b28013087200e47b0849705e213ac088407d85a2079c2b3407997a62f740048bd10bae0ab456f812305a101be03b806f17a62f7403280090b0e005c00384dd008a0d8c4f889f517a20c145ec85d900da074c5ed807909ba2f642c385d916a20e2c2e0857302b101e605d806680ef00242c3806d03a62f745e882db00e32f4c084831880df002416d406d80ca002400b8183030a05fc0fb800709ba01140048183030a07dc00b817f000e13744f8806517b205d45ee8bdb17a201b4004858717a6074c5ee8bd10632091414d406d80da2d44286823680db002400b81d3030606140fb817f000e13744f8806517b209240ba8bd317ba2f6c5e883630176019a022c0770089019e5ec85870b8200542a0838510f6046427940658012161c17d401d80122b7c5ee8bdb00122f5c5e8801d010216ac0638232803b2f7400e855680bf2f641ef81d680b30e0c5eb80090602108c5ee8a3717b62f440b6856f17a612a42328b0111060efc2ab814d039a11d40db81f104aa193414a83d705c5013e0db8448808b2f645ed895317a228145ee803d80fa01fc00a402f854a07345ee8bdb00122f4401a8363021600bc22d850d085e178201ac1cd17ba2f6c1b1810b0c0e00d201bcbdd04aa0d8c22d8414806b15c422d852e803b0b345ed4013823606ec00940199bce37ec0d1401384c606842ca811c801f162c009800f04f6180c2b2816f02e600641f48bd680332eb41cc8bdc802717dc007c1df001e02dc5e9815905460ff426a8bdc801f003c5eb859b17a6004c2088bdc80272f5c00780f707020dfc0bd400f83be2f6c44180b717a600745ec800f0cd20ec45c2801903e600d400983af006e0e0c19d8bd6806f02dc5e98bdb110600745ec800f07622e1433481f308f20a84085863701c612d42f585b1041900d65ed88b905a2079c31b82a080272f6c48e85d3087d003e00e800f116a0c1417583cb075e0c2c1c18bdb17b2220c05b8bd317ba28dc58086d316c2004c1b88391040e2a7454f84ef090618cc16882090405004e0f989c50069003e5eb8bdb17a6003c01e866d17b9003e5eb8bd300be0f8c00e8bd917b6220c05081f3123a17b414d8bd3006e0c04007804f17b6220c050891d06ba254c11582e701ea0eec29080450025013e09085db05ca07e420083830b660e9c05c8395075a04d4055804f05c203fc02c84a30191017e3368bdc806f2f6433980b717b600dc18288b505d60c2c1e78513075e0a6c10281e90612103a01bcbdb16f2220c032805f075e2f5c1f18121062e2f7200ecbdb11062f4c1ef837505f60f3448e85eb00ca00741d88b85017207b45eb845f0cda2f7200ec2fb17a6019c00e803680cf19b45ee406597b6220c48e85eb041e2de403240358bd200d448f405b80e20f8c20983cb07060ebc2ac403d875e289c296403580ee019a00ecbd717a62f74369825103be0dd40a9858f003a0c0422f8469075e021432580350802)) (q (ReplayFast.packedGroup 6 0xc5ee836317b6220c5e98bd1146e2c042da80c3005d000e0008017001e001c0e9800500ea2f6c441800d00120dfc1c084890b162f445e9822500160e0c1ba800317ae0c040088bdd0c4e2724326803d0b8e0ebc1d68207015602d40a3827903021ffc19740138002074c0028017001e001c03a800d17a6000c0088bdd0b160d1402c400f80020024002837f070212242c58bd1001a2f4c112800b07060dd40088bdd17b6000c0e982490536097c01e80150032162c00081d300060014004837f07021224005800d0536097c1248bd107060dd45ee8bdb001e325411c80128033108c027401597a606a437686e7094207cc164861f020a133439185ce80272f4c09a8b010a8206fa007cbd317ba2f6c5e88b010c3608ca006c00100120b6a005c001001200141bf838109122f740e98bd10b16002c0008bdd00122f4425482da8017182c03840058b16000400180050012002c26e8bd70676005c003817f092a074c0c3829f17a62f441228bd317b6220c1d78017000e00245eb830117a217640088bdd035205c448e8727160212a45e9846d06d607cc36481e70ace0412005c00103a600245e8858b0016182c5e9800d048a0a6a006c00f00020024005860b17b6000c4a98005008a2f5c1808bd10b1617640e98bdd05da14441b1800c801f000400580090c162f4c5808bdc801b019c5a885c08017002c0008bdb0006254c002804500122f5c1808bd10b1617645ee800d001e2f4c2548363002a2c2c587801314be297414885c106a20562009c00f17a600045ee8011002500560008bdd17a212a4002800917ae0c04001858b0bb2074c5ed81bf08da2d440334013975a2c0457a400f8002002416d400d8006000400484950719002e000800917a2000c5ed81d3002e001c0bf83bf030d0016000800917ae0c045e880030b1617640e98bdd002e2f6c22f820107b61894015864b12a6001c04b83a5089e05fc24a8187053e26344c4898f03822f4c1cf855b06c5000e00081d300122f5c5ee80170b162f6422f8201000e05fc24a818707522f4a000c00f04ea074c002800117b2017c29f83df013212141c4803300c60b645eb400197b600042c58bdd000a2f5c185800308260cec17e800b001a11ec336857517a6137c095821a801b00042c5800506162f742ce87ff0fd61ff42cf83e304ea02340ec80ab01ce036c070804b095613942e48aef017e03e2005c58b17ae0014001833b08260bf4000830b03a62f7410680f103b214943368bd2800700042c5800506162f742ce8275175a1012000cbd704ea0f8c180800b060200142c583e307a60fec20083af17b616ec07b82d517ba074c13a80010b16074c5ed800517ba0b543298423057e16ec30a851d000600142c58bdd03a216ea001c041002a2f62000c203039615940bd8001085a0e6c30a8013001e072c0bd842d03a60e6c1c28bdb0b761854000856504060a2c13a84a30966090c10c801917b6074c006801d09da0364055810704a6000c0218233140a0fca00cc88304ba14d429082e7064e02942a340138026003400e81ff01b20b64083809b004e010c502810080270e145ed8615075e220c12e85350a46148417383270a8e113c0e280ab0dce107409b84db0a0612a43f081fd02b61202005cbd302ea011c258837d00a2024c014400597ae0dfc1c0801309121234002802507c6137c5e9837517b20e0c2c58bdd17b610441e583af001614745c2844d0a75002e12c8b0117b6220c52881d304060a6c3fb87fd0ffe056429e81f3072a13d40558437046a0d7c0f0806a800b003c71a837f0702004c2468dfb027a137c6f3813b17a60d4c32b82b309122f6c1ba8bd9068e3d6c7a4858b000a3f3c0058f7f0b363c4c00d850917ba12647258eff049610a406b8019033a008427c809f031a146200dcbdb000a162c441801306fe0e0426f8bd3091a12241ba8bd9026a0a0c5ee85471602096451b86e70aa20d7c10187f70ffa1ffc3f581e1007d002e1bf83810026122426f8bd308222f72002cbdd000a0dfc1c080130912137c2088bd2800b006c1f1800f06fe0e04009848d09be2f4c2448bdb06ea2f641c181d304ea001408b8055003a2f741f5866903e6002c01182310c6e2e14034400b8b16083414d40058b1600b4002801b003e0dfc1c08013091a12242c584df1eb62f6c1ba8bdd07c62f4c5ec82750b3e008c118859b1e263dfc0078e351bf604f46f3813b17a60d4c32b82b300162f641a38f491c960034125842905e200640ce84f902aa0f840c680a90a32111c05880391ec2125c22b8efe805b083414d40239172008c3ff859c804722e42f58171009204a2002c01b06fe0e04009848d0912162c1f184df17a62f6c1ba8bd904ea001451b8bdc800b008c5ee833f061e1fdc3fe87ff0fd60c1429e81e109aa042c002805b001a0b62011c58b04ea101200fc37f0702004c244858b07c6137c5e98bdb06ea2f6400781d304ea142410a8055024a00ec0fb847b08fa043c01183cb0126038416c80ed000a018410682450816095c1b58b45093a0b740a8401b8b16074c00d801d0a3a004c1bf838109be12245ee801f06ea2f6400d811717b6004c1bf838109be2f4c24681d3003a19a40f983e30706162c18288b507960ebc14789110de21cc200fcbd3160215d200ec5570289006e13a858b080a) (ReplayFast.packedGroup 1 0xbdb17ba002c009800306c6000451f81b28003000400b800f000e00141bf838106ea0e0c005800d0026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4880000090000000840040000000000800100840000008a0000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4880000090000000840040000000000800100840000008a0000084000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4880000090000000840040000000000800100840000008a0000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 55, 59, 86, 91, 100, 115, 158, 170, 175, 204, 207, 231, 235, 238] 0x4880000090000000840040000000000800100840000008a0000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 119 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
