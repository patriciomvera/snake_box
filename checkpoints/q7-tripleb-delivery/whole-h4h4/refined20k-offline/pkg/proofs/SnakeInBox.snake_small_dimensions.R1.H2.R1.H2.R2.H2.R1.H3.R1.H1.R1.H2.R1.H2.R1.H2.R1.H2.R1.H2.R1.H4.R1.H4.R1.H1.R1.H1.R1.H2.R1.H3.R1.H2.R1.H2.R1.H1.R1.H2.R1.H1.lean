import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2bd)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xde17c2784b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2844f897) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b21642b849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16224447889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23646a859)) (.fork (leaf 0xf61d439863) (leaf 0x130830))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde13c1780f)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec598ab)) (.fork (leaf 0xe615c29813) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15623c45883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c470881)) (.fork (leaf 0x1822844f821) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19231c62889)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1a214427849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043c861) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x110a1f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a632c61883)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x123816))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe618c29833) (leaf 0x106605262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde19c17827)) (.fork (leaf 0x1622b4558a5) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xae14c23817) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a23346588d)) (.fork (leaf 0x1021842c821) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2844e88d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762d4598a3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b635469853)) (.fork (leaf 0xe21a433829) (leaf 0x129822))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2023045f8bd)) (.fork (leaf 0x1b617c2d84b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee17c2c857) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2744688b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235c63857)) (.fork (leaf 0xe21bc3584f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5702e)) (.fork (leaf 0x14e29451883) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe17c2781f) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x134838))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c456831) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc214426811) (leaf 0x11b806))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x15224444809) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf61ac3184b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844f89d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1742681d) (leaf 0x124818))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15a2ac4682d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3ac718ab)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021c437851) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x15222414809)) (.fork (leaf 0x10f1a5) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe61ac31823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1e639c718a3)) (.fork (leaf 0x10817b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b617c2e85b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a224446889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61d439863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe1642b853) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13a2444688b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b43584d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x87)) (.fork (leaf 0x1422744c821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d232462889)) (.fork (leaf 0xbe15c2781f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc33857) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda14426845) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f22e45b899)) (.fork (leaf 0x1a21c42884f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235469895)) (.fork (leaf 0x1d61bc35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa25449815) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ae15c23817) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3ac658ab)) (.fork (leaf 0x10e18d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3346288d)) (.fork (leaf 0xd619c31823) (leaf 0x12789e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xa213c26811) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043f87d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21a433849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a625c49883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b45588b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45d89d)) (.fork (leaf 0xb215c23817) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae34c63897)) (.fork (leaf 0xde1ac3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2102202402803004)) (.fork (leaf 0x1c62cc51883) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d63346588b)) (.fork (leaf 0x1021842e859) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1141df)) (.fork (leaf 0x1021e43a869) (leaf 0x110619430))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe616c2b853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1922a444809) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc78881)) (.fork (leaf 0x14227c4c821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xc217c2d84f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4778b1)) (.fork (leaf 0x115195) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1722d41c835)) (.fork (leaf 0x1da2b45288d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc21642b849) (leaf 0x120890))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11018f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646a859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a233464851)) (.fork (leaf 0x107163) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639471863)) (.fork (leaf 0xf61cc3585b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62ec59893) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x63e)) (leaf 0x17e2e45b897)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d639c71863)) (.fork (leaf 0x10317b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce19c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b21e42c857) (leaf 0x121812))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14224446889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61ec3a873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe616c29843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1962ac45883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x85)) (.fork (leaf 0x1822844e899) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a232462889)) (.fork (leaf 0xbe16c2781f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc39857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(finish h)⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1a21842884f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023f4768bd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c634c61883)) (.fork (leaf 0xc21742d84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b45588d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ae15c29817) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3b47586b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x19a32c4684d)) (.fork (leaf 0xe61ac33863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422744681d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1ec3986b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3783f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e635469893)) (.fork (leaf 0xf21a433849) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b617c2d81b) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16625449883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61cc31853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ae17c2c857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2744888d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21bc2782f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6604c)) (.fork (leaf 0x16629451883) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c668cb)) (.fork (leaf 0x10aa13) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e440879)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f22e45a899)) (.fork (leaf 0x1a214426811) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c63867)) (.fork (leaf 0x15226444809) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235462895)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f899) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0x10815d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2b45288d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac658ab)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021c434831) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x102145) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2c43883906a0cc19031842) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16e2cc4b837)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021f43a86d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10d1bf)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xce595242))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a228448889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61dc39863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xee15c1b817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xb215c29817) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2444688b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x4f01e)) (.fork (leaf 0x1c22844e891) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d234464889)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e638c59873)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x20238440861)) (.fork (leaf 0x1822c456831) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b839)) (.fork (leaf 0xc214426849) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x18628c41803) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14227c4e891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45a89d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13e2444788b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c6a899)) (.fork (leaf 0x108a0f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b452825) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe619c31823) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2744681d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc214427849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f861) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e635c698c3)) (.fork (leaf 0x107169) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be27c4781f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a631461883)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d239c64869)) (.fork (leaf 0x15a2744680d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c63897)) (.fork (leaf 0xde1ac2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021842e821) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2844e895) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e434859) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2d459893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1a616c2b853) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c638a7)) (.fork (leaf 0x15623445883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f891) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc217c2b81f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16e2644b893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc39867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20230440841)) (.fork (leaf 0x1da2b44682d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b21842c857) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d638c5586b)) (.fork (leaf 0x12223c46889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235464859)) (.fork (leaf 0xee1d439863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e234466851)) (.fork (leaf 0x1ce1a433863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13683c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x16a2cc52835) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bf)) (leaf 0x1722dc59837)) (.fork (leaf 0xbe13c2380f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x102a03) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2844f897) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21642b819) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a224447889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b23544c859)) (.fork (leaf 0xf61d439853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1a61cc2b853) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee39c63867)) (.fork (leaf 0x19623c45883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5)) (.fork (leaf 0x1c22844f821) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a232463889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21dc2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xa213c2684b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc214427811) (leaf 0x11a804))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61b435863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c632c61883)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123896))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2744a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ae15c29847) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x19a32c6288d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023846e8a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762d459893) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2dc4b837)) (.fork (leaf 0xa213c26849) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21c434867) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x2023045f8b1)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x12e25449883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61dc39863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe1642b817) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1be17c2781f) (leaf 0x12689c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c4f85f)) (.fork (leaf 0xee19c2b837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023c440871)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d454839)) (.fork (leaf 0xe214426811) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c638a7)) (.fork (leaf 0x19224444809) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d61ec35863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4e821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x124898))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x114a27)) (.fork (leaf 0x1aa2744a815) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b899)) (.fork (leaf 0x1021c436851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x19222424809)) (.fork (leaf 0x1161a5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62dc598a3) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2dc59897)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021f43d86d) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2844f81f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1b61742d84b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16228448889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xb215c29847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15a2444688b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe21b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x4e01c)) (.fork (leaf 0x1822844e891) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b234464889)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622b454831) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0x1a214427811) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de3a473867)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba354698c5)) (.fork (leaf 0xf61bc3584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e899) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1aa334628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da3ac6586b)) (.fork (leaf 0x10f18d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10716f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da3746684d)) (.fork (leaf 0xe619c31843) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62d459893) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1a21442784d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f879) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17e27c4781f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19631461883)) (.fork (leaf 0x1b616c2981b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe15c29817) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x610a212422843084)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021842e851) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x116a2b)) (.fork (leaf 0x1021e43a859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec598ab)) (.fork (leaf 0xb615c29813) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x11e23445883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3746a895)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844f891) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2644b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d439835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f45688d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21642b819) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d638c6586b)) (.fork (leaf 0x11318f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61dc3a873) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c234466851)) (.fork (leaf 0x10a163) (leaf 0x128820))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x115623444))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc53897)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e639c718c3)) (.fork (leaf 0x104a07) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b21642b819) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1101d9)) (.fork (leaf 0xea1cc31853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0xe616c29813) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac2682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7)) (.fork (leaf 0x1c22844e899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b232462889)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba14426845) (leaf 0xde1ac2784b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822e45b899)) (.fork (leaf 0xe214427811) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1d61b43584b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21742d81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1da2c4568ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ae17c2b817) (leaf 0x11f80e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba3346284d)) (.fork (leaf 0xd619c31843) (leaf 0x12781e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d459833) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16e29c4b837)) (.fork (leaf 0xe21442784d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21e434867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1b616c2984b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16625c49883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc31833) (leaf 0x131832))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45582b) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee1642b847) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2744888d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c698c7)) (.fork (leaf 0xde1ac3384f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x79072)) (.fork (leaf 0x1662ac51883) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b63346588b)) (.fork (leaf 0x1021842f859) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x106a0b) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023f44087d)) (.fork (leaf 0x10e1b1) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xb615c29843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19226444809) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c22844f899) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0xc217c2d857) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf61cc1d833)) (.fork (leaf 0x17a2b45282d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x120810))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3ac6586b)) (.fork (leaf 0x10d18f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646a899)) (.fork (leaf 0x1021c428831) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x109145) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x101163) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee2dc59837)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021f43683d) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b635469893)) (.fork (leaf 0xe21a433849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1141bf)) (.fork (leaf 0x1b61742d81b) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a22c448889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61dc39853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ae1642b853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3646b857)) (.fork (leaf 0x1da1b42682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5602c)) (.fork (leaf 0x14227448821) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc33857) (leaf 0x10e615428))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xee1cc33863)) (.fork (leaf 0x1622b448831) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe214426849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea35469895)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12b826))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023fc778df)) (.fork (leaf 0x1822844f89d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21742681d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2b45588d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45689d)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13e23c4580f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c43786d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1322240c809)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2744681d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762dc59893) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe214427849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043c871) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e635c69893)) (.fork (leaf 0xf61bc3686b) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x10ea1b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a631c61883)) (.fork (leaf 0x1b616c2581b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xee15c29847) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2744680d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021842c851) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e434839) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe615c29843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de39c63867)) (.fork (leaf 0x19623445883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f460881)) (.fork (leaf 0x14227c48821) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2644b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21dc39857) (leaf 0x10c611266))) (.fork (.fork (leaf 0xda13425845) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21642b849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d632c5586b)) (.fork (leaf 0x14224447889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1101a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a233448851)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x17a2d452895) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdf65a8855d06550dde7e981891fa90dce3908b4c86db1fe43fb816286c3247c1b0436b8fea1fcc0b143698de62d2a1b3cb4b10c61bca1b2c795150d0d8e5a98269060d0d8648e8162845708ac5a8435f96a621e412f830886b7047c0b642d39ba20b4c6e94307860e2d4a1acc92102c50d4e0c485e286232d4c1a58310868f0c445a9433f8b5a2d5a19cc3a90746058219bcaef15a50cd60b987610f221d6a199c25106210cc61888bb706150cae1128b508653281c5048162864f1bdc5a54323938e27345b1430392d20c0a190c9ab13462d8a18fc445088e058218dc14512860c0e4b6816c85ff1bec5a542fd8b9a029c15b42ed97722002175c5cd0b510b6645a8a5714350b462d482b5888210fc0b04145927e05144a142ad898a134c154c90113350a9e209841902d50a8e7fa900483bf077c71c42a183be38da14fc1df1c690a760ef8e328523077c718419183223522147c1911a8d0a2e0c88d44850b06446a1427f832235020d7c1af1a7509ee0d78d3884f306bc69b4277835e34d2139c1af1a6506c60d88d1c84d706c468d426783623462132c1b11a2d090e0d88d1483b3076465d423f83b232e211cc1d9196d08660ec8cb4835b06b464d41b38366322a10ac1b3191106d60da8c7c835306d463d41a598da06940d48c5e8423069462d420b969219ca104cb450cc5081e5a1837280c72d1c031420595de1ac44004203969a02a40fac4c9026507ce21d816083e3155c0f7c38b080907ae39d873d16c507960b886a7121e1a6a0f1c13716990786726838d1c9d077e71680011c5d07761108b5083b7017c5a841d7941628340b1403796aa0f9401b83ec836f324c3598c94836334440b98d12835f34bc69881a183422d420d5cd1f173a34820d3cd4b1a9a068e0eb8b50832334f40bb8d3e801732fc00581c703b233dc0c88cab1976332c0058cf919be33420c8cce919ce32845c58ca28017076c0ee81d9197a071c65781b7193e06cc64881b10346069c0d581af0322002c80190011841002e0058c2e8323064461e41af835e311a0d5c1ab18a9069e0d38c648347068c63a41b18362320a0eeccbf199d076e6718cd0834b0694624816f189506960d28c4c83b332c40ba8cb2838f06b40db8c9c835b071c0ec81ad035206946378c7118d2317462f8c59189a03fc62541d9836a31fa0e3c1b3191906de0db81b5036232020dbc1b3191d06d663b800318f106ce6428171190d06c60d181ad18e5068e0d381a318c5069e0d581a718a506ae0d781ab188906be0d781b120023ffc60f41b1801630b20d7c191187506b60d181a918c1068e0d381a318a1069e0d581a7188506ae0d581ad1ffe3ff460e41ad801630aa0d5c191187106a60d181a5189d068e0d381a31881069e0d381a91ffa3fec60d41a9801630a20d3c191186d06960d18c3f034a069c7fc8ff7182d069e0058c24834b064461941a3834606947fd8ff9183106960058c26834730d40c8cb471861002e5a18c22801300245ec800a831700245eb800a831300245ea800a82f700245e9800a82f300245e6800a800f00245de800a800b00145b9800682ef00145b8800682eb00145b78006800700145b68006800300045b5800282e700045b4800282e300045b3800282df00045b2800282db2d245a28b5e82d72d1c5a18b5c82c72d145a48b5a82c32d0c5a38b5882bf002c59f800882bb002c59e800882b72cbc0054159964a002a0abcb1b001505564f3800a8293277c00541479192001a0a2c8c7000d050e460800682832284001413f913e000a09dc89b000504c63c58006825f1e0400341238eaa000a090c7510005047e36c8006823b1b54003411b8da6001a08cc6d1000d045e3678006822b1b3400341138d32000a088c6970005043e34a8002821b1a14003410b8d06001a084c681000d041e33f8006820b19f400341038c86000a080c63d000503fe31d800281fb001c31c800481f7001c31b800481f3001c31a800481ef001c319800481eb001c318800481e7001c317800481e3000c316800081df000c315800081db000c314800081d7000c313800081d3000c312800081a7000c311800081a3185400440cf8c260022066c60d0011032e2ee80088193176c00440c78bb20022062c5750011030e2b88008817f137400440bd89b2002205dc4d7001102e61cf8004816f0e7400240b587360012059c397000902c61ca8004815f0e4c00240ad87220012051c38f000902661b68000812b0dac000409386d20002048c3670001023e1b28000811b0d7c000408983660012042c1af0009020e0d68004810306ac002407f8352001203ec1a7000901e60bd800080ef05dc000407582e20002039c16f000101c605f800480df02f4002406d81760012035c0b9000901a605b800480cf02d4002405581660012028c0b1000901360578004809702b40024047810a0002022c0830001010e0408000807f01f4000403d80f2001201cc077000900de0398004806b01c4002403180da0012017c06b000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa16142828b03c2395a145c4d31cc90a162678e7284f309e414281e11ca90a162698e6284f3133c738427784ee09e40f08e5284f3134c7304277899e39ba0efc1df04ee145470e427789ae38aa132c2a104ca145470d426589ae38a210cc29f0432145470c421989ae389a10ac29d042a145470b421589ae3892108c211051606d469382788423069c6a941b7836e0a1413b82651a4906de0d38d508353086425781b7042a06a410884d88c233c744d78f1a85a32d5c2e482d08c1f2d5c2e682d082fb05cc0e8819902f9143e7788ef308ce143a306c1710d421a6a1dac0010769182e4248b52892f05c424b44a782e2125a224c16f094d0f060b983c0810f05c40538086883f11245ab44018326107a1ffca5314aa10041ff460982e6073c0cd817c87bf0f7c5a5439782e21a6a1c8c39116990026004839688872d5c22182ea83cb1f8c0f245ff80d6012c23745f5809a01bc23745eb88ea2e2423745e396961bd45f082fe861b2d4c1848ba9061917860fd8b9b03f9046e08d8b4c8bbf21345a940c182ea03022d8c5b116ad16a62d48b568bbb001c44c45db8002229a0c4c1891639176600288ce8317062c30845d78de62d2a2e8c6f5169517064278b528b77212c5a945b382ea1b6a2d7c1a116921df21b7c00106dd16b60bc89e88b5705cc0be45a782ee1e322d2c171010d0f961f28b548b4305bc0164227844e2d420dcc1770371088e1118b5080f7000c03d459582e61d6a1aec00706b90fb61f68b5487d70fac5aa43e787ce2d522c6c18b1651162e56a8b568b0f2b645ab458180122cd22bccad116ad15de56d8b568aeb2b5c5ab457395a62d5a09ac135169904ce0998b4c8ae316ac5ab430f861e2d4a198c33116a515be3928b4c8ad705c434d45698e522d322b1c7211699156e3938b4c8ab31c8c5a64557909a2d4a133c84916a508e60048616836b099c5a582391a0a334467d8cfd1a0e1ccc6748ced19ae32fc0da42398472334466b8cbf0369154e1a283128aa337fc1978dfc87b72d4c43183da8a972d5c58687f108c9152606d80d702c115165a5885d0d620c9a2a0cb51032608bc115413982722d3229fc40508120dfc29cc03902d5136626c8c6a897b12f47e44531897a3f1a11cc23919e506de0db8c96895f12bc652452f955a2a1a296c0a9069e0ada295cb57052e2bc44f98ada8a4f3e8c5588fa48a3f3a8420d8ea28a3337444128dd28a2f3bc44b78ef28277265c09d893e8a2b384c1a48e108a27377c6f08dd11ba637145dd8dbc8a1f25e45b143e987d22d5227cc5d301420ada271c0dd0bfa0c4a114c22916a11386190899a89bf174c15b44dd858a0afa26dcb5303960c64187442b8aba070429e43578f221e640b14349869210ac1ab8b508857221c5a6434986922d4a1ccc39916ad071e0e5830883631e6c3ce8162835f05bc32341ad921e242c0b141ab9d4210ac7514191933230144ca400b8356136c0c881af036634b40d8800b197e06b46638cd119b5002e66881c719be33d40058d0e89b7069c6ab41ab9ad635a426d81ab1ab5136e0d98d2904f60a3c135c1a71aa906ce13584db047233d40d981c719c1136e685823919e2339c6748d0919fa2e6467d42398366337465f81b5834a330a0d9c1a5035a33220d2c23909b613740d981b509b2069226ec1b71931136e2578ca689b32d44634806118cd135e70f80071c41134e72d80051cb9133e73488df1cd5133679584cb1e59130e5aa8f990a9e3e6a25ecfc508a23f0a11fcfe503163f9a0eccfed00123fba0e3c1ad199a076425781c7195506b611f84bd036e06b225ec4af195106de0db8b4a834f352c0d38b530f3e353225cc9ad169512de0ca822f045112c65a8823300a60caa257cca10156328a112ccfb19fa1d3c3a4816c84432d44110807f04490ed61c283b506dd12b65ab890d089112ae01380e2894f193c3234497922a1a9434d4491943a2fec50f448b883a1226050816a88d3065c20f44679de22604779446596ae2b446038ad883e710dc0f944638096014414a445f8b5e2d5a22ecb57161627fc56840af88d602bc23844558396151c0fd445393ea27dc0b141a383461e5c5a9445195da16ec5ab444f969a1c8c211844d8e5a05b212ac25304aa0582224cae913da2b6a223c53f0a862d82222c6f9169510ee0e08435830a08bc0ff442989e213bc0b044278996103a212c94317f62512211cb4d0e46045c390441f858e0afa20ec2b7057a0204201c2c902d510063a5874d16c50ffe52c8a5514a6295c0b687450e8e2d8a1fccf7914b63dea1f8c97d130605b21f7c2a708190f8e4fc8a8087c3248c4ca42dd9ba20b746e943df8d4a1bca1eec07f02d50d66491835887b72d4c3c787f710950f667e585d51f990f5e431884a87ab2e7c11343d3940628040b143cd9b0e36721e3cdd1059a374a1e2c72f0e620e6a1e1c10f0246058a184c30916a50f063b1875a8237045408d872482f73eb40bd8fae86c72d4c1a18362827b04f45a6435f90c60d7a1dfcec51db10ef679c81791e750e7e7e7839e826f2d341a5813687431574204437786ee3f621cfc3771fad0e7652a8a5316c50e6e5848b0116c50e662d98bb30b510c2e5a9830b17620c1a019c03316a90e5e584888516690e565238c1514950e4e3ca8a8687231b7c392438f8ece05b21c1c2570b5d) (ReplayFast.packedGroup 6 0x8a23cfce8d1d5e3ac43cbc51f1d2a39dc740478f9d563ab428f8e770c391e361bb8631073e1e023c5c1b115011e2626584048f0f0e34213478595d218de4578a18801708fc31b800b1ada1d02005c21100151e0e7a38a051e9108fe68f81871a4106a65aa823f009206a23c0cfe303b11dfe0da81b28efb1b142b5477381561b2c2374771961a27fc56e476f8996273c23a476d871612fc23a433582c60f4c3bd83348ec327cc56e41078ade041c2b1475b8e5e1cc45b14759969a1cac36085688eaf22e43aac6b1127d1d4e5f08946809f2d3439586c10add00ce019804f0b410e5e362839686172d4c0ea834b06151d465a8805d16a215840cf81d303b91d3e01d85a08e2f3b0476b8ee90e2d162e4f6858a884310840b5474d8b9616d23a5c0ab056d09066c082411b05069666881a48e8f35bc1088b511b1e1d023a2ceab0e873a0474a47419b0208dc6c1473d9de2121c779473b9eba3db239bcb4d015204ca394c26b051d0fc66d48db082333bc41f88ef2822b046408a8942823b251c08e893e87730ee41d9816084b7096c12e81608e2f198431686631e26199414f87168e4f02ac2354725969a0d2c09947239daa1c867748efe8e3b38ec45c8e3c8e3705c40b0471986ae2a0a38bc6691ea61c1c388cf610e1f3dc47c147078cea13341bb863104d60e7c14746ff904205b237ecdb11b891bee351856a8df32d3439586c30add1bde363856a8de72d2c35888710bad1bc62e9819f0a591bbe5a5872b0d560c9a376c9a7136a0e72375c2bb173e0af2373cb570b9a0e62372cae916ae114412b845e8dbf099c5f685c08db70cbc18c85c08db30b1c0c9868c8daf2d2c1ff86990caa178a36ac0ab0152158a369c34306251b461a480ab0ac51b3e0c1819b0b551b360c181bb0b551af616486b981420aea35bc78f07811ad65a586ad0e560c9a357cb4b135a1ab43958863064d1aa63b4816c828f287c0a38a188d4327bc4f881628d3f216c3ca88528d3717342ea85788d33295c52c816c8d2f1aec30646958d662d2a349c34906861702348c2330d1f01042f0468d857e2e3416043d596a20f54195468b8f2a2a5c5454689867a0d445b0407380ea01cc2d4468784de09b40b0468586920d0c1334683837a070c133468189da13ac0b041f783ee2e940fc467f845e08cc0b5467d96ae2ba44f985728cf727ec4fe81628cf323744ca4677935a2d2a316cf011dca3b24768462b88362d52314cf591edd0a767a68f210539189e77b8f0a8c4b3b3477346239d9a3b82310cea71d7907860f08e908c3b39f474844d79cfa3a5a267c4d7099d186e6eb8dec8c33375c6f9461784e6370230acdad1b81184e6d68dc6834f069c6ce402d805a35e2303cd5f1af1180e0168d728adb357c6b9451d852218b4786429184ee18ac77c427784ee18a4771427784ee189c7674277842a189475f4215842a188c754421583c2188474941e183c2085413b82911c8507860f08e7e842b135410a861d1c091356261861b1bdd130e13f86191bb109fe13986171b8509ce13986151b5d09ce0d386131b3d069e0b7827f1b1105be01682731ae900b612181a71ac10036007800d02de016c19c802c897b2c843bf4375964219e2073c4d501cd0a8e2b6851c80cb15b403241698c0e05a20dbc60306e906960d28ced036e130c6814243834a090c1518cee82f705ec25e462f8c5e12f2319c17b0c6519d631786328ce73ddc7c446719eea3e22337cf771f0d19a67ba8f868ccf3d547b346659eaa3d92331cf17054119867778f048cbf3bb4782465d9dde3c0a32dceed1e0519667628eda8caf3b1c76d46539d8e3b62328ce9d1d65193674f8eb48c8f0a2c74444d389a63a22322c4d31d15077e6fc81de8c8737ec0ef461f9bf6187a320cdcf1bc518fe6e68de28c7b373c6f2463b9b4a36e231ccda71b75002e0058d948c6f002c6c941a58c6e06946624637998233620eccfdd03b10a3e7ed81d884f73f747f0426b9fb63f820d9c1b31af908460d98d7a801706cc0058d7e836b08446b141b38c6e09ac147827b036a06cc69546378422359a31ac2111ac907667ef81d886ef3f441bb44bd9f8212f2319cfbf097914c67de85308c633eec298417b9f2e05ea317cf9502f513667c984d8899b3e4426c44af9f1a12ba150cf2905410a7e793829e877b3c941de84cd1e650ef61de8f408c5b3bd4315cedf0c533b2c313cebb0c4b3a94311ce8f0c43078473d428b9c920a2a269ce4b05150a16723828484f3391413c44cf9c8209da0f0c291099e134c71f81e11ca1134e2698e5e899f133c73641df9c1a077a30fce0f03bd099670582648a2b382413242199c0e086226bce0304290a4630e829109ae380428a8e1489af135c711461d9bd6186e6ea86199b7e185e6d586159b36184e6c2827f9ae209ce0d38d5c848734040db41a78986069c13f82731a4633fc12141a7834e353a261cceb0547330466a41a998b206a211fcc570351076615181d9047e3faa0ecc1d91fe50a8e15184c3047e3fa2261c1d91fe105ee0bd8fab09863e820bdc17b1f69136626c8fa909863e7a26cc17b1f6512be2578fa709863e72257c17b1f610a8615084cd1e6d0a861de8f44853f0a7c2668f34853f0ef47a1429d853a1334798429d877a3cfa145c28b053a078472c429d89a6399a145c4cf1ce9))) (q (ReplayFast.packedGroup 6 0x4e46f48f8b1eae01a42ce8fb9027a0bbc0f3813d005201a40c182b483cf079c7468b550a3e39e42a882e91b2e36a431d889b0e8e368c6da864103be191c32886351192234c65f878112223ae4783818303da360415a80d919ce33440168ec91b160efc6d08db11b96144c6fa8515050a3a1474c8eaf1d86235c4cd84b883cf166c2c186e105de234c17a8135099623545a5413d8dc20c645aa88df00d2079c09e859b0b0623245e586e10bf62d545a588d30b1e237446d81391bd2147c73c8e8d1f163d5c65f806905d215446cb8da90c76244475c8f070b3a3ee446c805f16a1236667381a50c6a1d1c6d18db50c82077c3238651030607b415a8d8100ba35b46bb8d8b1b4236c46e585131bea14541428e851d323abc761865711ae26b44cd41e78306079c3a782b491af3bc426589cf1dba196c76486631daa19941fc878291ab2f2c48889ad13350bce4d6899a827b1b845e58b4b122204f426589ad133504f609b8b508273008400c830505f20bcc0338b4b11a610744628881169a04e45bf813c91a7012c028829691a3237446d87b0919f3bec466c7cb1e1e0ef2455c86311511b864668b5300d2008400c858f0b06166c5cd840309720a5c34a804b118e2d2c1b386e11155232e0108019119523363ca8b529197100c04e86ea829b05343998b4c826f2d3402f8136919301ac038829680cf019c0368296918f2d2c1938bdb088923163ca88630f62214a461c88110a51e0e7788fcb1dba11b4774838b1dfe3da43c148c196aa237c3d283ec8f631fbc3f681628f0333f467d814d16961f0c5a646739eae3d747b986730cea0ddc3c0839f0c621ec426648b7922226b44cb48b395f21632458cb53065e22a62ab8bf50b75176e35088a90bb5229e22988a3915e176a313c627053901a65e580691222228c4cd446396a6236c46e88ad02c61fb42dd40698b36160c231858f1796132c48888b100ce01a414c8319065e22cc45386eb16a122ce25c899700d20a64197831908c622ac4568b529163166c2c182c90529229e5a987ef114d22b646d81b091572d4c2ab85bb06922fd415e48a796a617041a4888116a22d3402f8134914b017c5a848a3935a2d2a450cb570ae22f242d8486796a20754433487b96a621ec42c85c0913f1e6c5018a80840308045bd81fe913b22440b188db1329226e5a58cbf034a33a43e18cd10485223635187dd111907160e281c902c1226605a816a912f0a4c0348298912b37146ed48939e2618c414f84cd0e231f2438844b7896e2d42241caef0905075e0eb88db0bb5100e16384029123245c48d8162911f236c48b8996911b246c364856a9117102c5df8408910f2c2c20f4879921a21d64d68996849b37a41828de68497092c1268b6090db1f247b0486b81522102433c55d03b92186356816c90ab11342ad4851830e285a427c7f1109b2c3c56e484b8d4a22bc0b1484188e22efc237483780be0e8241acae913da20aa08ac1150c1920ce42e86b10bad20b63f28aef15b920ae50d8be7144120963f88b0d15b9208e4c186991043000c240816a903722fc2ed4817857e2e1c15d480f80be2d32113cb51044e2df41144679932a19e446d836c901b0d3c0ee480393da2c2c56e47ff8b820d2411547fd830e07f23fdc0a90269078e0f1804d02651f9e057816a8faf2c342bc424f96ae09a417542499b02360c124824f02d51f5626480a908d51136395844c8fa707e404181fa8fa32d342ac8be30ab502e605c816a8f9f00ec0e481f88f073c4c334829f0cea1f241bb8f610f023dc41cf8f83099a18c23bfc17702d91d4e57787568e2f1d4c4a04611847e1dfa293c5270c221e0c7588ec31d561c5a0dac23f1ade2d446ad8741036a35dc6c54747847e1d1a383c5270e0d18be293862e8cc71844331429d8f06184414e44af8a4e12ba1dec611077918d611f8634899f1c7426742798e3a09e2142c71d0509191e38e8646842308fc10847cd847e06d2016c1a9047e00b20d9c23f036507860d4823f0e3a078230bc23f0352185a13fc23f035209fa13bc1a90e3a08fc13b4215835208fc38e82151d79180e0d4823f0c05135611f81a909a9130e0d4823f098637b20d3c23f0352069a0b7c23f035205ba121c23f0352090a0d2c23f03520692139c23f035209cc6e3463b801618ea31cc00b0c7119d6293867482f7149c0bd46338a4e18ca26cc52709b1133629384cc8ccf1e0c33346658f06199214fc611053d0a863088f1905411f2e3c18f508f931e0c7a9419d833a16aa1c4c38908d500d60fc803503fd1f1e0e781d302c11f165a9830f172a0d1a3aac3c71bbd187e5468a9316c5162e489891502c5134e574858a890726b43aa42e99ba20ba46e9447b88f6120c5b042658e3a18443c185271b7a0f1c30a8ddb0c3237dc132861f050a134c74286511d320efc757865b1d86198c76a86651dd219a477f86751e260ddc14f87811ea60e7c7b086311ee23e0c26643ab87560ebc0b0438396ae17341c147c399fa1ccc67d42b98ba6067c15c47c1830e1dac14d47bf93da1a6450f47bb8cf6058c3dbc8af14451e1633d878502c51ed65a981d50f670d0c18747b187f23e0a3d7c8b502d91eb60d4823f1ade069a3d3c9f30aed1e9620a841716c11e8e1538381081d1ace45c86b3127d192e336864b035d1e865a88343033e) (q (ReplayFast.packedGroup 6 0x1c5b04851830e286c6078850956b2a5c3ca8a8295672d5c486867c956329bc65f8603079a1d0254fc071153d2aae30a8aa98c320862553c9ff0a952a8e4ec8a8295432d5c5758746953f132c4e7846c953b2d540b582a706e20faa54cca97150d00e603780391131131e2638238952b067c346478396ae24343c143ef87de2d5231cca6f1b4618e2548cdcb0a252a3e5ab89ff0b0d29f62fe85ba94e7070c5a84a71920226b44a14a6f9b2e09646cc47559b7a37243aa4a6782a604d2531c5fd0aed297e4368f7094bb295c5104a3d8c36133a51ac0490bad28b652b882a8d73173435c48959b520f1c6d888949447132402f8a14942f17342964a158aba0e9c202416f997e2d3467387c302dd283620182c0848732fc1218b4a935336cc6e289a8941706b44cb498581522612504c7cb1d31281e0b089fd814e11aa4fdc7e10fc6058a170c2a705c21e924a0c93d180a2502121c243034a1f0c67449f990c6155a425c1d50da51c5e38b884b08491826340860893df1e6c2ca49e994962ff452649e7830e28620e3cb5306322d4c12f81c691ff111419388c700920cbc0fc44a5894a23fa3bfc48112fa1dfa4f2c2191bb637c24f1c08902d5278603b82b686672d4c18c833293bf09443e243bd92b20ef411f871d03520a44788421992b20862145c9590515133e4ac84ce8a2b256428a464392b2190a0efc95903bd07864ac81e0842b256410a49dd95be1d6a4edc76908991dfe3bf816a93b3153c5aa49d786f60dba03fc07f00fa07fa02cc0db00b216823b7c4cb0ede015444c484d92322132022c043008a0ada4e9c19f0a192716021804708d526fe040816a80ab11d402a846a8e230c6436946539d023a6c4de864d1d86194c76a865b1dd2019c77f86690dc21c4438349bd9d361e7a19bcb57121a0cda392cb4d00be1c924ddcb57123215e24dbc85d10a526ce4fb85249363145c76e43f19bbe144c28c83f08a67117c299833e93530f1c6ed418b8b72062a49bc937126a28624d2ca45181a291a210c3f91efd06ae7508ea3035610824d1cae91005267e42b886516c526763278162930f0db4401496986920c3a430c8610635240e4b48902930b0d1415b498185960b145b0497f91ba23da4bdc2c7032e205a3f5c40f16fe102a3f4c7e90fd6058a4bbc56100be10124bac77b0b291f7e3ef87708a43159c2908a8692e70a9c5aa49718d1a0b1c24547af96961ebc5ed86b492df2d5c4f988f892b337fc1978dfc836706cc6b78d7692af3ae44888eb68e7f0dfc23a80b508191ce639c873f02d92556365810692a7017c262840492a308d41188b60929327cc1b68adc928f1a942b5494595122fbc540493b9ab6181c6c58d8d0e8235b42b64875835a21d249cc91110e924ce589858092630d644ca46d384a21b4a493c8810add246e0d8888110a5245e77d8efd0a2e3b7431148f3835e23ca43fcb4d10fe1cbc2b4490983b60772481c8b50e2d1126075844891ff12a45b048358b16229a3d7cb4b0d5a1cac22244e995d21a643df88350ece1eba273c4e709d2154247ecf7f09b123ee03a855091f3243433248f79232273c4ca444986ae112247acdd105ca374a479c04916a90dae46d88dd06d523c65a9830917260c3a332cae90cc91c6654b87188c832bd40c4463d8c8218f46e88dd31b922eec6de48ef91ba2a0a476c25f06251f26008801703e60e1425f846a8ccf132c1c2846a8ccb2d5c2b98bf70aed198e331866685430a8433342798542199210cc21904f108461088d8e836706cc6c846678f92199a475c7c91ec514761de8ef71e210a2e14e871d035208fc28e4285850a1c741458e8a91d30a1474347cb850a3a121dec3bd0f950a7e78a829e8aa3037c2a845678ace2d423ddcae90f75176e45d85da914f03bc45348e7897e132c46b482d921a20b217ac0ef05e91e9e3d38b5691cb21f4397855891c71f8c353856a8d9f06ec36748e196ae2ba44f68ad291b3246c37b46df8dbe2d4a103c8b9040d181e31a860691af26b44cd48d582e60582469c8dd11b6058a464cb0b0aed1e0e57785748e8f1f942b944d396ae241458584d28dc33c4c14f465780ba1682322c54d0315184618e831516c1166e06e81391695163e08284448b0727cc57485768aa303840b045258eca165219aca57117a292217ac0eb120622fc45342ef8f4a0fb2174cb570bfa117a154cafd0b1907b60f68162849b131425141ed81da03a43ed8334827326b4154406981aa03640b040678cc61992013cb5100d2060c15a8bcb122212e44cb88df00ba06fc0338cd1004e2d52033c74f16a9009e2a8824d05d236a42cd8d9717961e0409c8d5b00d2244425c899705de1d046c58da11b6235bc65f82430ada0f343098ddb1be2086413c8e8d03da368c6da8dcb0a2637d428a82851d0e3a643cf863b0c82190c322864d1d723b0c32b8027037e266c02e84cb0b062e6c46488d300ce061c783859d1f72163c17a8f8b11be163c2c185ef0bca0e842928a7b14d6105c20a81fb092208c45b082e714b60d4a17acf570996235c5a6834f02690bbe3e68cbf0c0e090c66841ed9ab618443e68d8f1b221d046b68d7683cf0fe43c1413d82de069c1e687411ad904e65e58139116e2d2a09cc6e10b36160c09c8067063101860308b508273166c2c1858f0dc217ec5e588dd11b6) (ReplayFast.packedGroup 6 0x2d541d28231068208040998135030a060c2478549029e052c54e409b887203445a888e3169e15942aa8b5902b22d442aa856501a2238c2d089eb16aa0e945c08b4b087212fc4d68567086a052421a85550aca16845aa8691074a2e0421c84bf0b9a117c39f85b702d6062c02a8ac5070a0fd40c1828d02c20fb404d848f0b490526540889f151226843ce85cd08be11442db871705de05240038ac503062c5c40488c082cb17345ad89d90a9a2dec5448a8711ba236c456873f092e0fac1928b4b0d4a08c419e82c50db2122c375835d02ca02ac193883b128d2d6e2e68b55074a2e042b28555169610e425f89ad0d22087c21a822f0326061436c82c7065e0c9419685e1069206e42ab85c115860124065879b0f3a2d3c1ef847506da234c5ad44978b9a2d3c165836d0dd602ac24b4b5b871a229a10fcb5b043e1af439f816a96b71cfc24543eb96aa0e9425287a507d52d66192832d15852d3e2df85b708bd2b0e5aa83a515852d1e02a82a6962f27ac5f58b13077523063ce8b171182229a58bc79d11061032460c38d08190bbe5aa83a505dd220e1c683850e361c720c5c4a50316230243dc32d03150bbe252818b05dd16865aa83a50b4200ec251c48f07c90cee5a880d1169605642718b4d13d6097c18c8b810aca155421c84bf135a159c5aa83a509460cec46d88dd074a138c5a689eb04be0c645c08565087212fc2b387b111c60e5c46981b112ea1dec54381871426276456281ff149a292c21a8213162e0e341898399081a123c43d433b95022a244d088470f3a27641cb84350d2206c400088a7071a10343b785bf06760c4c24785510316060c56287a489472d541d2825f087212fc2e6871106861cfc24786d91106122a19dc2f7067612942514883808210641f543178e8a2b42068c15916a60c6412f87c50612034424f848f16a20c5c1098319087212fc5aa8201030a060c2a8838506de204443dc2a700aa15f42df86450f4920461f68b7b07d50eee549861f073a2c1c526415993d6159c539881116922d5446d88dd0776056421c84bf150e276443d82570b9a2d445c0821b042e1cfc36c86bd12e20a9c02083e889ab1354267487b969a22043d8868316a120465a981bd16a105664f5856714e62d1c5a488db11ba2a1c5a881bd0e82085c6b78b591bce2d2c3d885bb04ce21ec0ac885d1102220c67488e31f7233441218d5b0ada0f3449d8acb1b6636a43098e8d16aa147c73c87cd036618e45668db70c7a077c3238651152237d428a87cb1d323abc563865916963da476e8f8b07f22a34287865b1eae2d3c13f8cfd102a20441ff8a4c96b3095c50b4b4f9dba37746f882190e8a2b4476b8b4f1dd23bfc387c279053e1c1e334886d0e1e1c1a5a7cedd1df63b947648ed0969327ac5404b4796a606f45a844e38632097c271468b93e61a2a5a2ced31dca3b2448b4b438ef61492471c9eb11c51d763ae877713dd0dd61ba866a8c6318c40b047df95de1f7a471cae91049085636388e283c3078410a86211683147c73b4b3f8b6e16c259ec61d0c411d1e5ab8aef0e8d2cee0f1816a835306a413b8edd0a2e189a59cc6d909152cde5808576966b234c43c46558caa2cce39685e2966305140b64b2f84be16ea175c43905d52cb619d8315061d2cae22685e296531fbc3644b2796a61e542dd4b258aba2d4249cc43912712c8e0b988d29643096413485ba91630c644584b1f915e288258ecde70c352c6e0868326963302bc20e47459d1a2d5473c851f0e892bf64d685d68d931b244a344e38696138a1e8c3d10bc12bde18186ad08492bd635286c70ad52bce39e816b09033bc42408ef294df098453749a3920a268a3c7ce8d1d063a543c7458193aa160247ecf831eda23f43c648219de23bcc39e882102310e5e352839695e31a5c34c4aed8306058252ec8b514b92b9e45a844c95c7240c4304ad98baa173420f4a35946a2d5256bc32f10c61b4256acbe50ad12b4e4698ab9939e2682537c1830b5528465088a4e946b178c024895995720c9a4abc0c908e9202615383f500a90c5e18b8b52900f3bc423e8ef28e3b28d40b14317862e0cec18745a196aa00ec2d083fb07d1194e4048807148918c615a83b488433da47b6842087b318c41cf43bd9202273c46b429d865e0c642dd429192ae0f64329413d94de32fc09e428b92ae29bc65f83bc847f255c65f8a6f051506a64ab8cbf14de256414e871d035208fc1488f0a8ce70f64339426592ae0f64132452792ae0f6429347ad94de32fc3d6470787b21c1a310c9570c4119664ab8658877f255c1df402d997e00b20f0ccbf14de078230bccbf14de185a13fccbf14de09fa13bc95714de32fc4ac82768c0732fc30144d5997e29bc26a44c3997e29bc26141a7997e29bc0d341a5997e06921e6ca6f079909ce5378cbf04e518ee537863a801729bc0058da51b750dde1ec8376873f0f641cf4ad192ae3b02566ca6f1b452b2e5378da0958f255c76147bd80921ef40fc4ac5864a08c40ff49c396aa270c1f64a3587a61dec52249c3938628d2561c4a505dd1bfe40f86fe957f26b44cb400d8076003255ec09d02692aee358885d16aa113417f854500922ae64e183e480b300ec02c421594de255c65f8e8d04291e361ec86330f191b460c2820101120a620cbc197058e11a436882ba956f)))) (q (q (ReplayFast.packedGroup 6 0xcee38583268663173412b8b4d05f2064c50b421d96aa147c7468e791ab61f340d98639159a3344121893b159636dc31e8de703be191c32886591dba339c09e89a91be208643a28ad11dae3ba4330862d00ce1b84334886d1ee23e0c266817b06ee1ca41cf8531095e3dfc7b68f5d119a2d14310861d099e186c6b7821c85f32d341a780a909160af409a82138d220b1416581510a9a2d82061c2130185083e5aa8b810996236c46e88df0b9a095c2b387b107762d341a780a9018604d410785410456068417c838d148a206440a89470362099a17cc40d007211b2107c5cd0d0606ec0df8815056a220c3ea40cb91be132c5c08b55056627ac2e682570ace0c640de8343018608040c381850306083c0de8b5513d62e0426588df0ace0c1417c874f056a087c348841913b2103454383850195083e388820f169a0eec24581bd16aa000c34889d9150e1244456884715e10ace1bf84130819083e2e68069015210fc068809108d5032e38d88ac817b2d2c4d6803702962d445a9831904ae06f41a1830f132e2d542e688df0662266c26580c304023d5c0c18d5b0f9a06cc31c8acd19a2090c49d8acb1b6e18f46f481df1cf2191c746851f0ca217a43a08f071ed23e2c1fc80bd07f22d2c4d6803702962d445a9831904ae06f41a1899716aa173446f83311336132c06182011eae060c0c281871ab61f340d98639159a3344121893b159636dc31e8de903be39e43238e8d0a3e19444f587411e0e3da476e8f8b06763ee4065843f056a3b24034803b077e05bc0fd83cd13b236cc2488a9114b237d44108515041d032e5a589ad16a60c6412b81bd0686265c5aa85cd11be0cc44cd84cb018608047ab81831ab61f340d98639159a3344121893b159636dc31e8de903be39e43238e8d0a3e19445c083c70e823c1c7c5836f079a36cc5488df50a2a1f2c74c8eaf158e19641ae8ad10e8a08646f88ddb019633445a587c31ade08ac13982b319ce199c03440cb969a032c3ea40bd9b7a1d546fa85150f963a647578ac70cb202f421f859d00d23ee40b7835d079a0d1205ecb5516a606f418c8343018608047ab81850aaa2e047c5821f1ade02f21a2cad113520d12107c65b0f96019c74c86691d5e19d456383771daa09ec77481d91dfe224c1cf40cb870a01a2061cb810466083c11780cb0586028415380c302d50be64f588dd11b61ec45c084cb0ace0c1417c83bb037a237c5aa874f0632236c5a6872503c602ac05289470362234c543817313b2058421a82a7081a0ad404880d08777237446d87b1110227444e483970362234c54388530ef621641dd436f99a2090c6ad8d6f0ad90d1615587448493001411240bd9cf2356c3e681b30c722b34668824312762b2c6db863d1bd2077c3238e8d16aa147c32887551bea14543e58e991d5e2b1c32c83c71b7a2d4c18c856d1dba006400e84190492062c1e689a91be208643a28ad11dae3ba4330862d00ce1b84334886d1ee23e0c266817b06ee09ec0ec839f0a6212bc7bf8f6d1eba23345a286210c3a133c30d821d068a21ac05488f1057a02f4067898086bb3b7476b8164868311d4238837f09110cee586836b05df2ba456e42ab9be20862045c08b0b4902e623a805501710a361c2846a84ab2d54020841907d108766688b4b169a339c3e1861682972d5c01b8b4b02962afc46e88db06da23820a5ce7916aa2d5c4ff8fb71e0e2d2c6ad87cd036618e45668cd1048624ec5658db70c7a3da476e8f8b1bd2077c323887911ba236c0a58e8d013636f43aa851f112a37d47ab86511be214541fc82190f963a043a289bd15a22b1c76b865902cb3ba4330862d00ce0566370866910da3dc47c1814f899a1e320a5cb5713fe2c341b5846481970b2420182a701870dfc206409b96ae1fa419b40378296026c0678499091a124c24e80370bce030c5a889eb093a12642b38a73169206ec0df81650aaa087410b821b11b623745aa80cf091a128454389d907da10542f385cd0406260415f88810f621a0a061cb510316030c5aa80cf07ea0fec065403796aa159c5ab89ff0e8e152c0a783ed07ca00dc024815916a2095412c88e084ab030c5aa8b4b135a0fd41fd841308060954197832517360cb42eb8ac30d2a170c4ab829484ab10d410f816b0baa2e34239806b00e214aa065c413082a17344c080550cfe0a9c0c981850a8206e40658688831720445aa416584c6165c068816082b32d5c4ff856714e62a0446e88db06da23820a5c09b16a6094418c84a116a206f41a183468137026c0ac8b5117022d5c4ff84bf0ace2d541d2814b16ae27fc2b38a731502237446d836d11c1052e0a785a10296096412982550d3607cc1c287c900aa0aac2a083ee82972d541d28b8116ae27fc2a58b4b097e159c3488ab3083e2b643fb87f911a62a04544879d107606c45468a93114e0e34206841308061bac05080a90cfe2d342f083c5029505665a9825106322d440de83430f89053e5ab89d91512237446d836d1565052e02485e280c701840314149817e2d82068c38506dd032e2df80cb08e9026e12b8b55074a0cec5a88b810aca15540688b4b02b210e425f89ad0ace27ac0b2815901a22d444f58b55170215942aa8b4b087212fc2b388e3169e026c4ec854d16f62a2454388dd11b622b43d88397128e02ac1f58325169a) (q (ReplayFast.packedGroup 6 0x2d2c59488ac92c721a442c839c8da71b4c1fb415980ce3bfc0ac4773969a053455e46d39696033c42e86b116aa2d445c080371316236c46e83270bae27ec02486d316aa0e9453981b1042a07945a680ab098a0d3c2a08133026a123c0a687728da7255c53e84a30b7606f414e86d287ef033c01b8b4b077a2afc46f88db11ba0fdc5a88139162e159c5438b4d0aaa15945c08b3d04ae258c10b8a1692c72d545a5895f12c62c6c1984b3d91ba236c59487b111a625d43bd8a1313d12c6e594871c962f2d545a58b510aaa15945c080cf006e29cc0d88b290661053e1fc8ac31f063ee40a74af18fb2214a1e8c2b700a20afa1e7c3cf07a12b563fc88d29387270c1f44ad39bb62aa2354c6a9135110b6216840291330c0c34c889902d92b0e1b689a2956f0014201483390662d2a553c9cf1335277e7dc8706819f033c5a98b51037a0d0c364cb530632277a251c49f09450cce2e68b38819f00dc553803716a62d2c5a881bd06862a745aa855517020ef45a68333135a265c46f859b0996033c1988b51006e2d4c5a581bd06860ef45a68333135a265c46e859b111e159c3644aa796ae2c2c256433185660cc21bcc2a702d60de420646c9962a257c4a7871d0d92043c2124a9d96a60c6412f830e948b1b0c2d94a07969a113456a844e8e0f3da47ab83f90e0d27f61e686128c37185c1e3861a92f726b4569439f899a0e7a4abc9d913d6148249dcb050c3d238e1d180d09183258c4af89a4913322f42ecc8b50bb11c8e56387230dc1224e4038ab70a1d220e055856e90f706d4565486b92762b2a424cead15a1207e740871a8d531aa46ed46058c0a11d240cc38b168d1dce153818a86e717ac23a877309960dca298ccfd02a633ea1cfc17b095e0ddc298827b073e07621f7c4c907dd20560768874801b0364006481190fa1702404c34b06251fa6119807a8f1f251c0b1420384062d32354c5191b790c963c784ce85bb121c4a1413d99a22d2c6ad8b4d19ce1f0c09e42d78d521242169cb55074a0b4c16e82d706490b6e01d83e885af37446e982db05ae0a9a3eec88110911f6e4758f708f1f087c30d477f8fb62d0a3a3ce7916aa3a3428f8b3c8e7f04042eb47299636175a38fcb511ade1d0413f446d9ab62d446b7874108d91c6e74a84888d2f0f1c6ed468f8f960a4223ecef11de611f42428b6086132d4c12f84ed09d60c2226ec33d09b91a266fa85148ce7092c3478af28ccf3de452d8f7a8bcf1f6442e85c08297121c0a544a98bce12a443d466587d606c4316c7b11102099a0cbc97b032d18860d88453150d0e262e48161056a0e22302c0550c0300f444c45c39b162b2a2d3ca85181e2a022d2c9d913e62a1a2d0c1f3140d00de01b856116a1165e5ab89f30cc914ae2db85b487df11041f7419d83060672252c6e11df621b44668672861315441844497888227f21fac6a707e912267558ad084070d3c10141eb83d61a62216c42d130111b62b683cc84c70984131816088cb0144038884087f7208414843f789960fdc4cd89af03150fd63ee877c84973bc47798af3090a11f412543ef814a11aa1f5c7ef072d0f9612983c5833214b21ddc77914b21da440f85a684eb09d4140845e852b0a545cd829686df2764248435d8aa2060c1a2433b879a36ca196c6eb015e100a192c4a503150be65a68ce70f8609ca162c2b302d5087e1e68614843b3bc4779873d0295086e5538b56841f12bc0fec531073d05a630f8a8682cf3a0c74a414b93061dfa0a4c0ab0ad1032e74a8ee501873aac5688ed0817f1f242a840bd8f1e2b4201bcb4b006e02f455f88df135a266c2658b5117022d54159814b13d6173412b85670196083c05f8a730436085c543897113b2095205fcb4b006e02f455f8b550a3e3a3473c814b16a226b44cd80cb1bce356c3e681b3159a3344121893b159636dc4f5820f0eaa37d428a87cb1d323abc5638dbd07f2095c2e688df0996030c5c082b30aca155446d83c70e823c1c7b485671f1602fc5a58037017a2afc5aa851f1d1a39e40a58b51135a266c0658de71ab61f340d98acd19a2090c49d8acb1b6e27ac10787551bea14543e58e991d5e2b1c6de83f904ae173446f84cb01862e0415985650aaa0f1c3a08f071ed23e2c0c28f5705f21f0c0a48f5716aa147c7468e791ab61f340d98639159a3344121893b159636dc31e8de703be191c3288b4b041e1d546fa85150f963a647578ac70cb236f41fc8b810996236c46e85cd04ae26b47b48f8b02ce06140c38b5511b6237446f856715d216741b6821f00061a444ec8a870f7e1a5c45641679f720d745688745043237c444a885d0a8a27ec38485c0829308741a788cb0152122c15382bd0d2201040c5807b058a0b2c2a68148817f0804197832d06621f0c05f81690c0a18040b3804903fa27645438f57115a0874352833a82cf0f7c2f181b10e12155a05fcb5504020cbc46f84cb05662d2c4d680bf0e161c7c19385570d4a22b205fcb4b0f862d541008325065e147c7468e791ab61f340d98639159a3344121893b159636dc31e8de703be191c32887551bea14543e58e991d5e2b1c32c8dbd11b6237446f8f8b19ce04f44d48df104321d14568836f16aa2d2c00c84190082062c03d8733017e059a1b7c4030dd602840b581930ffe0db47dc8f5706b90d1618c81bd0401) (ReplayFast.packedGroup 6 0xfda5bcc6a5118d2cbe12c8b2e88b7118422d8a148c63132c2e682570c620ad4053832c96cf100c5b34b77871a2922221c90d088527c63b189f114310b7e209841905bd2dd60c9816a8ecf254411443678ece2964248435186a22d22171c6af06ce0e3a16fc2e305bd2dce1bf840e96e30e9c5aa4b6f870205aa1c7c699143e29741c74b2b9696218c59544f596ae24345a68ae909ea15dc2b985d504b202a41a78b2508390cde5ab87e5066d152e2a588e115b20964375457596ae1f9457785748847156421181ea82a72d343b9815293a7174c1c589d296db218c429423d847a05aa2efc3490686177a5b5c05708112da626584c5133508ee11d81b8910f2d5c48288868b07160c5ab45df90c6177a167c2cf0f490b9e0b582a700ae1042171c2e705c605aa5b3c19305852d9613086ce96bf1d042e14b5d8416058a1ffc6d707fe1ab44634b5b95fe1d5a5acc8630f2a2afc42987ed11a525963658303117a2c544b24b4f91a626821b3cb4b135a06b4497864f06cd192e3258162878728641e1893e8b8b17145b047278e4e2d1a0f5ca5314aa07aa5a4c5c5098d2d1e030805f0ac52d162e686e48d432bfc3504b438b96067c15b4b3f90b627ec2dd442b8a8e10aa3f5c763143102c605180b10fd52cf62458b2580ae10644454b1d9696218c35786190d31141e2838f688aeb15d460a857296372bfc3b285250d6221740d082ed057d2c5e42e85ba8a972d5c4f6854a924b376c28a4159924a3bcc764865b0d720562293c9d913d62a22148ca4f17d6292a0d5ce990c9a0efc74082911d2a1cf40d58526960b20fc5404ad181ea1da437f4acd9216243c0d883e282a7054c0b54acb95563a02347c5150d1d2b1e4a885e0957b27c43bd8a4c95772d5c3f88b0d151d29f626188d30b4d198e370866294e73abc32c4519947a14643884a35964a033a501c22f0401270e5a68ce70f863b24145473f980a1cfc0d6442d828210b24e0cabb1695224e1d980d0890b3bcc242889285b72d541d482da85a73d5c35c8ee90cbe019c169471b9d1a147c38d42718d5a09c233dc08b02c109ee5ab867b09e9096e5a9831904b623c2065ce810195076613d81d8930f2174429492789e213bc49349579f721c1a493cb530aa2071a47ccefb053d1b265a983430d91060e0c1817c91cb21641934641960a1902453c8e91d31218677e829e8eff2744499475d95d21d722a9c3c705562aa46f386150aa604f2350c1630d421d9450c41cb96a6072c0e38b9315391d7e2288ae911410f16592877e84db173413683c48dff1f6437f88008b2b1d7c2ca45538632154a147c45115d215c2135c26b051d213601d8428892f173424b455380d2154a41dc25f0632202603488088e471f2c32d8e9900ce3abc3918706906b1a9449f473999fa1ce467d45078a0e13fc2d4481f979e15c2126c3a50499205675786b88f7b10e43de480f903e3b423d9cb53037a1eca2dec5bd167d0ebe7758625075d1dd64fb87ed0ebe1dd44f747dd8fb226da3dec5c90b511dfe067856116a11dbe0de8a9c89c706f4271475d93da20920b2c6d302c91a5e6d48db10c261a5a3a2ceeb1dfd1c466d4827f078e28f2218c9cf133510b608187b085c32604218842c85bf0b8416f87a48e1f03e4079886085a73b44169460986d621322d9c069169a0ef45a5427182da0c0c2d9401384e2004c30441d781d603c441a40ef81d603bc0eb40d381a62052321ca030fc21d722edc0eb01de176a142c6430509077e0ef82848c8f190c323437783be191a13dc37704f509ae1bb826a8cb32b1c32c46d3958e3b5a35ccac71da908461088acc836706cc56645159bee145235bcd8d159519ae48c89868cab273c3b7462d8c5a2d4a0cec253033918e63ee8b528c372d3c5ab45e78bce2d4a30cc6551695153e2a787bc8b5f132c4e7880f081115364938b4c8893034c224452181d6229a27ac8f916ad13ce50284f4899f281427943f5921e0fd2261c9f10efd12a62a684a8897b276429044a591ca2d32105c7ed13e21dec35b41c980c2082a006c1c90019107e30d84ce875f3bfc77d870e82b33ba40ac414f87fe16b41ce40d79eae0fe443686691ee2053a067c9eb006e033c5ab8b0b083d01661d78058812f035c045c09701150fde4e088b286d306f43884331837e06ec0b042f58986133a169ceff1dca12920dac2f50361033e5aa8b510aca15541fb8567019e06d454489d9006e0bd41d28a8103620b4c5a58b2904ae1a945aa84a9074a095457a883b043228d420d842d0e5a1cac34c889913d205dc0d086b9054d0b4e5a684c5162d01660df80588433270c5a541b5866200dc28b8e8d16aa147c73c8d5b0f9a06cc31c8acd036a2b2c6db863d19a2090c2368db31522190c32386510da636a430986971bee14543e58e991d5e2b1c32c8b510aaa15941fb8a7d05a636f430a861904321d145688ed70cba0fe41d28b4b1702033c7b48f8b11b623744ab82551d923b447758eff1eae09e4334814f1ee221b414f8efb0c4a1d1c4738369099e0d0c58e436984ae0acc1994331806e2d441fb8a7d019e29a43ce879b14e615542b28b55074a2e042b3898b11a60cc45a586a516aa236441d832706d21ad439680490d3208244f4866b097a16bc097849086632d34262833094fb2d2c06780370ace29f459e8a8694fb))) (q (q (ReplayFast.packedGroup 6 0x46c083816c8787053c24d898b1326128446f88dd11b624ec5a98795126e2814228853f0afa1a5424783c316a62814228853f0592224a1e1c29b0dd60cbc05083c292772d4c46d88dd0d2a0a4c1978b2706da0e0a49bcb531152218c5a5453f8a7e2d5a449c451140a2d4c247857d0786218c5a543c3952e2d545a98795164e155c45483c3069222e420082a703151ed6114802f13c5053e5a5814f0aa205cc2c1c6a511a5114e2068b81081d053e24d84a108a61254250899301c2037c5a88b4b0d4a094404880dd169a00044c8898b11be0d5c4698b550ec62a5c5028b4b0d5a124449b8699163a1864197887710de160c2148a870ace2abc207841b029d160e2c18a250f6a2a1a229c25116961a9454b828f08a622e444948ff952e0e3a47ec7470481201625087eb91be10ac5aa46db86e2275a368c93b149d19de7ab867683730b1c11781b88cef3d7433b46a98fca2bac2c346779ed20fe447e459f876e167a318c0570655182e5a8834b0961167e2ae89528b0b2d4c42e89fb0b7514ee1ea822900ae2dd2017c229005e0772219c55717e2099a217c7eb1509088e5d28222884f158402f8b8712ed10864f98ab487bb0e34202435b802e004415a85cd08d50bb6265842717021032170c6a90d2d0aae5b482aa85b702ac1768801100a1baa0c1cefd119904ee0c9822901121a32058c0a90dd502062fc8b4b0102237c43c40818bf22d2c0c18b55172216142cf85e50bde020414a890d135a266c26582df106e2d42040c0810a7617ec5a985f916962d542a38b910b3a16142c8859f0d2a24345748879135a250c4cd81450276132c12a80b10bf22d2c4d6890d1336132c0c18b55082620dc5a840b185b62d540bb818515ae02c447f42db82d62e144a688dd129102c6394835a807b00f41ee408196960b6c5aa8b910b0a167c2f285ef052a0b7c5aa82e10082167c2c28b91052a14ec5a581830b3a16442fc80810aba2d42040cb51010211942d78138810302c404042db921a2ba44d686b2844f0b1c16d408196a205ac33f8081044d0b860c18b550a8e17e41f389af121a266c265883716a10b6e16482e1085e10cc0b54183969a060c2ae8b50853b243446b41838bf617e42c8859f0db617ec5a985f916aa151c5c885850b22167c2f285ef17a2237c4868ae903062d4c3fc87f711a5060e5a881c104f629fc53d8a6b0d22182c14e863906921b440c1842113ce22e416d841305be0a9c20e804b05290b6e5aa85470cee0b6c4cd84310c61108614c8b4b05be100c4d6837f08411b6e36d8acf132e12e236dcb550a8e0e9c5a881c117322d445a985f70eba100c19986eb0692028436d816a97332d54209837f084e06425cbcb510cfe05ac0ca8226972b1e6c3ce8358972708bc5c94483921a120a5c8cb91135a2d2a5c8c90d17212e4e0c98228972317ec5a987e50bf2265c5a58a7f162d2e3e57588039232200a36dc6df0db610d25c6cb51038215742fb4421921a266c2ae8426873f3da47af8f6d08423e141cf4b8b8b9a1f525c4c56703b610145c3cbc3080d1fae6098a8288a7237446984530fd5034619c80d0876b13bc1da4b8580d6012c238406f80de01342384a0b91a6282a32bc16106721f1c32b476796a206f43b34b5f8c6a2d446b78d7716bd0fc66d887551b960fc254ccb4b0d6226b419341a383462a625c1c4bf071601525bec3a516a92dce3c0853102d52da612186351aee170c6d982730d520f323c6c4cd0f1928c65ab890d0ae51c5654b8a828c1b28c47b442f59b7a0bd208bc1170c191afe35f856a875f2d5c1ac857284831ae432e83ae847b36046c18b51048208f2099c0ab0e2a04ca5acc1930a591f5e5ab87f10fad2d163fb879b05392cf65ab891908b92cbe43e8b6293772d5c58589ba8bef08cc02b83d48bdb17b42fb8b60916726ac45943cd848618d46bb85c30ada0f3434b8da904fe0f1c554427b84f60e9c5aa4af18db214dc59e44df833e137a55cc465057928b63a386228fdf240455c4329865225d23c9c409015a1012392c8630b7513d61c6840485c72204578427b8aba2d541718b57169609ec5a689ad121a2da441b841313da13d2357c8b51459116e02e841084f72d2c1718b5716aa157448688e7164a14dc13d88e108b6096436c87950bbd09ee5ab890d11021fc41f5827b0f262db22a5c44d118d14fe1b6857288b7100c0b580a10a9510de21b889285c7157422d8b4d00be132429f8b4b05c617ec4318795115114fe12b85cd069e02a446586d90a7e04d222dcb4b10c60b8c2fd861904ae1abc5aa845b0aba2c943ca83670aae05b41a48005066514de2098b7286cf2a5c4f5836688b72d2c431879511510b8e2ae82e3169a017c2648b2f16aa2d2c17188630eba2d1427884ef169a132402f87950a6e22a441b8069082a1c9422d87ee968b2d542154b2f84ae17341a780a90802232c29f81348fdf13242ae8795165e22a441b861b0696202420b8b490c210b8e17185cd0d5e2d2c5be84f1140a095c431861916aa157454b8b2506ce0e3c0b68b45000a0ad4201805d08b61baa171cb7d1706281410588811696218c30c8795152e214c17187ef16b12e0e5be8a051696218c30c84390d5e2d1454b838e8ebb24343ae4b7f877e196a5becb4b04ae218c30c8a970ebe1abc4f5838e96f7095c3754aa5954a) (ReplayFast.packedGroup 6 0x246a155c0e90651069e0d382aa8a4f03f456840d181a22d2a289cb9316a113d62b089d289432c5c5a9442b874e10aa247c5470a4d1216442877e88d316f45ab44378f7a2d5a219cbd1124d107e44087dc87bb03ec38743cb8aa216ca1e4c5470b490ed65ab8587181615ca1cfc43316a50e6656d8b5686ef10fc1da4133869204ca1b8c4cb09e90d764548b5285bb21dc55242bb920e2ca210ac9070429004e007801281df2484077428f91922d5a120c01d003208f20e2c023003e08f20cecb530fca21742dd418f874a2d52088cb51037a1e8206dc79d03621e6c0d688a281af0d2444082b680132744557800881a31cbc4724031881e00c4202408d811a2d5c4c984a111ba236c33e825906da2d4c18c87b316a102f634e86be811b02345a5811116a2264c24d80bd0b9612841cc88db11ba2d4c1b682570e9a11443b08b55092a237c2b080d106920d3c3428683169a22b42fb8af5033a251a068c561073211a45858156817b2d4c4c9849511ba236c3328b55169a2d4406d8427070e152413186ce811b3b240888de7021e356c3e681b300163344121886b1b6e18f473c83771d1a2d5428f865108da36cc6e585130d121f2c74c8eaf0cb212845a887eb1f161d046b788db11ba02347b48b531696126c4c58993092a123c46f82571eae0fe414780bd02e21a94068893f0a92058445c8b4d19ce06fc014818b146a1f0c1f582ab082610641ea8dbd1d0219fc20f871b0e7a1d1c76882411f720db440184a70dbe067205ec2570942126c5a5811116a602345a8828f13d60fe47ab83c7021e2d54254851f1d1a39e46f38d5b0f9a06cc668824310d636dc2368db31b96144c34487cb1d323abc76486b9001618f41bb86510cb21fac7c587411ade236c46e8f691326125446f88d3115a05cc2a48b4d19ce1f0c332858505561c446de8da90e8e02f47698625122e3bac780829f0cc209e4436895701ae19a47b8836d12923b7436f85bb0d0a2c244e18af110d20e7c2b385650aaa08fc0c78a86833b02ac196418f9de22a3424240d183760664537408d96aa2d4424d8017002a0344250810f022223745a98b4b0936262c4c9849511be22e4046818f08a60f244f5819d079210641b8808d00022d2c197885d03ee061412b8403054e0a3c35982970dce15fc5618054833b06740008b5304ae0a3c4f38a690b760db4373419d83ee095c147893f0b062d14373418f811a0f2c22941119696063c24d898b1326128408888d302e615443928436831f0aec0c7826916aa043c24d84a1092a237c0b98551011a12a42e685b50b6e2d441a181c503390aee35288d2838b159411c419d837a114c20a83c907962b1a0c7c6a511a605cc2a880df16aa126c068411196aa03745a680df0936262c4c984a1091e237c08880ab0d8a1b1c13485cd0b6a1f242288551038a063c0c588b9127d0446250849b1326037c4c587ab0aa207140ce8b4b01ba2d34250898b1322264c2b580df021e237c24d8b5502221eac0e288050e561cb42a8857104b212544f586990576159c5308a1f16a2061c2d581a114920f74106835c85772d2c06e8b4d0942262c4c889930ad6037c24d81110f560714402872d0e561a644f58551149a0684537418f90820aec0c782dd054d0aee2d582bb02fe1194153480584b20c9c2b7832f107a25a23d5c725086d15c612c8451158215c2392c8b9127e097c147407980f22782380cb4b10c61ca236fc5d513da2b72088c2590baa2b242d4410f9316043c46e88db02221c0454b86df169a231c5a5872d0e5613a2380c49b09421b9a36fc49b094203745a98b4b0f2a1c941b686e68d372cfc5a9411191b6237408886df01ba2d344c5810f02222a5c5a5869b118d1b7e5a9879506da1c945a5469b8e5a1cac27443ff95ca27721e1caad16c5055e40c838b081d0446502810f1316264c5ab811116a6038406f80dd08522d3454b8b4b118e1cb4395869907862a5c397872d0e621cac5578aad084a0e3c0ab83fe87872a1c1e184908baf3b4447e43ff95f22d8a1e1c7a90f56175a088c79502220ffc3ca8111126e2d445028b55092a237c1a48a9707850ffe2ab886316950f0e5ab82570b9a2bc413d81238ace2a1a088cb57140a043c4c5899301ba2d2c4638b4d0e561cb434c8a970222210c380856b11a61d8c248411191be125418082f7140a038406f84290f2a2a5c5438567029e043c4c580dd169a2d2c463872b0e5a1a645a8899116da2d1c08888d3140a048c248414f880a077404880770aa1043e0878b50828f024403b816082370ffc5a5410f821e09644c982570cf9043e0878805029e046c36f8349021e2d4c24d89930942237c3ca89370dce2d5424a89ff0f2a2a5c543869b0ace2bc208dc10f029e2d4c24d84a111ba236c1b686e6821f051c08d814f16a6043c3f088d2828f053c5a9811b10b62c9a08dca05029e2d4c24d89930942046c12c88dd11b6095c29f85790baa1b9208dc3c3029e2d4c46e88db0f2a224c0a78b530f2a281408d85670aba2a5c543411b8236053c46e88db16a61e5449b8b550936128424a88df028d224e5ab836d0e4a2d2a140c2a708a5051e1c18537164a0ccc1b686848237053c46e88db16a61e5449b8b55030e28144c88993092a237c22882810a7e15f454b86eb028e09ec0558a870ace2bc4054834906ce)) (q (ReplayFast.packedGroup 6 0xd237ccb550d8e03ca361c5d502d6000c06e80df16962d44502830105f60bdc15f81a100ee15444648091007a27a434c8885052d03ce239836701e60e3a239c34504650fa652b8a590d3203ce22686c301e50a5e37c897305d900f602b803c80972d4417b801900962c54199404b809600645a882f70666037c0708681140a0cd40ba80dd169a2d4418082f711021b2c14b8a5913d229242b3895f168e07740f4838d097e1012161c71b027a2b2a14bc0dd16962d343658881076a037c502830105ee05b42268a07020e04144ea85e312c627a42b38283117e07a603b88c880970b240d0817501ba2d345a580bd140a0bec17b82f1052e02f45a580dd169a0bc417d80df16aa06840ba801906020bdc025806b141a220415d87790ef611cc4ec81e90afa0b0a0f4c89700ea15444648001011e058c3a681e907d2106c44c80f70ea111ce3bc8b4b057603745a682f105f6281405e888d01be0384340877901ba2d344408429140a061c03a84910aa2295c5148a33000202442398a8902061c72239cb4d089a281c2278569099602ac21c8472911b225c2288a5d089a1b7a14bc297053611442be818700ea0b6415f855111020aec3bc877b000205b4503866d02c51d463368a06881706843a8403d8ace0cac01e840a910b211454386c716a9206e3a682328fd7159c0174751917a295c5278567005d1cae2b282388d8f276454b86908723273c42288470f36227444886c711b20e4421847238c3e14ba382ca9310d226d4572858c8df72d5c3fb89ba8da336f41e38aaa8d472d5c3fc8b3c876b2d3439889cb0add0b0642c8963058102f605e8b50850701842b381dc817b0a0c1da80bd0fc61f8442388d30d4602f43f087e30ae62d2a351cb4d01ba227426588ec8c5728845f48a1c85831b445434283876a02f43f187e1108e281435180bd076a211c5028283152e23ba141c3b505ee0bec05e87d906021f8c3f0884710862814178828300c2040c315428391a623bc3f589d916aa01242a781fb0c56017c1068b4d139e158c055828305811a8e4698a808c57159c18082f70c56127c24a814e8c57107c4d68b4a8ae33a0449b441f933230244cb43b5817a1f945ab84f109de0f2a05ecb4b10ba281418082fb05ee0ed4315841f0ae2132c4e78b4d01b2035421488ed017a068438240bd931230244d988d30d461bec05e872912c2257439145718ae204e2391c69914911c165a88909142e223453e46e38a2a1c8a20fc2fb05ee13b42758069169a107c5a88751124d18ae2b881390f3a1e6c4488b51139e2d3402f84cb16aa1e54315881b06020bdc17885410ee60a9c2d782ed012201a403a82010cfe028c1e2462b90ba2a6230bc617078e2aa2261c79b09850de6469837911a915c6442890101ba2d342b8862b114603c42b9462b930e1c145a8872d0e56228c4e7849510361b8c0b986430aa20244229862b11311b8e0b186e3169d221642e8a988dc71b8c3f5457181ba2d34451879b0ae50bfe18082f105fe15c40fc808f11f5191632287668b032c444428aaf0b0124ee57f8a5d13b6124245fc0dd06020bdc2b78569099601840a7481b812a0c0417d82f712762d3406a8069171e14d450288df16a201dc0b9802b16ae1a044848a8115121e7444887ab162a22340d888bf1422206a1dac3b516ad24262b389089277127c1de49378e363b42493c68100862d0a491c9510401246e3a083cc922f1a5c4d4841f1b79115e25f8ef10e7a241c048845708b201e603c8550920f0e9414048fd8f6a1a32476c0d506020bdc1f1856703b6077403b80691192024420248e58f2a2db2464c09500560582237c04308dd230e5bb8b8880a72d340298a66916f2d5c18282fb0b922d2c45b85a88def247c37b48a992322a9a041c08300fa1d322b8c2ff0ae11ee602487b903f118c65a882330c61228e35188d89127017c3b948778e5625b4522483b84022d5240fc85d0652244c3ef42e3820a178a080cb4b135a217441982e307ea04043cd8a0a90072404401481991ce2bc2402c38505d9200e5a589ad139e0ef404689a08fd723740d747dd9ade2d445a58cd10f862ac23dec56711150f5e5a9879507ad1eae0cc8a168f47151c11785e08763243447041cb96a617ec0e541cd839a0ec43a747a196ae27b4550477f96ae175413485b08e9b2d441148b8104551a6e5a987950e4a236c46e869a8e4b1e54217470f8e4a0d5c38788dd085d1c9650088db15111c3e1ab83d3150d1b9e7468e7914111b7e5a686cb139e22042b746cf8fe2230a35fc92112460d641ab88ee8137236c46e809a876b27cc57583b482a733f40a98cfa8d3b28ac7b446858f4605aa026c04d0dd51a0e28281dc851f2c2c1478bf30af119960d088668bef122c03f897085df2c3c17745cb96ae207c22f42ef920a27cc17745c585f60bc414b45bd969a1734054834f015e04d4037816a8b6b17542e489a48b670c64476433384ae0cca2d2c7e510ba1a4a2c3c34f00be08b217fc2ff0b0b01245aa40258bc200941ea445d8b7e17121b0c5cd068109c65ab836108b903e65a589ad0d4a152a079c0fb01e603e41384211842236040d987cd1ab62eb46c144b3935e12ca104cb55009208222c1c7e11635036e45680da8a7714ec5a841538e66054a2bfc1bd107515ce480897a8ae325645a543298fe2) (ReplayFast.packedGroup 6 0x15c425286d50e6221140b440899492294427f85010a0a2ab455782830fd602222bcc29d1695140e33c876089a7243426941e996a200bc0f48b24887b2d5421e8b4b121a26b44cd443d81ba2d341818587087a06845a8803d06020bec17b874d097e08bc28180bd0cfe0dfc4834503897e2d44502832305222204281872705c910f60d0830105f60bdc4848a39050610f42b180ab0eba0ada21ec84315d228144868adc81130bec2b88b4d05ee0c041148b51007a0bc425f8b4b087a0ffc2c784bf045222045be80bd0d1a02243da834106fe15e22c7c56301561f2415b80af0aa22aec36280750b1219fc40f88968ae32d342ac855b0156035a21eca050b4610f42b84587860617542c984ac8af318042074571969a15dc2bc83ff1086156203cc7c900f114be48884d3935a266a257c9a71335102e46f83a70b4d0f2617d87ab00d10eae2b3855d07250e06486899b135a2d2a1b6cb0113e62a5c3ca852f0736267c43e885286070c1418182fb0886266c4d68b4a864710e421e859686070c145a582fb011a26b422189a085df064c117874c85d71d8c50f42c981be03842a883ab03e61b6a05ec2c90d190216346879b0792021405e82c90d190b061758b56852f1ad4274422d86da15e201ec03d1695049e02b8233045902f60b5809d808208cc0fd4085810a02240ff403d813a2d344e782ef16a200f40cf80bd06020bec17b85d30ac20adc15f82e5015601443da8061000a215204ec2ef16a200f40cf830105f60bdc5aa856100be161c2e982b7102e02740938089054e101c1c0867e851f06c44f58a970ed62ad454388ef143e234c51489fb136507f61478b5682f73a344748e990c9a1e7c1df86b91dd2198403386691dfe1b844368f711f0613340bd826b03fa12bc7bf8f6d1eba233477d85711dc900f64d6890105820c0c07b803d01ba0a5c4d1840a807b1a9401e830505f60ef455f8b4d11b6237446980d9158605cc30742c1860627ac5a8803d060a10944b5896709a6266c5aa89cd129610ac394883f10b221a41608aad0645134e07b80bd01ba1ca45a688390e5a163c503440b81ba0c0c07b803d052e134c18282fb05d50c0e4f580bd007a0c1418082f7060624044d68ae3084a114457f8ae90d2a1ab43bf85c502da102c55b41f790a220ac51089d903ed12e64ec8547150d0bbe01e830505f61a1435180d905de2d4425c4387870e25da351c0bd007a0c1417d8b4b12021a8c3af890285cb0b945a843f790d20fda090c9f70242286a332c8a50cc91a8e5a6844d0dbd1a1601e868501ba200c5a646858fda0fa45a5466b8ef2165652c89eb14910fa64d682bb11a6107a1c8c05f068b2d440cd82e58ac2077205ecb4b017a03745a6803d100502f6172859513d6246405e859516a200f417d843500d221e446e83e8817b2d341c889cf0b0225fc45488f70cf2236c1a288d30dee1ba405e8a8d0a5d16562ca8b4d077a2d5c01e830505f60baa1c8cb4d0f3a0e422cac0d916a200f418282fb0973183c21ac1990d990b9601e830505ca2d521f4c00115850d163bb859485cb10ac5a8407d912e1ed414c403d940a00f403e80dd0d461bec469841f09710b1e502852315450a96153856116d61a1203ecb4d007a2d5c48c89cf00fa26b45a5407d9342236c46e836d156500f65a5803d00fa2d4417d83bd135a24045a6841f01b203543408429054a033c04783cb02e601dc46982bb142d0a9601e8b4b135a107c1de8b4d11be2d4402f813909960bec2028091079605cc03b88d30576285a03ec03d16962d44502830105ee2a5c3ca807d11be0ef409c827b169a132c543805f0ace101404883cb028f01dc0ee40f3828e242205ec8a90cd61c141b689a715be2cbc429407d969600f44d6841e80972204462401f8046007c0c2867f068900f61788301017a2d4401e82e301be038406e8b4d08522d2c17d82f701e60b1c21a86c30d320fa435a82e513720a9417882fb060202f45a88b4b01be038401e82f701ba10a4079843502ee2d343618a571656193c1f482e500ea01f42a8804b00021be2152c2990afa1004440804f104e275415246f985762d72361c2e30046006c5028491030e1b0c50284910ec605dc228857d14ba28842008b2b115e0aec4ce46c388060a6221ac023003e061433f883a85c7276454b8434858f008c00f8863030a19fc1a28b5481e705dc5a68a0501ee1cb4079888108020614163857d053103ce5038061020a088459585e30ace10d441f89d9150d00f601e80f2852f2d3439680f5108620f41718a0681e700845a88b55097e0dfc483404b85f60bdc346403d81ba037c070868116962d44502830105ee012c0b5803d0df22c5420580030d3205b43bc875113d100f6025816b0006037c070868101ba10a45a58b51140a0c1418082fb05ee1b0c07985cd057e068403b85511192024401e8885149a1a6414b46f9969a1b2c44083b5162a013c35688770eb220a426589d5104e018430f82a516aa241c15383a5071a1be23a8c5670c61102e20583348df310242b38a4e854b258c1fb839c81e72d3450282cd01e61be4152881a8df310e437240f380060fa45aa86c714ba287c0c380f28d87012c0b5800301be038434080dd169a10a45a58b51140a0c1418082f10baa2c2c36182cd08721b9413a86f90dca09d452e86af13b2))))) (q (q (q (ReplayFast.packedGroup 6 0xd40428b5706060c0417b80e101be1a045a581070ace12fc0858065017e068403b8595119211340a78061072502fe032808505f62d5c01e84390216041c25f82f7060600d406f80e10d022d2c5a8830105061fac1c9844d02ee19ac34682b7068201445aa8459120d019608581070ace0bdc17d8303140a02145ab803501be03843408301000a295c52481a100ca220406b868d01421ed2032c2f7020e0c0417d803d060628140428b57006a037406f80e10d02295c52481a116a20a0c21c810b05d211445aa800505e2158c0558841017e01d43578064821702142e68b56820f02145ab85cd169600d41818a0501be02145ab80e10d02293c52c8a57089a26940d082f705f6037421483010ae201840ee810b01561c3415b877b020e1b1408281aa82170bec5a58a5914ae113406e8571140a15bc42288390112169c25e88df05fe178c356810a83572d2c22685e311a62c12085c1050d31041e027806b8d320a4201ac08505f62d5c01e803508721754174845116960c0c502830105e212540358881020e02ac40580af08d611c447280910aa201d45a8806516a9041e4408b4b01ba013c24a849f01c202145ab830301be1a04502830105ee158c08380610d320a442b3814e80d702145ab803501c20c0c06f8429140a2d54035810f156901ae01a8cd1048618d40d9800b01ba339c5a587c316be36dc31e87551b7a04f44d48515050a356c070808516ae0c0c06f84291f161a047b482fb0872175417484511f720fe45028f57060a0bdc1788b511ade1d0430b88e9078e007c76480631b52135474189bd1d36193432c871b08ae175a032c2010cfe01c4035829b00c72d2c42e89ad10661ac454c86ef0e52012434c81f7127622e44ec84a280973a044de8e9b0c9a19647c583f90e36059201ac085060600f4182830105f60bdc178889b009600d40258b4b16aa17540428b5706062814182830105f60bdc17885350a4614a427884ef00d2064446e8a6b11ae24440d685330dca16e42db8063007a0c0417d82f705e222e44f88a19030e2e343e785f702c20dfc059846e80c7042c2638b55003a104c29b888b07da12ec01484b302c212d40218065057a018c13a827b1245042e1f0810a806b3e2c6de8b4b1cf22d5431a81b300163c1c2ea8fb907f2281476e819111ae3a3446f88db11ba244448781ad0a3e06c437281730b0636a41e38db51d9218fc6e48ddf0c8e19441df842310d6225428a87cb1d323abc1618035097a2d443188b38806b36f473c85d51eae042c2fb88b9011e006c01a855310a218340d542c39f722d5c76e848106fe0b4c5c582c288472a5c1f0cb1d05d5042e12a85f6809702145ab8303140a2c1c589804b09ca13c42778069032222045a5804f14ee236c46e8a7f05221ec44298a5914a6295c4b1869910d21d6c22789a702160414222899b125216b2025cbeb16962d5444d80850606281401e8edd060a064446d88dd1d1a012c3d8851f06ca236c46e8b13160e17545ab830105f60bdc51d84ed09d601a446b890f0c422a4c546875b08790d9631a81b3001621ac6db863d1f162d2c73c8b551e0e3ee47ab810111ae36a40d683f113de3b2432381870ca20efc5a8846d003e11cc34b8af30dc50b9628f8b5f0c6a06cc6db8755001618f473c86470ca236f47838fb91dba3d5c236851313522bcc28a87cb1d323abc32c865b00ce1c1c3708eff1dd23b2435c4089952e0d92042c303011202142ea8b0d16960b9452c8a57144a0f8426941eb82be1cd40f543e388462d321f0c8df16962d44502830105ee037425f8b4d089a0e4c030814f0a5208b42a08b55007a12fc18082fb05ee0bc4159839500ea01dc10080bd0cfd0e5625f8551017e024405089068727037401e82fb0ae2156c03b839285cb2d2c0428b0d011228bc51285d506060b9406e819085cb1a2c52b8a5916a2281401e830105f60bdc1788b4d089a0b9403b83e30a6a148c29483e1007a21143cd839487c32a2c50983e100c20834227855b03f6210c05588f313de02fc49843e196aa0bdc1808b5105de0df427380a10cfe0a9c1bf83e11731139e01e80bf121a26521f1c03d0b4e227c422839485cb0adc2b880ab00c215bc43382e487c312fc20843958f3a15bc4988393815602fa172c8450b4d02160448a5714b22d44181830105f60bdc1ca808509fe14145a581dd00be2d34226843c810b2d2c181808905ca26940d08085072a295c52c8a0506020bec17b8393010a0c0c17282f701ba26541f08921036219941f14393969a11342b8806103ba14a42d38a89113e211c3ce8a0f0b162b72042c08502d108b654b8392810b022452c80dd169a295c5a5844d01be0384181839516aa0b945a88a0506020bec17b82f1097e08b42148084887b13fc28281dd00c215c2081c67f0e99021646f8a050d0226940d0857100c2040c159808510861fc43a5856e810b06845748add0282162c48a877b010a2a5c310422d9326236c46e822c872b0c0c2c984ac85cb0b942c984ac85cb2d4417d82f71696159c3ae890d135a268447388df15e22d520b4cae9121a140a044c303140a0c0417b843d0af20374044857916aa2d4417d82f70baa2c3425f83a502d2159c5784169961a2c2458085d50af203745a68b4b087a2d441818a0506020bec17b839509ce141417284df00c2) (q (ReplayFast.packedGroup 6 0x4bc54b82ea8003114406e8b570afa3ee40428f69025602ec0008035071a04b4097415d9e0e044c44d879b028e2d7c6d48db71d1a01fc0f483f11b6218f428f8b4d19ce191c0ae89eb0845057600f846d15e6245c309851504ca05ec08441598b9a117a0a7c035144e28cc4f58f8b07f235bc108800b16a200f476e8f5706020bec17b8f070226226c3cd814716be02245438da91b6e2d5473c801f08da1b1c5098e8d07e236c431e8af30c2627bc28f87ed04c9051e3cd89eb0986160a097cb5116aa00f400f80d6825b2d344f5886310560d9c3578619165611340b6864f0d5a1ebc0b1892b0d7615ac421856e82572d5c2be817300ee044c5a882f7060208a41178b55006a0e3401e80d7892a015448340bb93d639e45aa8f8b07f235bc108800b16a200f476e8f57060a01a42a88cd1169a339c78382430f861f745af8e8d1b66044c0c888d71b6e147c548879b0846237c31e8647122e007c59286510a2a2bcc1df87cb01ae3a647578158810b2d5c5a88035071a00f4182830105f60bdc2e4812b010a13b427584ff0a0a01840148069056a05844938b4d0b96271444083730176032426385b90ecd04ae5ab84370b9216a44d68911133504a603088df071612fc2b08404824b2ad446888e482132d2c3e18cd10202030203cc03d05ee01e2083c90f07d5035e0d2863503662d7c6db8db31522002c31e86471eae286c415876501821a5c34740c19ade2d446ad891a810b13fc341407f96a2132402f8405028e2322032c90d05e500d61818a05007a3b747ab830506020bec17b82f1010a2d5c03f8303006a030452b8109020e00140428b5706020bec17b8125060600d40608a57020e0bdc1808303010a2d5c01a80650182035c4408a57140a2f3c5248a4f03421dec48482830ac61b14469819081af220452b8a05025222045ab830506020bec17b856712120a0c0ee856300521b1406b8a0508be11440c88a6114b904a65278a5109fe13b4275877b03ba01a403085630d8a053a092c68d0b9a0adc05087b480ff2d3467480dd01b203545a58cd108521a045aa8129034201dc4648069056a023c048812b011216d40c8811301da1e6c25c84c900fe09542358055024a0de2094ce79034a18d40d9800b1ed23e2c5ab810b16a235bc5af89091b6e0224148863d1ab611b452c8a570e8236cc112827315220b8432385150f9639e45aa8f0707f204a42618112825713245c44113832226b446e811282531d046ad8fb9079a007c76483fa822706b44cd410b8b9a2612084ca050ace13fc5274107940a06842828a4881af064459182b4818302145ab85cd05ee0bec01e808516ae030408580d710fa05740f5811300ca0c0c18082f1020e04ac094812d169602fc42c80af08d611c45a8822b012201a403a82370cfe17745c28071103a0a6a083c2f705f602145ab80c10216035c43e815d03d6044c0af8a59006a0c0c502830107c615bc36086c50d32041c21e866d02120a0c329871d0bba236c58241138b9a0adc4c2888282170304032889b0c6a06cc0058f07006a02147dc8b570606281401e8edd1eae0c1418082fb05ee2d446b78b5f1b6e18f4089856712120a0c11481dd19ce042c014812f05ee0c04060808516ae00d40898283121222042b186c505f6042c0328b4b089a1dd40a7412f9b7a1a3417e89270eaa17342148f6914922d5473c8647169633443ee87c3017e11344d4845f046e04bc28a84511b06287c3e58a9700960a1c6ad83cc829f234c0c8411396a20c0c502830105f60bdc5278a5109fe140427684eb169607740348029087a249c3bc844c81af01941818085006a030406b8b5714b2041c73c889b0c6a06cc0058b5f1b6e18f4502808908da36cc54886471ab62d545a887391e0e00f476e8f57060a0c0417d82f71696113405f811301b2035450b8681090a2694376877b1336266446e81ac822733445a58db316a21d046b78fb916ae339c17c82e10a2a1f2c085806103ba141c02583cd10ba2a62085c5cd0ae1041e18082fb05ee14a427884ef03ba01a40308029169610a422687d105f9035e44d86350366002c01e830506020bec17b8aaf16be36dc31e80d714ee26643768b4a81af2abc5aa851f1cf2159c0ee80611212339c7468d6f16a208a45148a2b0fd6296439c8a5514a62d5c5028f8b0b9a15c42268cd3156236cc54886470ca208bc28f8fb91dba2bcc085890b09c103060428b570b9a2d2c01a83030a0a06842ca89a5140a292403b80651136021401e830506020bdc2268b55022600f403280bf16aa00d418185050342165422689a516a22abc2b38a0514920c0417d82f700c2088406b888b0836053c1f982a7099217d42ff846501420304375848711021534362819111ae26b406d842d0b5a041a0a7c03d0606019401a85050342269404283010ace0bdc03080d7044216545028a4911360c1417d8b550a3e3a345a885671dba14dc592816b02ea05b433680a1083a064446b8b1d14ee10b41b24113822604b403480911711044e5aa8e8d16a22abc2b381a1094a1f442ac855b0dda2114421899b1332044c46f8a7711a62c947c583c105c9042e7838f571d9206442708321077e29d446e890f1416196c03387070dc23bfc77486b91d5e3a643e585150d2e27ec292410792c6214a06bc8df032102fe48888d680cb) (ReplayFast.packedGroup 6 0xec205bcb5515e2237c464809508420b1c03a84f303f213ec07384aa81271b3c5ca87d6805f0004265803d06020bec17b85a3005e00ac00084cb007a168c23a858905ee0c1411c82f1016a11fc23c840f11be2324486899700ee2d544d78644805f1d7401740318002132c015803d06020bec17b8031121a1d745aa809311be14dc0174093957e2d2a018c83d121a168c470402b805620f4018890d08722382018cb4b00562df441c8001099600f4235805508ea02ac5748b4d006210142078061016a15a40b5872d0dba05dc0a58ae7128100ae0498b7d00562ba40708b4d0002132c01e830105f60bc417b830513b22a5c5aa8031081e14dc05b80490a9e1f4c0fd807503e6181205bc3df0bee04bc3b889130651024e5a58b4d135a2d541d28b4b01c20bdc1828001099608e401e830105f60bc404986190e5a1ca42a285d10d2a1a940248649016e05cc0f98b510a26015448340b789961e140c38293053607e40668227081d024e35a8a0515d229745aa83a50002132c01e830105f60bc417b82970f7e05b40c38177040200c420785370c0a0c8c245402f80aa2d4447e853b00ee08340c9860511921042015c9ad1695003e007856116a1003e5a885d3001e00f41c5830105f6000417b802f012600f4007838b0002132c18082f7087e13ac0cf802b09e9024e265896f0716137c54a819f09ea02843da802b016e024c229402f807a0004265830105ee026404a805501ae11d2015c4b7005e02e2008c01700222d5c27582d0801f00f41c5800109960c0417d82f7060a2d442b08265001e2d442b0838b0002132c17d82f704ea00ac0b080430eba137a007cb570b92271406f800f033613b4009874d0a1a228421b88b70106296c06380c501c6237c072840f054602dc28d40df89960584015c02b01bd09d617b830116a2066c3a682650ac2000417d828316a20d1402b8b4d0ac22d2c1c584b704ea21e2141c4cb11be2d5429b8b510cfe1d7427c42758996127c24d840f0ba61952132cb51072201a212ac4ed16c9093e3268e8d1d3108a60b082b50519089626480a9070a0d6a10ec37b13ae02cc2f541eb848615b20f4c85d0d622bfc29341ab96a2067c4064169814602cc23a415f9aee170a0aecb4b135a2de20acc8dd0891021601080230109053e2f8835082872d8452d8352827f2bf45a541319696113437a412f84b21fc4187412d9492304c523410f96a622042e041098ed204c4418882f0c3e287a038cdc91bbd0146028807108e1037e014840481af0e2c5a884530ac202d4018816b096d01f63058b96806b103420385670815000603e800113da2d4401a810f04f62ad201ac03516a2000403e89ed04f605a451b822c80fb000403e80dd00ca2d2a05dc2330082115203ec035000201f41c08b51007a173417b830105de0e3425f843900aa241c5aa407d80fa00d452184ac80fb0bdc5a8807d171a000417d875d0aba24345598ad916e219e45aa8b39097e14da03ecfb705ee0c045a882ef1d1a35bc10887411ab61f346bb85c31b6e339c0d2846d1b662a44005863d000200d41c680bb000227b401a87e515d61e843548a37148201f43ce879b06b101f62d389b300f902ee6d48697078e14541428ae9157636f430a8aa911d23a64326879f0cb23e2c7b483f9007a3b747ab8b551cf23a0438d81651e0e126c4868ad901ad021625f890680fb23741d740019696000401a807d16a20e345118b5480fb2d5c01e8001017622e41bb807d16a215747468b4d0f86339c6b782110016226c5af8db70c7a02147b48fb907f23b747ab830506020bdc13d8d5b08da2d5473c87410c62151c6d983a70a3e10ac00f8a9109e22bcc66886470aa20be43288f0702260b8428a8ec90f960efc74c865b1d5e019c35c86691dd23bfc370886d1ee219dc4668efb1dca3b4438d8e810182190c4e040bb96a200042ae8e8d169a1f0c6738d6f0422002c44d8b5f1b6e18f405d80851ed23ee45ab83f9006a00f476e8f57060a093c27884ef0aa233443ee8f071b662a445aa83a70a3e2c944d6827b1336007c089813f121e2bcc0c880e90f3639e453589170c8e145432887cb1d323abc32c865b00ce19a476486b91dd23bfc370886d1ee219dc4668efb1dca3b4438d8e810d42030203ecb51000200d418082fb05ee0bc40a180df14ae00145a8855d13d62d541d38b25021204b403e8a6b032101f650e818717d201f414c8897137d04b64f58a57144229ac0c8410988a22884535819081bf2d5c18280e101be10a42158b5481772d5c21c8911135a266a000cb57000210e4297400196aa35bc108800b0176339c0d28b5f1b6e18f45a68ec90002159c4f58f8b010a3da47dc8b5707f22d4401e8edd1eae0c1418082fb05ee39e42e6845f021200f45ab85cd16a200d41c6830105ee0bbc06b41099e0e044c3cd81471d1a02242b284bd003e16e46d4851f08da19cc1f88db10c26245c32382650a2a05ec084412b8e7a120410e867f008208040fd818706dd02ee5ab8035071a00f45c54001860a093c5ab830505f63b240ac80851ed23ee45ab857d0002053c06e8b4d163a3da40a78035071a04ba000cb570afa11447c580851ed23ee41fc8d6f0422002c5a88035071a00f476e8f57060a0c0417d82f716aa39e409580bb002a057422889eb16ae15f401a838d0002))) (q (ReplayFast.packedGroup 6 0x22e475780cf0d722c9429b8ee906663bfc3ae804680c72a1c4778a830ace237c4c688db164a14dc29f83330eba1ec47dc804b0416234c08a86a50e020e3a025c51f16be35bc1088db71b520fc4005863d0c8e19441df89eb16a23d5c236808300fe1a5c37140478dc2277a018c02916aa0c145a8842b001e27ac17d875f1f163b2428f800109960c0417b80dd011a127c5a68ab5085e2a2442385670c6228c429b83330eba3ee4031401d96aa00745a5885d135a1ac4394401d860a0bec0148b5116960004265830105e20bdc00e89d9152e0274041803102ea05ac153837f120e0bb446f8443157d00c600e8a9705e20c045a889d9013a0bdc041803105e20c0400e89d91696061c3dc89ad106500c634c830505f600f4014803113d6286c5a5885d0002132c4d686b1066e22d437f807902da2d34321844313a227242128109029620041b087e311a624e200ec9eb060a0bec014803100ea012c4f5830505f600a40188b4b10ba0c04178800105ee05d407d86ab003a27ac5a88023008e020a00ec2a700ee2d4402b801d02ea18c433f80410ace01ec544874913120c9a03bc175054e012c5a88b4b0002132c0b5837f120e0bb446f842f0f3a1e6c43a40758d3218ac50f8769116a05b2023c76b0dfe011a025c30500522d445aa842a8063114457588a080532d440258b55003e39e40258d5b0f9a06cc005807719d206944358db70c7a11b46d98a910c8e35bc0148b57169a036406a84291f162d5401e80dd1e0e33445a5805f0a3e1d040188fb9140a003c1fc8f691eae00042658edd06020bc417b80751b660b8434b827303d209240a940758a2a1f2c1278e8d00ea3a64757865902ca0c5c048898d159902465a589ad19a2265c46f82b3012a236c46e87b1169626b441984c315fe07a42a28049021a234c08b8699012205b204acb730181020e0418a02812322d40fb407780ee3e2c0258b550a3e00c40148fb9140a003c76480639cf2356c3e681b300163344121886b1b6e18f42368db31522191c5a587c316aa3d5c01e8edd06020bc41828e8d0ca20efc031801f00fe1a5c32d85150f963a6475786b91dd23bfc13c87070dc20a7c7838efb01ba3b946738ed101820c5a03fcef11de61cf45798823000604aa031caff00c6040203bc03100962d5428f8e791ab61f340d9800b00523ee45ab800f07f23da47ab803d1dba0bc427784f1017601a42a88b4b19a2339c09e8f071d1a1f0c121886b1b6e36cc31e8a910c8e19440808697003e145457987cb1d323abc32c865b00ce19a476486b91dd23bfc370886d1ee219dc4668efb1dca3b44060831680eb159c06c80d501e601fa025cb55140a012c46f83a71569012e13d83050002132c0188a970f2a082c502830105f60bc417b8725150e23bc4c688db11a6159c0ad8171164a14dc02580310f622a5c3ca8a0505f60bc4000888113921df4429869510ca215c1ce84030f821242025cb4d00fe242404880771011011e5aa8089156a159c46f802f164a05aa018c02916ae173418082fb00020bdc1778031008e0264025855d171a13c406f837f0915012e000802916ae01e45a6803d006210e47468f071d920c0417b82ef1ade08440058ce7034a2d7c6db863d0eaa17346de8fb91eae132c76e82fb1f162d5473c851f0c8e19441df804b11be24e45a5404b809611842258ef10cb61f7403389a903ce145435c86e71d5d012e265828101422a7c15e403186020bdc177802916ae00f42e6800109960bec047804b02d60d841bf80b5006202542294031807a00a45ab85cd0002132c17b82fb011e0c04177804b02d60dfc24b830508be0d840648479016a00c405c80b700022e042658074816f037c03b85b90ecd01d601a8b5480970c0417b8031140a0bc43188b8d0ace2d5425c8089013900c65aa8d6f00522d5c03c8ce7169a36f43a087951ab621ec44d846d135202dc6b7821100161e5443d8db70c7a1d546de8031113611b44d48515050a23a418082f7007a00a45ab8fb9001e3da47ab800105f63c1c3cd879d1dba2d2c05e8f0705de0284153807502d6012a05ec04b017a104c03a40bd8b9a100c15e40b98aca2d2205bcb4b19a21f0c30b408f8142014415e4079807a08941e4404b971a39e4025407589960dfc22988df10e900c618082f705de00f40148b570b9a0004265807901420e54483807706fe040a014c075121a00a41e2808f16a200c45aa409385de2d4203aca050052159c116827b16a100c6007803d0eba2b6450280290ace14a41168a350002132c18082fb05e20bdc04985a3006205a433f8207040206dc03a84f7099d024e5c08ad90ace08b400084cb06020bec17882f70cfa211c25e840b150e0acc36385f6808706c454040298eba00040148047008600f418082fb05ee00bc31884cb0126164c01887e68127132c58c85d5095900be09d8b50805721644348b6280530004265803d06020bec17b802b01222d540178161119200a43ae840916a20884153803115e2175425640318142164c2d18ab8805f01dc015837f06020bec17b875d017a23f2015c02b0b261754256402b807a0bec015875d130a1f5403b809900d100ae5028b4d006200bc049800105ee132c17d8b51005614d45788b548057003c5028b4d005600c4017809316a20004265830105f60bc417b80b7108e) (q (ReplayFast.packedGroup 6 0x2a41a784c900be2a643b98053015e2d2c42e80f3153200045a6834f0992017c01c8b570fb2179c1438813054607942318938815f011422089390662237c5aa8541058901165a680a9069e173405785bd0cfe064c5ac804504b20cc43ff414591021f645a589870f3a0ae442e8aff135a1ac40f481ad0dde1ca40a2816c829b1f843cd84a0816b1a44199408595fe1ac442e84a1135a2a643cd879d0e52091408f873f166100e65aa87e5169600e405a814d00722d2c2d287950f361e7414c858b010902d60ce80b501710456153807b02d502161d287e515de045424188b904ae00dc014406586fe021201cc03913fe1f945778115066e2d2c03285a504ae0b6c4ff8337121a2d2c12b84831172169447387e5001e2d54577814d022a1e5401b8af085b726dc38984a7028e2cd2169c61f155a2a2201cc14d0fca2d34079805f09920d3c0548b4b000221742dd879b0f3a070c14c858b00722afc46f8b5515320acc029833284df0284232822904de1baa108c36108f60842166cdd3059a3742168c85f152622ca164c85b0fc61a9c0f282db0d3d0b1e2658b870f1106d645681b485872a5c34d40a381460f12039c059063d004e0398012857b0e34035420781be3b42100c1bd03860e7a01ec269007904165a6834f0e6d03fe07f8104839327ac47f4105820a072201ec343007a0c4a0dbc7cd001606dc31e8edd040e191c32883bf0cb6019c334878d1f063dc443686e11dfe3ba440a8a09040207ac66842018676080215cc7e10f36261a138c79b04e10ade24481f885030a044bb42ab914e07ea123ce81048d0a7e19d89fc807310e45a684c1053e02a411185cd0a820e141d984770072114a151cb4d0152150402985bc853f2d34260826d0a921cda0a6c90d0fbd04d65a6809f029a04d2123c1ef048d0a665ab858b0ae90a5e3c0816a841302a42e68b7a8093012409f41c983920dd4104428d91020f42143c1c3037a1282141c38b0992109a140c5090a16025213fcde90002379a13ac5d50802122a139c90d15b909966de83c7064907ee40a879703f509761e389e4845b36a4116406d8a2e3b74772404d80da013203dc23300ae01ea0b1c163036225d206ecb530bfa0372129ce8309ad093e55789328117035412e808a849707042a3869084932164408424783f63a3474a4063922a20d200bc4150976103a00ac017002a0ee40314245835a1092121c0a90de22ebc15c42398aaa17b20c6c18d0d6e35bc0f540dd96a603741a58306812b02545a8421f947a08f410f422d93fa0f1c4f2422b969a339c3e18602844f087c3a04223969a0d3c3fd4221837a1b22108c67f08f211fc4a8420d8b920e2c1f7420783561d52101c1eb043d07d602f81f4840336f41e38dc51249038e19d80e2808f18ec023413d801606ac31e8755027904ee3a78b54805b04ec01641fb9d621ae20fcceb10da507de758865883e723a412741ef91d23a6a0f3c7cb049d07466ee8514836f08446db41b3836636d20d5c1b31b6d002e0d9800a834b1eb4309419b8f5a36ca0c6c2430c0d0606121863481c31524070417b81ee052c2ec41158b9a0452072c1d101c905a648687de817b02f45a8407580ea2d4a0a7c565029d02fe21c80be82cb27fc41240b18baa02c20adc7f3055504be0978b5681932454064401d803a2d5a0a9c2530869011e31e8046827b1a240ef4047808e077a09dc1a50c6901c66de83c700e104be4ff87d682571fdc59a411784960914123847c822b1754547406f969a027c0378134821b06ec0cc822a820716fc29540fb84fe03ea080c35509a21caa07dc51905e903ce5a6805f0405039e047816a813306f4364803d013103365a88561033e03341a7805f044503960c0818d09e216aa071c74116a103860f9867a81bf2124746861c81af157c11c40cd96a2017c2b081aa80f3158403c403b82c200ec32b40bb96a61e5405d40c98fea0e5a063c9c7095d03165a987b10c7102f602f837c817722ac5a940b996ae0cdc60a8782816f000413340b580020262056c8590e4600aa04ecef112f23bca04cc5fd06d1025611181dc81233a34127865116821f2a046c7a51115020e2b381db07aa10145a88409015a19fa03cc4bf03dd01de0d689a080eb06f41884063898a0e1a025c59f076e131402f80ad0741011e1f8868880632d440de82ee805312fc578401d88be2f4419f400f91be063c43c400196aa003c4f5889b16be35bc1088db7003a36a41f8800b0c7a2d445a580291eae00f476e830105f60bc417b83051d9210ac7c58e790c8e000454b82e30d8e11b403f86970a2a1f2c12783bf0cb600c406e8cd1169a339c3e180c1062e3a0476889bd1dca1ae477d8ee91dfe09e414f87071f723edc3ae843505920cca018cb5f1ade08446db8da907e211b434b8515001618f43238f8b07f23da47ab8f0702f63a340258fb90eba1b42000c00f05f60c1401e80290ebe2d545a8842b1cf23e2c5a589ad1d9227ac00e889b0002132c76e830105e20bdc74680311e0e018c0188f071d922d5428f889b16be35bc1088db7003a36a41f8800b0c7a003c17d8305007a00a43af8b51085639e432389eb1d1a19441df8f8b169626b47ab800109963b7418082f105ee211c3ca879d0f3628c4236808300fe21d40d686970cb6237c469851500ce1a943e5893f1d32) (ReplayFast.packedGroup 6 0x3dfc10781d88623083c17c81d8861f032459a430b935a18243f742ff9efe0bfa0dbc669036d0c264808b4d139e26b436f82bb169e1dd4226412591020492183c2b10e8639e20a0c8e7015e050453f88dd0c5907965a88d6f060d03c63ed8671028e076409f81e5040903a65a982bb0ae603a4078879b01890c1e3a08710860b1d5c01b43039cf2203a0ddcee502c61b843338a5f02fe051417e81ba86032d4c2fe81bd04be0c641848436851b0bf409f423789960a3207ec0f701fa08da0afc18102be2d42102cf8504090bfe7c284d8828b3e0c0a242fd9f06081217dcf5d0c5107be74181ee841f3e2c10741479f16051a0a6cf8b02990be67c5862e82b729cc0ad41f783ee056a17bc3bf02b50bd6539865a83f307dc32e413b86762a4206fc0df03f1038e071813a822b1ec408a426f84de2d5a121c2431699089e1138b5083872a6c0e140e3805a038a178c02d1ade180c0718b5113fa1d02045c31901162bb444b42ef936a2a4c2c64127833e1584093422d845a2d2a154c34b05510bb6272842a85d724044d6825500ea0ab44cb806911be0e1a174cb4b135a24043948ae285cb0914171c94f0271091646e89ad11a61a9412242e1921a27cc574884e85b72d5c56f8b030aed0ac66d48b5119a206046b7815f1b6208ac09d422d8c9e1bca095c7f9025500b60168b5081af0d342e780d684072d446b7820280b713bc214854900b504ee116874080b7016c09d42038e82080a0dcc193037109065ab8b0b13da2ba4482839881f733a45a6824101f50abe15782b108d50b661a68b4885af379c2fe827e837306140dc42d586320b5213fcde704fe0da201ec319037a00f216ac001109500864af895b1335006600c8020852b15441af40b98ec602e201fc295007e1baa010c0210d7a2e7c59c42d180b20382167c09702c101ce12a8072859b2cb45a942c98686094436c42c596a601a418540b98f2202e2161c38b11ce103a15cc01900360a92134c31504d1083612a820d02c101d603a8b5285532d3402f842703c62dba138c79d04e10a8e76481a480eb0c6403a42998ede2d4a147c38517110a362d787930a7101ee5a6834b01aa01ea145c1b3001507fe197886303fd05460a88980850f1c443a3426f95c22cda134c31d0f4908ae668822b1695087e6d4873d09020b3410f426195ee05b2127c3c71249092645c806281f714c407d41899ebe0622119c3f902fd07f65ab891913fe07f2117c14b03b10846119822f046a08c410841b794be3e2c0db4243939e255211bc9cf12022592110c5650441089644489d1049d08861a684c6840b3e2c266403185aa00c2100c8d306ae192a0facf8309b107a64fa863683cb3d5c39d41c3935621cc15441bf91a61c620afc74102bd06ee09f81d8805b1d0401641b7828e3e0c13584cd027d05f67ae817c834b09dc77e828a833b3bec28e419b91d619ba0c4c8eb1ee505fe436866e82fb21b47b941639dd63c020adcee90cbd05567748f008017002c31e414d9f6e19d20a5cfb707b1051e7dc8674828b3ee4319413f9f720f62056c9eb015904561e981628027004c5ab410d821a2d42087c9f916a504061108b5281cb09245a940bd84c2039205ac0b5034902e6076815a816b06340cd40b38d3a1242016c02d0b8502964f58a8d155a2a22050c349051902161df865c807317c42e38100800b021400287e5140a2bbc486882d16122d2c42e84830d6226b454c88b50e52109408f815502da1da40848204800b2d5c01c8085000a2f445ab834303aa00042d9408596aa02142158004810b001401c85fb16ae1f9405c407b814a07d2037c34f0485014e57f8a5d0d320b5a022c8b5127900e65a5803916ae1f94250814d13fe1e7457583ae807300145a5804500722d2c00281c110ba1f6408785e7169a0d2405e82370776021201cc005171a07045a5885d127200e40378b4b13d6001442e8a6d00a501be1cf8b2106922d541d38547015e01ba022c8db11ba0112037cb5501261734050834102d60a9c35880b30431014e5a589ad15321ad43968699127501260b0842902fe05f2022ca7f13f6128201cc5cd169a03cc02f84c9069e08940378044800b0124002803916ae17341348a970e4a236c3b58aff05920a3a024c2c3000900c616782a6800b00e45ab80b504d20d0c02985cd169621740a38a99000a24e405f88d30e060792002c053169627ac42e8a99135a1ad435887290d3224ec54687310e6602d41a180311ade3a34068803916ae2d540248d5b19a2063413485cd028e147c73c82d115fe0fe47ab81450e823ee47c58005097e01940508114800b3c1c08984cb13a21c0c050875b0a1e0794153811511a6282c03d80050f3a0d040a5844d1d92169c08481b7031228ec7b440b580722d5c02980b5087207a205ac05303d205140298b4b0d62217409f858515321ccc01c8b570b9a12fc5aa8065016a070c0df81bb04022c8413783490db2045205ac053169627ac42e8a99135a1ac439486b50d3224ec4ec8b5500ca2bfc25f813f0b0a1ccc0a2803916ae173405a8259014219fc08a87fd02ee067205acb4b10ba00e45ab8693016907a65a5885d153226b40a681130e121c0c1cf81e50f3a282a0cec2d90899028605080510dd505160298144815f132c25f819080a72d2c42e80f3000200e45ab8b4d044a)))) (q (q (ReplayFast.packedGroup 6 0x147c73c8e8d001636a46de81930dfa0f1c66881991696089c5698743018606040d98071124a282440a8b5104ae173400c8065047a0b5c13287470c4a058c25484bf029e063c145864703ce023c4d689eb1dba188c43082a100522d2c02185fd0692043c6ad8b511d922d5428f8e791d1a002c6d48dbd03261bf41e38cd103322d343e18ce7044e2b4c3a180c3030206cc03889251412205412b85cd0032019411e82d704ca1d1c31281630516191c0f3808f1dba188c43082a1095212fc0a7818f1ade0a8c073823f02123da43ed810480531b64199802900620a94020856703163da41f388b90222123c25c8ae900c622b2021cec916aa00bc28f8e791d1a002c6d48dbd03261bf41e38cd103322d2c5a6822715a61d0c0618181036601c44928a09102a2d4412b85cd0032019411e82d704ca1d1c3128163097e063c145864703ce023c4d680430a2e273c3f788f911ba236c1508ac302223da41528129032d010e21c800b0b9a1b947648b55005e147c73c8e8d1b5236f40c986fd078e33440cc8b4b044e2b4c3a180c3030206cc0388925141220545a882570032019411e82d704ca1d1c3128163095212fc0c7828b0c8e079c04789ad13d63b7431188610542051c4868169008600bc2e6800b04ae3b245aa851f1cf23a346d48dbd03261bf41e38cd103322d2c5a687c319ce089c5698743018606040d98071124a282440a8b510032019411e82d704ca1d1c31281630516191c0f3808f1dba188c43082a1095205a46ad84bf029e063c21c833d1ade0a8c073823f1de211f420b855508a62c9422c832c80871b641998029054a241c0018567006e0e3445c80ef023a018c34c804314960484469402f96a22d4c1a1825702020c640de8347005e035406c825716a22d2c2e6826d0152132402683bd045100be7648e7919a206040058da9036601c46f48689078e36f45a88b530686064c37e89e5048e2d2c12b81bd02023c1c3a0828b0c8e079c5aa8b4d03320ef41328edd01261d1c36c82f70a3e3b9431180cb02aa2184150819f1ed2049c579802e833f1f6c08241999ade08aa0c9ccd11ade057a0a8c05f074a0d3c12b85cd0412019436c8029091615540a880d082d32d541d28b5113d62d2c54b8315075600a20a3c4bf16a2053c5aa83a50872173412b861b058206dc7b48507033e00441c584ed09ba0c4c2d0409b8336051c0ec8f570135042624080190ac2067c1c584dd05ce11f428881b881973a3476e8e79078e36f44f280cb008b3b744678183043e28b2017c62701cd002e0058b4b02d22d544d68901008a2d341568b5100be0d3c01788df074a107a068c41900821fa2017caff16961ac442e8b550a8a1ca418d87570ee600bc0bb82a713b20862029cb4b0c922cca022c19318062bfc4f5858116961ac442e85450e521bbc0688045089a1cc402986990212190430f419393d616045a586b110ba151439486ef01a21094398805312d6187a022caff008900be5a5802f15fe0f720b4c00b000a2d42078c2a101e10536467813a82972d2c43882ef0ed62a5c4f58225135a2bfc1fa81ed0f5e1b5c3db413b82fe05f4086411b969a1cb433687d080630a9c0c98031057d045e03387210dc204467ab83f902fe297c086c14705fa042e09f81d8820b3d5c1fc820481cf06247ab83f90466039a079cf5707f205fc0be822e81cf0bf417d820e819f1f6c338814d03b2052c1fc82fc8127094c103400b8016070c5a588710d6227ac57f8a970ed6287c54b89eb169626b4463872902360724557811f150e25143c882448107152c5a5402f93d6014a005caff16a600bc5ab80930bfa2d2c358800b05c629c2005cb5316a200bc5ab8093019e002c03d8b55001a0d2c57f85e90be606f45a584c916a2017c4d685cd015208a40cc810d03ba08444888304809b01ec2648b55001a017c0de826d0de2042c07985cd0152088c19c81a10452013404188c10b35002e5a88b53019e27ac1fc8f57005e2d5c04985fd1e0e35bc6688d5b03d6057c0c081ab0e8204ec0058de90d120a140de8b4b1d922d541de8edd1d1a0244141851f1ed239e4504881505ee019c334814703b204fc17e8a5f0dc2007c18c807f0e41033e1fc8f5716a600bc5ab80930bfa3c1c2f485f31ade33446ad81eb02be06040d58b510e8204ec0058de90d120a145a58ec916aa2d3467387c3077a069c76e8e8d0122147c45381fb05ee019c73c8743018603365a88ee50376058c7b486e10ac204440bf8117028e233c0ec809b82fa0a32049c02f16ae2d445a981bd06862a72047c1f9136207da017cb5116a606f45a589ad13fe24343a98251068608b40178093011e24340b489ff169626b45aa83bd11ae265c01b8311164a132c04d85370b3a1644073408f969a017c06680cf012a0664047809b10f1023e486859d0b322d3402f8b551696239c08288e300d100be5a88169068627fc1288b4b135a24343a98aef037a2d542fe848d0926127424c8a6303fa175401b808f005e0a9c0c5422d96a6094418c87b283db2d2c4d6822d03d908be0a682fd045d0c5e5ab89ff161215da0dbcf5707f206da188cb551696237c1d28878840b1cec7bf8671040a0c4218ac7950bbd0bbe57d82ee821f2d4c3ca810e8143067c1a480a108020a92189c7a508b50be65a983db07ae2b54210420f85f2) (q (ReplayFast.packedGroup 6 0x110421f80bf11ce0b0c3e382c7054a01740138681044216c41668469010d022654b8f6913d62d545a581570996239c089890f0ec602cc38740878b721e92031c5c9087212fc0ab4039809a2a5c4f5800701721afc0158f690b920e2c5a88b4d16aa2d2c01c88e708720154152404d800e25bc5a8802b1ed20134031856116aa2c945798cd10302002c6d481b319ce2d2c5a687c3005a0fc41458d5b016a093c14280911d1a147c7838edd07f23d5c7648b7f00ce39e450488150e421b8409d88cf1dca030c060874280df3c1c76e8b4b169a1f0c673800b07f2334476480c30e8e3b9431180690c4e066c0c4810c80d33b7446781830e7a1204311823d050d018e5a58b4d009a001c5868057861e2ba448687f30ec101360158f690b922d5421c838b097e2e0c4838b50808b2d345a589ad0f5e001c07e8b5116a617f40b6824306920a62021cb57169a001c3658b4b110216040978abb0fe20ed448f891d15be09c4056832880832d444d381bd0f8a0d242b7872f05a60ffa015c02b000e25bc5a58b4d077a001c074809916a100e60038b4b01720c3a018cb4b19a2356c0058ce7169a1f0c060803080573b746688181001636a40d98ce716962d343e1802d07e227ac0038039024a37a434482b10516077c0f98ec91d1a0aac17b80411e0e00ac5aa851f1cf21d0c0618ee502c61b84150811080832d2c4f58007169a00e40928b51005600bc01dc00b16963a345a68ec91dba33440c08da90366339c3e1802d07e20a2c6f4868903be0ac40f982ab16fe1c847468ec916aa147c7ab8279022223e477280c30e8639e201ccb4b169a00ac7648b550a3e3b746688181001636a40d98ce70f8600b41f8828b1ab602d474680391d9200ac7468cd116962d343e18ce7001636a46ad80b516aa147c76e8181036600b41f8828b16a2030438f802f03a20a1404882ab16fe1c8401d8ce716962d343e18cd1001603043a18e788077030c77288f90542044201ccf071cf2191c32880c10e3e1d0c0e880c305563b9417b81630dc20a84088403780060af2018c1e502cd00be25f800713d62d547788ef30e7a20845798983054e0a9448380f500ae0e343de806a8057001c4868ae902ca2d2c586876106d621e40808b508053095c1a784c90b9a2bc2007cb5702562aca004cf570275001e5a88b4b00122d5c2568ab30baa096400380b10a5a00a40078030800f39e46688181001636a40d980710516191c1e38dbd00122d5c0c986fd124a079c5a88ab304b2221c25685d500323b74574890d062e27ac1378b4b135a3b245aa8b4d19ce06643e18227001e3a34569851f048e1d0c17b80c31dca058c017870502561fdc3fc816900ca2d3c4698d5b047a2724052839b00561d6c6b7800710fa174426a80ff0e8e15a431180ab10c21bac15080f30596100c0ce81a5164a201c6f3823904fd00be7648b55169600245ab851f1cf23a340058da91b7a064c37e83c719a206641138ad30e86030c0c081b300e2249412388871dba3b940b1828b0c8e079c17b890d11ce003c5a88ab304b212b42ea801916a637a41648a3d054a1d1c7b4862310c20a8406780451e0e0402014cb5104b22d641f28019121a2d2c5aa8b5311ce0c4402f82a7081a0e140348074801300245a8800b04ae285c104826d0b9a2d54017851f1d920f1c66881811b5206cc0388dbd03261bf44928e791d1a282440a828b0c8e079c5a589ad13d600a4783803111be0c4419c8ab5127235bc6ad820303d62b4c3a180c3083e01bc7b484c9015217341a782571d923b7417b8497065a0ff425881bd1bce032c77281630dc203c2018cb5516a2232c1a786d9054e132402f89eb11160acc3de85550aca085c245808904260342014c03909520542004cec916aa00bc28f8e791d1a002c6d48dbd03261bf41e38cd103322d2c5a6822715a61d0c0618181036601c44928a09102a00a41de8edd1dca058c145864703ce023c78386e105420fe40048ec916962d3401483bd1dba06645a88741001636a41a18de70692043c6ad8dbd03261bf47838b550a3e032c73c8e8d078e33443e18ce7044e2b4c3a180c3030206cc03889251412205477281630516191c0f3808f0dc20a846b781a901cd00260048b5116960ef4783800106d217a42f9803116a200041b48b5504ae173400c86d9054e2d2c1de89ad13d62434574870502560a7400785990b3a239c13989c9100a2bc40a9803716120db201bc03b006e1acc04340319dba0fe47ab80cc8013379c065803116960ef42e68257135a2d444f58b55121a2ba443c812b00120a7400782f911ce237446d827301ca27245788b010c3e159c01b82490c4100c67ab813a8053002c5a882570b9a00640178b5500ca08f425f818f1d92147c73c8e8d1b5236f40c986fd078e33440cc8b4b169a089c5698743018606040d98071124a282440a828b0c8e079c04789ad05ae09943a3862502c600a428b87ef11f2237446d82a1158600c40508f69022100c67648b55005e147c73c8e8d001636a46de81930dfa0f1c668819916962d343e18ce7044e2b4c3a180c316a2095c2e6801900ca08f416b82650e8e1894014851707f206040d98071124a282440a81630516191c0f3808f11f20a844d687ef11b62374561809b033a010c2fe810f1ab635bc13b4029808612347648b55005e) (ReplayFast.packedGroup 6 0x16ca004cb4d0012000c5aa8b4b074a0ef2004c00d1dba33440c0800b1b5206cc5a58b4d0f86339c01683f1000e089400188df13d60fe41458b551d923a3428f83a51e0e004409280a5157e034c5a88d6f01820bc46ad8e79121606c432387431506093c32880c315260aac77282f702c61b8415080171dba3b940b186e10542007c0de86c715e6002200bcde706ba079442c850f00dd00467468ec916a637a418c8b51037a2d5428f8cd116962d343e18ce7005a06040058da90366011c32883f10d12000c1d28f07135a003476e88df13d60fe40cc80d3132e038c4858307114e0aac38c81f70186007c77281630dc23d5c03f82a1029900264678008801b0c44001c00312de001a001c00d16a2004c001400d9d92002c00188f5038a001c4f583f919a206046d481b316aa2d2c5a68ce70f8600b41f8851f16a200343ae81250332356c00f829f1bce03a412789e5008e3b7474680911ade0794155803105ee030c7728163002e0a8400d8ec916aa000c28f8b4b001627ac0038b4d001a04945a8801f1bce3a3401880c311ea334467387c3005a36a40e28199053e27940c081b307e2093c15580e91dba3b940b1804701220bdc6ad81e5002e0a843ae80111ed2044200dcf0700d2008a00bcec910c2188c3a340119696001c5a68b55000627ac092801f01d210e425f8881003605dc1c585c900f20044229876d08d60184226841b0156295c0bd8563117628fc4c7899107d61e2a006cb51169a000c0bb8b5516962d4c00f800d008a0ef2006cedd19a2339c5a58b4d0f8600b40c0800b1b5206cc6f4804707e21a245a88b5500062d4c00f82b103e63b2474682ab05ee147c0bb83f90042005c390802b000605dc5a68b5116aa2d4c00f8017004200347b4803a80573c1c18386e101860a8477288cf00473d5c09d401796960b7454b8007044a3bc4779809d08ce04644be861901f221bc1e1870e801b12fc5a985fd16aa15841c580d7002e0032010cb4b135a1ebc54b800713d6243405c80c90e1e06fc46980eb0bb6148438a816d144e18643d487ba8027008c00d8257069e17340548b66802310e425f838b0b9201e423580610291003621c8b530bfa097c30d85c90022172c0ca8437002613f42a8830d0c2209f4144823a800700ac00389eb1696000c54b80bb001a1e54105872511de06b446d81db118a1ec4000878f099204ca006c02b00062d44017805f1696001c05d8b55001a0a0c26483bd056601ec010834b01b2074c0198b3a805f00ac0018b5100be2d5426482b3050600345a5800701760d2c4f5802f0f321e4443a811311a6091453a815d023e1c2c09a82a702d600dc229402f8016000c6b78cd100562d44006804d16aa0a0c7b4851f030236a40d9815f07e237a4344804701223a347838edd152e3b244f581231cf22c945048af3102a0bd439086e10542044200ac29f04b90036003896f1696000c05d825f16a200ac4f58b5501ba13040d181cf03a6076c5c487bd070a03841534003969626b4003802b13d62d540068b51005e2c5415d8901055a06d40018b55001600ac003896f16a200345a5802f135a0ab400a8f690a3e3b247468e7919a206046d481b31ab606341f884e31bce1a2450488150a2e1d046b781eb053e09743a180c30e8a0a2c3238651010a03a402f875d056601043a3862500c5000e1f48431018e04e43ba877b0fda2734021833504c2000c039835d12c6230c55e40739202017c000834b026e078c153816b046e028c22940438056017c5aa82b900860004154404384ce0d2414040419ade33a46ad8da903ca03ec14b401580b200540398263008100be5a88741001a001c005875d16aa147c66881811b5206cc6ad818d07e23b241458edd00863da40178f071cf2191c746865100ea2d5428f8cd10302002c6d481b31ab606341f8828b13d600340178e790c8e3a343288b511e0e010c7b48edd0e82001c3ae8ec9063206f46b781eb053e093c504881505ee3d5c03f811680eb379c3448d6f141207ac40a829f04ba0bdc4078038805f3b740158b51001a010c005800712de138c0178cd1030236a40d98d5b031a0fc46f386890e8235bc0f5829f04ba3b2474682ab0e42011c0f98b7f16aa3da43ae851f1eae09e408888f91dca030c3a18e7880c723e41508110808700ac1418b54801b2d540158b4b000e25bc5a9825f001a010c5a8807501aa018c175802080c7010c015800b16a60c64003896f16a2013412f807501aa06f43a08f0719a206046d481b31ab606341f88de90d12011c5aa8ec913d63b74031802b099206f45aa800d000e25bc106856104aa0e2434085c9087e087404f807c80c73da474680911eae01fc5bf80671ade04440f586e1053e1c8412e82aa80432d2c4d6841f11ba0ab44478007162a2d5401082e501da05cc38e828f02c101360038b4b161a2434574876106d621e2021cb53000e25bc01584e316a1010602c8255002a0b3c15240399dba3b9401c81630cc500e676e8f57037500ae5a6800700721b2c58a89eb169600ac5ab804316a60c6411289cf167a246412c836b0f4e0b6c4d0804111ed00ae01c8b4d169600ac7b4800713d60ef407e8309009a0c045a8404d95d20c2a01cc00712de2d540158f6916a2158402685c900c600e40058b4b000e02ec12f89eb169a04941c580891222))) (q (q (ReplayFast.packedGroup 6 0x2d4c0018b57169a2d2c5748b5500020e9c4ff81c10aba2c942a389ad121a2acc00784ad15b20964032827500320d2433f816b0bc205dc0c2858503fe155c0988a6d14b9001e000855d16aa0e9c0018b5716960d0c128890d000b2b6440c40038002000c2fd8b5316a209ec7ab8b5116aa0004001855d0bf62d4c00281c1049617942f7800714460dfc264805f00260f540b580270421001e00080030bf62d4c5a880051b5233446ad818d0e82379c5a5816f002a001c5aa8b4d02821f0c673851f030206cc02383f10d12024474683f90bf23c1c0408edd1d920aac17b80671ade07940b380c31dca058c370817f001600040018bd116a2054c2e6855d16aa0e9c0e0838b03e2017415a8157055e144a005cf6914be05140ec813f03ea3dfc39d8068800f000400185fb16a62d4413d8f570002000c2fd8de719a206045a98b51000a36a40d980710d120f1c6de8d5b031a1bf44f28203147a07bc6b7828b050a07cc0e0874116aa151c0408ec907f217e478385e50bde2f4476e8b4b0a3e0e9c2ae881505ee3a34014806702ce2d3467380c30f863b940f081630c461b840c1817f02fa05140ec813f03ea3dfc39d82fb1ed2189c27a80070a2219ca004c00116aa0704215884d0f45000e12b8009000600045aa83a70992002c5a882831446157441b827b071a0e141bf8b25082a105c5a982c503aa0d2c16c80bd09e20b34478866502d60c74134847b05be11742db814311422c34096400b800200240e58b5516a2288c0e089eb08560e34005800109e22d2c5aa83a70f3a1e6c53f80db10ea05c402d400b9dba33446ad818d030206ac000800903962d440028da916aa288c1c2842b09e215fc6f3804707e21a240488ec91d1a1d046b781eb002a0aac17b837f05063da44f5824b0382000c3ae85470a3e0fe47ab88b1087601fc0b5872104f219a41688f070dc2297c0a2826b027e07d47bf873b119e3b9406187431cf10026004800316a200045a58b4d135a1ebc5aa83a70aba02ec0ea89eb001a13c4272800b0022072434c8451070610e448882b5133601741b8829114ee265a006c001169602ec0ea827b059a0b744d687af06ce157416c8b55074e08944f58a970ebe14f40e48a5d0a86186404180f910de003445085b7088e1e940bc888b073a01842488a2102b21d8c49689350e2d004600084f109de2d2c16e8b4d02960d9c4d6822513d62a5c05d80f70c32020c07c832f10de0d7c34a8551002227241ce8491030e1d8c149820108a22c7a008cb4b135a2d341b380f701062a5c08d899b035a24b449789f08017000427884ef152e2d2c274800b052a1862006cb55000215745a580bb03aa0e9c29e854304f60b344d682d90172243410088d3127226840eb81030f4a1e1a004c00316a2003400084f116962d345aa80091102041c0088939056a234c53f805d0fda02dc0e6401180062d440068b4b169a0024002810716aa00042948535002228142a3824b002e299453c8a77116202bc21d853702d617340ba8001169600740288b8508a20a6c0c381e90922045434c86490cda06ba00bc0090b9a2d2c0018b4d020e2d44002800d000214a429a8225002213945028b550a8e092c00e84510036132c4e48537002e2d344e484cb1696041c112800101b629b40d8838d06e20fdc457846b00c22884055887f0739005e458843b02d605d40288055170a0e3414d829100d6061c4b18053002d006e0018b51001a0044000801d0b72114430d8b4b169a041c44085290a6a139450281c116aa151c00f8b4b169a26b4083801b16aa12fc0328b4b169a22040278107000a00045aa8547049610ec0b5805100aa2e141c6829b00d6061c08d8016803f06440898a7f11b623745358775022a031452e844f030e0b640308ac50119006e19783191162118c3ce879b00ed005e08a890b11b61482004cb51000200245a94011969a00043ae8433001500365a8800108562d52005cb4b161a015a001c00100062d445aa83a70aba00a2001c00b16a62d44000827b169633445a687c319ce00b40c0800b1bce04f40d587550d120f1c6de8b5316a200146d486fd13ca07cc1fc8f571dba00045aa8d5b0e8205bc13281ef001a3b2428f842b05da20547b482f7002200040e08b550a8e12a400140119e0e019c746866902ce030c77281630dc2297c0a2826b027e07d47bf873b019500365a58b55000224341d381c10a8e092c2e680190aba10ac473853709de168c196867f02d6029c01286870091002e5a8800100130d0c16a84da800f19cc23e81851589000e0008b55049612fc21c814f0b9a095c108832d014e21342f04001800225bc00340018002000c46f8b55169624041d28abe800300240018007001633440c08da903662d545a58ec900022d4c6f380bb0eba356c0c98b511ade0fc4023874103d61a2400a81f30a3e0e941d483a31e0e083473c8e8d1ed228243a182470186023c01c4001801600245a881bd06962d5400183a9074600042f985e91d1a08347b4805f09922f0c28f84e3169601343a0825f135a237c4f58cd1030236a40d9828b0326034c49c899707e2242c38c8d5b1ade07ac14f824f050a024400681b1081600d42b3837f065619fc11a82310116027c23d857b08e100362718f070e823b2476e8de9002a229c155815b00720c0a000c25b0002) (ReplayFast.packedGroup 4 0x1400082ed16a900165a88b53000a00045aa83ad0096131413d842b038220dc27784f100b2098c2a48161063e093404b867f079d00160018b53001e00045aa800513460b8412c827b0856092c2c4859300ca0064003400596962d3400180e90009001e0b58403007e0022002cde719a206040078da903662d2c5a687c319ce00b41f886891d1a2d4c000827b1ab605bc07188a71eae1d0402380911ed20fe46de826502ce00340478ec90016001413c86691d92003c1e38f5716aa147c7468b4b169a1f0c67380030a2e3da46f38da919a239e43a3862511f2297c003819d1ade09da007c00f000200445a985fb16aa000c5a8842b038e13bc27883ca80232d2c42e8a99000624044d686b116aa00042a383a715fe2d6c5a882e9043205dc32182a7002208542b9401180062d2c5a6834f055a224a007c1fd000500360b382b71682037a003cf5707f2001a005c16701262d0406140078e76051417f810a800b1d1403681628007000c003821b16a20014001834f156609640054007800e2d440028b5306960944005400780062d5c58684ac800b0014003800104f62d42005c0010aba2d541d38b2500062d5c5a5890d095a239c29b8274800b000c4b7800116a215745a98b55074e000c5ab8b4b068609444868004800f000c4b78b51000e)) (q (ReplayFast.packedGroup 2 0x2d440008007000600245a5855d00be240417989ad055a285453b800b0006068428588c080170d3c04a4009800a000c5a683bd1695001e002800312022afc5a54005800609045a88007000217e4002800b09de13c42a88008801700042fc8b550855002600183630079001e00085f9000a07545a8400596a2) (ReplayFast.packedGroup 0 0xb55000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a0082050000000400004000000000000100090800000a0200010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a0082050000000400004000000000000100090800000a0200010000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a0082050000000400004000000000000100090800000a0200010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 45, 53, 55, 79, 84, 87, 100, 154, 174, 204, 206, 213, 219, 229, 231, 235, 250] 0x40008a0082050000000400004000000000000100090800000a0200010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j15.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)
