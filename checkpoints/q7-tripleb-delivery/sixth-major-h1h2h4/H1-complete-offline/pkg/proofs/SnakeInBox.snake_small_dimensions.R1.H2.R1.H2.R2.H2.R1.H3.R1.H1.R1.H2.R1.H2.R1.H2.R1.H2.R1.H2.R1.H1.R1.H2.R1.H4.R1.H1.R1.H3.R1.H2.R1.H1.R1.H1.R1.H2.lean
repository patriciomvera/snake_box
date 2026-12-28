import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x15222414809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d239c638a7)) (.fork (leaf 0x14622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x121812)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee39c6b8c7)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xe5dc4250)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x10616d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da394668ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdb5af24a)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023846e8d9)) (.fork (leaf 0x104177) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xbd5732e4)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b62744d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12c8a8)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61b43584b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e891) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c728c9)) (.fork (leaf 0x19623c45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x123896)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1d439855) (leaf 0x11e635270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb4561234)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12a824)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c6589b)) (.fork (leaf 0xea1cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722a452889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e638c69873)) (.fork (leaf 0x16224446889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe05b924c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea394718a5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc4d82302)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x72064)) (.fork (leaf 0x17a2744a81d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfb5ef25c)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21c434867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844f89d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de39c53867)) (.fork (leaf 0x15226444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x122894)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe7dc838e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c64859)) (.fork (leaf 0x1021c428831) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023c4688b1)) (.fork (leaf 0x11018f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdd5b3364)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12964b276))) (.fork (.fork (leaf 0x103145) (leaf 0xc157b2f4)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf75e725a)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be35c63897)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1662ac51883) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x141852))) (.fork (.fork (leaf 0xe214427811) (leaf 0x124898)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc33837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb8569236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22844c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12b826)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f637c6d85b)) (.fork (leaf 0xee1cc31833) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c5b8a7)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a625449883) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe35bf24e)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021f43683d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x12f8ae)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de39c71867)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xce595242)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c6b8d3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe6dc638a)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c436869) (leaf 0x10d613424))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdc5b1360)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e43b839) (leaf 0x13b846))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xbf57723a)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b627c4d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf55e3258)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61ac2582b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0dc17827)) (.fork (leaf 0x15629451883) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c54869)) (.fork (leaf 0x15a2444688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd5da4246)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d42a835) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb6565234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722644b889) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xeddd4254)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61dc39853) (leaf 0x13583a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12789e)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021f43d86d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x104147) (leaf 0xc6d8623e)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfc5f13e0)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x131832))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd1d9c336)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb255d2b8)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe9dcc252)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622a453889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x143856))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdf5b724c)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5702e)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21b43582d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1722dc1c837)) (.fork (leaf 0x15a2a4528a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x102151) (leaf 0xd95ab248)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba56d236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10615d) (leaf 0xf15db256)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f636c6985b)) (.fork (leaf 0x1e61dc39833) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63cc5d8b3)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2644a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe45c124e)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd212422809) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4781f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xff5f725e)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c69853)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1308b0))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d239c53867)) (.fork (leaf 0x14624c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xcd593242)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1b235c6a8d3)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe65c5388)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x10c16d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da3945686d)) (.fork (leaf 0x13e2444788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x202384688a1)) (.fork (leaf 0x108177) (leaf 0x126e46274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11d80a)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762744d81b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf45e1258)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0d416825)) (.fork (leaf 0x14227448821) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1962ac45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd4da2246)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3546689d)) (.fork (leaf 0xea1cc2a835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb5563234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13225c4a889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xecdd2254)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63746d85b)) (.fork (leaf 0x1e61d439853) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722c454889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e634c59873)) (.fork (leaf 0x16228448889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x104a07) (leaf 0x13d84a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x11f88e)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7506a)) (.fork (leaf 0x17a2744681d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfbdf025c)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b23544a855)) (.fork (leaf 0xf21a433829) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce31c53867)) (.fork (leaf 0x1922a444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd159b244)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x10b13d) (leaf 0xb155b2b4)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1298a2)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b859)) (.fork (leaf 0xf61dc3a873) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3d479873)) (.fork (leaf 0x11518f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12689c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e639471863)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x109145) (leaf 0x11e88c)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xf85e925a)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1c62cc51883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239464869)) (.fork (leaf 0x19a2744888d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb956b236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13e2744d893) (leaf 0x149862))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf05d9256)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f636c698cb)) (.fork (leaf 0xee1cc29833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1722dc5a8b3)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe3dc024e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc3d85f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x120890)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xfedf625e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xe21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e899) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ce38c63867)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcf597242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744a815) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe75c738c)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646b899)) (.fork (leaf 0x1021c436831) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023f44087d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1161ef)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x101153) (leaf 0xdcdb2362)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e434859) (leaf 0x128649276))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc05792f0)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12d82a)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee3646b897)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2744688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd65a5348)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf21dc39867) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11b806)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xee5d53a8)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be36c6589b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da394568a5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13625449883) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe2dbe24e)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021f43a86d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc758730c)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfcdf23e2)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac3184b) (leaf 0x105603262))) (.fork (.fork (leaf 0x720d412815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19623445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb355f2bc)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xeadce252)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61d439833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d22a453889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1a224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdfdb824c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc3d802fe)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x6704e)) (.fork (leaf 0x17a2844e895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x10218428821) (leaf 0x12e8ac)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x133836))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744680d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12581a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x116a2b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x125643274))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xbc5712e0)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b62744d893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf25dd256)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f636c6585b)) (.fork (leaf 0xf61cc31833) (leaf 0x13683c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da394668c5)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x128820)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x2022043f871) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12222408809)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xffdf825e)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x130830))) (.fork (.fork (leaf 0x107131) (leaf 0x19222424809)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1d239c63867)) (.fork (leaf 0x18622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x121892)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba36c668cb)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa25449815) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe65c5250)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10a16d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3946686d)) (.fork (leaf 0x10f18d) (leaf 0x142854))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023846e8a1)) (.fork (leaf 0x106a0b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbdd742e6)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf3de0258)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61b43582b) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844e891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x19626c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd45a1246)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1d439835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12a8a4)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61d439863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e638c59873)) (.fork (leaf 0x1a224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b9370)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x102a03) (leaf 0x12de54278))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11f80e)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x73066)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfb5ef3dc)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21a433849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1541a815)) (.fork (leaf 0x1c22844f89d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee39c53867)) (.fork (leaf 0x19226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xd0d9a244)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10813d) (leaf 0xb0d5a2b2)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x129822)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23646b899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x134838))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11318f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12681c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x105145) (leaf 0x11e80c)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x87)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x720dc1a833)) (.fork (leaf 0x1c62ac51883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2744888d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb8d6a236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x12b8a6)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17a2ec568ab)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a625c49883) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe35bf37c)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x120810)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xfe5f525e)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ee39c71867)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xced96242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe75c7250)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c436851) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b452825) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x114a27)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xbfd782ee)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17627c4d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf5de4258)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be3646b897)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xee19c1b827)) (.fork (leaf 0x16629451883) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2444688b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd5da4346)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb6d66234)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b22644b889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xee5d5254)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xf61dc39833) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x12e25449883) (leaf 0x146685508))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021f43d83d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x107147) (leaf 0xc758723e)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfcdf225c)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822844e899) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15623445883) (leaf 0x140850))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd259d338)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb2d5e2ba)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xea5cd252)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf61d439853) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722a453889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdf5b736c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc357f2fc)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5b036)) (.fork (leaf 0x17a2744d81d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12e82c)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x20230440841)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x104151) (leaf 0xd9dac248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1dc33837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbbd702de)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762744d893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x10c15d) (leaf 0xf1ddc256)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61cc31853) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba354668c5)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe45c1380)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcad8e240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x18620c21803)) (.fork (leaf 0x1be2844f81f) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xff5f73ec)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 14 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e27c4781f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de39c718a7)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xcdd94242)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba36c6a8d3)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe6dc6250)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108a0f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdc5b124a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e43b859) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11d88a)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc778bf)) (.fork (leaf 0x17627c4d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf4de2258)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c69897)) (.fork (leaf 0xd618c2582b) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x15a29416825)) (.fork (leaf 0x14e29451883) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c64869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd55a3246)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb5d64234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422644b889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xed5d3254)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61d439833) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba372)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021f43d875) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x101147) (leaf 0xc658523e)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfbdf03de)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21e434867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x720d419825) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f891) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd1d9c244)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb1d5c2b6)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe95cb252)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1d439863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1422744c895)) (.fork (leaf 0x15229c52889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdedb624c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13c848))) (.fork (.fork (leaf 0x10c145) (leaf 0xc2d7e23c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x5602c)) (.fork (leaf 0x1422744d895) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xf8dea25a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xee1cc1b833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44888d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be36c6b85f)) (.fork (leaf 0xee1cc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb9d6c236)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x10315d) (leaf 0xf0dda256)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61dc39853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe3dc037e)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x12620c09803)) (.fork (leaf 0x17e2844f88f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfedf63ea)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235462895)) (.fork (leaf 0xe21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1660d419823) (leaf 0xba1540e815)) (.fork (leaf 0x14227c4e891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x19224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x122814)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe7dc8250)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646b859)) (.fork (leaf 0x1021c434851) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023c4748d1)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdd5b324a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1021e42c839) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x102145) (leaf 0xc0d7a2f2)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x85)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c629c51883) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2744688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x124818)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc39837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb7d68236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b22644a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xeedd63aa)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be36c6585b)) (.fork (leaf 0xee1cc31853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3945a8a5)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16625449883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021f43685d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc7d8830e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x12f82e)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1ac3182b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15623c45883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x123816)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21d439835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11a804)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xeb5cf252)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622a452889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224446889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xdfdb836e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea394718c5)) (.fork (leaf 0x1f61ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc4581300)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x6a054)) (.fork (leaf 0x17a2744a88d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfadee25c)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x10216d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12589a)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846f8d1)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x125643484))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbcd722e2)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x110a1f)) (.fork (leaf 0x1762744d88b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12c828)) (leaf 0x1ba344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61ec39863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3946a8c5)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1288a0)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x12622c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcbd9031e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1322240c809)) (.fork (leaf 0x13e25c4781f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xffdf83ee)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e8441a42fd907a2a0441d42fb83b2276217cc5ef13a90bde45788b313e50bd64d289da85df211417742f3913222444f942f1868e0d2410a42db85b6207c177c84904390bb62f989d485cb047c090821a85b7277c40d81fd103d0b361a2834304290b2e72d8e6a84bb097465a42c184ba32ca15fc25d19610af612e8cae85770974656423d847a2f2a15cc23d17910ade11e8bc6856b08f45e242b3847a2f0a120c24117790ac61208bba855f09045dc42ad84822eda155c241176909161228b9e855309145ce42a7848a2e6a152c24517310a761228b968537002c5c7429784aa2ce214ac255166d0a4e12a8b3485230954599428f848e2c5a126c24d160d09fe1268b04849f093c57c4257849e2bda121cae904ae090c56d427984ae2b5a13ac9d30a9d09c64e9854c84df274c2a5426d93a61522135c9cf0a8109a64e882e484cf27341664159939a056201ec9cd0079099630b861913e5098e4f08795124223ba130c79512421eda12fccc90f4a332a12ecca9000232aa12dc6ff0e021c0c382821d0fc61f9c4f9425183aa2762125c08700f909265878b11012f163404b89de848b2e4c1168b9484832ec45d9817593b205d44ed865513c508fe5d08a27174508f65df8231178103f65bf8b7d16a628845aa40f381e62da2005c00b16f22da411d800b04a609545bc80fd16522ce45a5800b04aa091c5bc80fd16f62d845b18b5316aa2d1c59b825b164d08ee59e8a1f167d03f65b48b1f142e2c82005c25d01fa095459d8253165a094458e824d161a08fc11e8241048a092411d800b1cd2399c54e400b80162aaa11dc23b157109261248ac2848b0914568424184822b8211ec23d15e108fe1258afe81fb09541298247049a093c5a78b51167a2cfc59c8b2916562c7c58c8b0715f203f4121823f15b22b6c56a8ac902722b1a07ecae901fa2b8a12ec25504a6091c5b28b6716a62d5412c8b4b16722cac12dcb17161e2844588425996aa2d4c59e8a1d167d095e12b8ac5043e2b1a12bc23f15910956597822f1661094e12382511635091e1298255048e090c11f8aeb15da2b9456c8adb15aa2b240998ac684ab093c57d4253849a2c22128c251049e092c57e4251849a2c2a127caf300062bd2126cb0104422c0a125c23d048e2bba11ec241047a2b7a120c24504822b3a122c249048a2b02124c2490496399c7328a9a8497002c554424984762ada123c23d04862b7211ec241047a2b32120c24504822afa122c245048e39947318a98848f002c553424584762ad2121c23d047e2b2a11ec241047a2af2120c2410486398c7308a968487002c552424184762aca11fc23d157608fc1208e5f1cba2a4a120c00b154108fe11d8aae847b08f411f8e611cbe2a5211fc00b154508f6558823b93a22ab2005c9cd153d00260048a4f001508e60048a4d001508de0048a4b001508d60048a49001508ce0048a430015001e0048a3b001500160028a03000d08c60028a01000d08be00289ff000d000e00289fd000d000600089fb000508b600089f90005088600089f70005087e00089f5000508764e989cf13dd086e4e889cd13d908664e789d313d508564e689d113d1084e4e2800a841f26ac005420b9352002a104c9a70015081e4a8800a840b253c00542039182002a100c7b5000d07fe3d9800683fb1ebc00341e18f5a001a0efc7ab000d074e3d4800683a31e9c00341cf8f0a000a0e6c7830005070e3c0800283731dd400541b58cd2001a0d8c667000d06b633280068353198c00341a58cc2001a0d1c65f000d063632e80068317196c00341898cb2001a0c3c657000d061631a8002830718bc00141818c5a000a0bfc62b000505f62d9800682f716bc00341798b5a001a0bbc5ab000d05ce2d4800682e3169c003416f8ae2000a0b5c56f000505a62b5800282cb15a400341638ace001a0aec565000d056e2b1800682a71584003414d8abe001a0a4c55d000d051e2ad8006828b156400341438aae001a0a0c521000504fe28f8002827b1474001413b8a36000a09cc519000504ce28b80028253001c28a8004823b001c2898004821b001c2888004820b001c287800481f7001c286800481ef001c285800481eb000c281800081bf000c280800081bb000c27f800081b7002427e800a81b313e400440d789e2002206ac4ef0011034e276800881a3132400440cf898e0022063c44b001103161eb800881770f4c00440b985fa001205bc2fb000902d617b800481670bd400240b185e20012057c2ef000902b6176800481570ae400040a9856a0002053c2b30001029615780008147062400240a1830a001204fc183000902760bf8004813705f4002409582f60012041c145000101ee09d800080f304e400040778172001203ac0b5000901ce059800480e302bc002406f81560012035c0a9000901a6053800480cf01ec000406580ee0002031c07500010186038800080bf01ac002405d80d2001202dc067000901360328004808f018c002403f80c20012016c05d000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8b40a5436786ce277a1b4c36913bd0db61b689de88db08c4335446b844201f2071c0e313a903b607689d481cb03944ea40e781ce2752075c0eb13a900be10f802e83b7076c4ec44098812278a202c40513c5075e0eb89d88397072c4eb406d800601b2219c43313c910c621889e4885f10bc4f24469845a18da18ec31d13b910d621a89e488cf23bc4f0446591e22782231c68b13ad117e34289d688bb1a344eb445b8d0e275a22cc8f313c10c8e19189dc86370c6c4ee444f91d22782153c49113cd0a4e11085748013002427d424f95061f5201dc03b0a7e275a11dc2a704762e1c5bf8b7d052608ec5c380fd16fa2dfc5c4861516d22db45ac824f167a171459f4293824e275211dc44f05262da411d845b089e11641278b5b16820a4420a824904fe095c224827915a6281c56a445b889e27545aa8b5908b2093a11dcb5316b208ec1274459967a030c59f40279ada009c6b7445786060c2410a44558196032410a445393ca10cc4de444988922b9a149c29316e10fd61fa8e2e88a30fd4716444f85262dca124c2491625105620a8b22889b277c3cc88a71035112e629870718a90e0e6b6884b1add0c86629870918a90c66647825319190a8637889da853727540728a1901c501e603d807904a107760ee89d8852b094c4ec805704a10a3e0b689d884b3211c42189f284ab14c43e8425385422762123c38313cd09160a681630f9d09061bc884b13bd08fe19089dc847b087c293415782ae0c644eb40f393b6194438086f481e31fe43fa8218819b346c19a8d1c801708fc225823d048209345d78245052a0a3c005824704a609545c78b7d17222cf412c80f1167e2cf45bf8b7d161e2c4406685d713a903c658b8b2b01e62cf45be80f1163d03ce59c8b27166e2d345b080f316e90a3e1478b47053603f45ae4295853603f414a8b6116ee002c5c8444b83362f6211fcbed17d6112c5ed823f17b9112e1268bab05620ae4154c19b17ad0936154844b05262ddc126829516c5112e5c6829316e22da45c58b7f14462df2149c24d16be2d7412c824f84862d0a126c243051e2d22121c29308961134126824f0892090a226c2491629112e20a8b24889327744ec8ae500b22b8a223cc9b000e3272222ccd7000a336221bcce50616339a216cd9f116e3672215c9e11c06250c70043f593c238ac1fa8e28884b392c11c8e4c852f394c0048e54852b0a3c5a68297082a094c594428f852a1094124828e884b10545934249961e09244ea80931621066e5e6819b179a19c45e7419b93ae2f3c0cd89e484bf27746658cc904be0b8c4f1442382ce078c0ee441d93b2079c02582fa84fb314c13e8c54882b2c7c18b8b2083b32df45bf86250c3e08720eac7bb113e14bc3e8409b93b2075404d81d88827227c29c87b90fa107463e987d90a6e074410e440f9bca10446f3440d82ca0872205c9e111de29fc47844079032277a201c3f513c1100624a89e687f31a244eb43f592fe129c4f343f38c1e08721f8c5f113a907264eb819313ae05540f181c887df0fb41f5821487bb10e421d89f087b71f843f5821c8617279418589dc87b3277c40f8a7f10410f5e40d89de87ab23ac4f043d38c42188c4f943d19246247c48e8921043a186c30e89f2878737944928de686d7277c10e857b05de20821afc88b14d50d5e21989e4869f15fc2f5431f8d3a1a644f941878d361a844f9403f93b227741c682fb06360754057809b0435009601289b913ce137c4f240358d6a1acc015c7b90431009e42b8851043900960158025004e01341c64033863e2772018cc09183d00a641f8a5f1071009e0138029006200cc4dc802b06be013401f8047006a000c012821f06ae275c4f3834f13aa1d241b5818713b627941b183ab07de0f7c4f1899f07850f3e4f283df07550f1e41189de877b0ef44f243c38f4a24621dec3df07550d5e4ea89d7113e0ef41ab89d7069e22ec4ed89d90b4227741e1833d13b6267c41b87a506c50f0e4f181db06420fd41d543bd93b2275444f811b054227544eb874913b627641a783bd13ba0f2c0ed8321060e170c17183f507f20cf41dd89e70ffe2014401848f04321ae43368738877b27543a489e3133e27741e583070b860cf42f68a57043a1e7c41b883f0b3e1ffc10c866d0d661ce21ddc83f14c220f20d2c1a513ad0ede4ed89d7030e069437c43b38c7e18da1d5c42b13c90e7670982351c290e6e6f28de7124e24a410e4399916a0bf21cacd3f1aa908ce6d482331b550e2671a838886bf0d7c026802b004a0e321c9ca3f092d0e4637d89da85d7111c175438d863e27720c4c1891c7d0e260c48e3c870f247c48e89f2870b16e42f64383893228d4247438183a2074c3e7437b8f32277a1b9c79d13c1068e4eb868903461a1a1b5c36b13ad0cf60bd833c834b06b40d28684867b0cf410e4187830e275a1b7c32113b90d5e1ab89d486d706c40d4868486c70c844ee4357913e0d5a1afc107008e00a401282fa867b0cf40ff87ce86bb129424a433d82f60cf20c4ce39046e38ea0c3c18703121a121abc9d50e9216dc2f543558b7a17aa1a7c94113c109a613483418f4a278a19ec1fd04390c1e4ea8749060d0b6e16d89de839f073c10c4339846e134218cc64b13c10c5e2d189da8623124c4f3430793aa227c2e185ea83bf20d40ef883a85ff)) (q (ReplayFast.packedGroup 6 0x7843e845ab85be0b0a2d4c1ff03a620e22b3c5670fb1169e195821a8b4b168441a45a3980607e4602459598a61c2c62a425797e209fa121cd4d1ac235d207ec24301fa095a072c03b0a7203922c7c2cb007609222c6ccfb1a1d160e6018697180915ee6f289371bcd15de60181eb180915a62b489da80530bbc01482fd0f3e165c10e45759b8e37622b9cc29186115c6629870d18a9062e249818b05410f5e1e3817b07ad15be3cd815a8adb0b8441a456b996e0dcc65c43b19b220ec46c945698b3220ec0be84928abf1bfc2af456794aa1f5a2b2c6471246113a2b1c9db0e0214722b0c67113ad157e38289f28abb35946bc407f80fe11aa2adcd791b110b8617082c282a7116c0a9845c8ab3372c2abcddd1bd91556120821a8aa710b4160818908a20aa41c482968aa31c0c10e454f9862311a2a6c69f08bd152e3e98a7b0fa915262c488248a8f1c0c2cc84928a83275429a87d30a3e058c52c83f08a7f1e543ef87d483530f540d484588a5714ac11e453b8f32056e3e8815b0fb1149e25282a68a4b277c3cc898b07ad148e29c89410fa114862ce82928a3f058c0ad847889ff13fc4ed444d93be262c226451d8ca2129a28dc19307551466108820d0619145e297823c8a2b065c10a451393aa0f4427d8533038d1446340867f0815143e337866d04311436298823c8a170544284c16d029508b6336822c896f277c3cc84b68a0f278422c84650f2a191c10e45059196233410c45038f1e0002280c19313ae1d0c338873889ff165438184fd872229c424944fb9242248c10e4097812e2752272c9e7094a084420044e38ebe276a1f3c3e907ce08520e5c1cb0987078c0f3821a8973171c14943b18762229c4ef430d861a0c3c10a44b793be225c1eb44b593aa03b450780e6896335246b144499a923572223cd211a6d111667b8d0a886f33dc6884319863210da21fcc5918d90ace1598c42885730b46214425985a3122155c2ab183d066e0cd8bfa85772f845fd42ad83362fd213fcbe117e9097e12f84471a45097e12f84451a19097e12f827f055a0aec65f425f84be33e213fc42504fe12e46424425882a12dc637441587ea12d462d43f5856612c462242b38566112461742b3855610ac61042ab85560acc60542ab83360aac5fb424b8442004c166824a83370a740cd8be2879b22f42aa42a3937e15420afc2a302bd010e151804285ab0f3416a4041879a0102169c4c305a50cee272833a85d3139417442cf89c610fa158c4e3059d090e12182b084af090c5b68257084a2e1214ec243053a10545b7439d873a0fd2216c42d07e913e66f18df289ef37846f944f59bc637c2279cde11be113c66df8dd089df36fc6e744ed9b1a0afa275cd6b1afd13a66b48d7e89cf35ac6be44df9ad235f226dcd3f1aad13666a08d5489a3345c69644cf9a3234b2266cd191a5d132e15b8d0284bb31e412e44c998f60972263cc4f18c913066288c66897b309c61c400b8016305a15cc00b18290ac65b6829c84870ac41218b4485632d045ad42979c820a5a154ce411c8d08ee11d8bfe84f308ec5fe400b8476002c600424d84f22f9211dc4bd05520ae4158823b049a2eb225ec27917d112ee13c8be6852f391414b41899c6e06221face2507e911467108450873b37fc1ce442d9bfa0e72160cdf905810afe6cd82be857b366415e42339b2e08cc2168da2846708cc6d744479a12111612f8cf4856f331415b42b599860ad2157ccc1055d10de65e82ac84bf0aec21b84451976097c6664445888a336a21bc43719d10976645825c854b32241524291990e0a4218ccc8304fd0aee25c82bb088e320418c8c90888f111c64f44b998d612de62b84b5988212c66158449983a10ae60382b397e60aae0cd8bde853b2e0c12b419b884a066c15982ab174a2e0414e419b83362f42212cb6b082b2d045ab424995aa0922165cad304910a5e1658297084a394214bc2971cb10b2e1658415084a393a20ac2971cad0e761ce8e11085638221cec39d1c350b061608e0f0856381a160c39d1c310afe15f842d1b4d0afe1198db2857b0af42168da4857b08cc6d842b7856e0af412f8cd4857b111467142b7886e33c215ac2b5056e097c66942b7888a338215ac43719dd0abe15782b504be334215ac44519bd0abe21b8cec855b0ab4157825f199d0abe2228cdc855b10dc675425d84ba0ab418c8c98855b111c65342a585820a9418c8c96854b111c6524291857e0a4418c8c948523111c651427f857a09fc18c8c9284ff111c650427984f20adc11d8ba9055d09e60cd8bd484af095c15a82ad054a2e9a12bc19b17a509261488415049209fc12b8279089112be29d803b13a90f961f289e3119e27821e5c3cb13b90f4e110857b0ae90ece11085830ae901f6110808500f908b611683b287a3247448f83d307a10d3e4ea85bb069d12a6129876a84c3001413041c793aa17b452d82ec838b275c0e28a25038d125e24b89e6891f123c4f344998932279a253c6f913b5125637a89da89271bdc4ed44918de6276a246c0070ef5122e34789d686cb0d944ef400180021e2a244c23512a5121647689e0890724644f14481846e26b223fc0050f6d11f648d89e2847308e427940e981d2275223dc5eb13a911e62f689d488ef20844ef4473903a277a161c001058511be40f89de8297) (q (ReplayFast.packedGroup 6 0x279236ac99f0b3e1aaa367cc030d3e3012365cdc11b8d189e2ef86268363054c0d8845c8d8b22d436246c79a36347406685a6890b27942428a2f079d1b162e582190f76222a245c48b14aa1172361c73f0e9627ca16dc2db13bd18c6002821c8c4f1064313461185de18442cc82fc845708ac1138287012611ea16dc63105b511ce4ef884508e50c8e4ee8323141608fa360cd1b07b6347235fc9dd00ae0c6a35ecc7f050e31f211dc23b17e22fe235dc44f151a0f5235bc15d04391ac644b88a10c5602d41b246af93ce0b34293448587be10d2029c19900a5092e31b824a88cb27842428a7d08c91ab64ee8057078a0c6a0f2c1e903ca27c22bfc57f05251aae41a8a85106d1aa65ee82bb13ae3034607857717de09fa353c3831ae91a76048822488e71e5c239461185de08743cf883e8ad71e3c29144f198a609dc62a44c18982312c61e417988f205e423d420987aa082423344ef9a361fa468e43b1876213c215fc2bf09e10abe15f84ee85230a44157427984f2304211dc23b182513c630884f0856f18446e642b5856a15ac15b8d048d1b0ad46804681856a33fa15ecd8b05790a2e4d289da850f0a1c4eb828b0eb22752325c0fb0d010f9e00a83e68c1322943464053817e014a28dc19d0c11142e33883bc8a13146c4f2418f831e142a125c00d04950f8618183e0832301440c843f390060fca207cde51bce103c32543e387c61422237c46f13bd15e635385790b220a4a234c6ab0c7a19b423442c986e6273416442c786e6273416342bb882a0aea2c0c6a70b0117962f289da8d33279c1f782a68d1b162c346468f8a6a1f5a346c79913162092345c3df13c50f861f085aa8d13362415e46818d022782343c7f30b3a0bf2342c055005d0f9e1f385aa8d0313ec32384848cf31904234466b93c624843cf84828b03160432b45c5878a0e7a061c0c30b8a275232fc7990a45045e08b8a09023116d61d884ee832302fc0c885b48cbb197432f89f08cc319841c189de80b301644ec4669822e282c08d426786e6099a309cd750467184c6c282328ccf141420541fb925a379a03bcc0303f63012039c07300ee08a2332c9d505f229441f846638d6a1acc10c41b183620872330cd6d06fe35ba095cb7f02562df22adc55b0579197e68d83331a39197668e8d1b065e2772199c33313b900ae3dd802a8c3f049c30f89d48b7b16f42be86a70cad03ae07589d48cb7276c61e844b188e31722f9c9d70a7217ca2d7c9d516aa16ba2acc6110ab1108e21189d88cb31ffc40182188caf200c2cf82928cab0a3c14a432198a63154190870f13e5193e6318c3d188d19362ca85710439192e20b89f08683275444f853908f10b8e17183408c73013402e80e28c6f02f405f82148c6b35e46f68d891bba0af4319c6111b9518c62c3821c8833106449289e28c5f174c2e882188227044450c81128c5b0c5c41a4509833a1422315c8a1112e0da21b6c9df06da283c1b346298ebe0a82311c0570719025e31189e0807f276401f89dd13b2013c019805f05f5024e04980968c4f175c001821a8c47121453684588c431e84000461d81e6087230dc9d903b628240ee461982a20a0c112403f80ae00fa281c7b90a05185e19889f08c1b228444b83648bef1ee4000430793aa14e4183406b822a01ac08845c98fb2056c0ff821c87e7172429041238c1a0fca050c225014208a203ac123024a27c202cc05913b901c603a8071044513964f385f707da13941f745f793ce129424b8499041a0b32272c2cd09c90b8e17189dc8b5f173414e4553894a0d92276c9d902ce078c0ed447393be16bc23942cb93c2382c6ef84f90bee154a126c2cb17e227644eb8bdd0aee09345fc8c0c8977382c2a943b1876213b2119c3b10465105616584ba863315ac18c42af8ad60aba124c2cb0492105463942b58ad60ad2265c56b099509e616582788c2b0b2c126419b84920b2c0cd423b859608ea159c2cb04920aca1fac2cb04920fd212fc249059615ac12f8d36855b092416582ac8b1f0924165841518d90a761658249053903f6165824901f912f600584bc885b382c216439d9c160e72160ce0b058113c62c784f089df163c27742bd87620af215fc3b11b1e0afa309c58f1b7518462c78dbc81d703ac50280e888df11cc53d846e8c1305b4128460593ae122c53683f88c0727940cf83aa8bff314c13d8c548bfb166441c45fb96fe18545be45f79bda37bc1e18dd51bb117ce3a9845a8be337942eb8de68bdf37946f3892d12660bda155c24905962fc4155452993aa039c50680ea847b1514294823c8bdb341c69585eb9a1e17a66798cfa8bcf349c67984448bcb124453a82a08bbf249420d89e285731d2404889d480170b2c15c85e517de17842ef800a8bcb09e400545e18aee2f6a2c7c9e51b6a0f946db42cb9742055c5d142498492163c4ea853d05950ec66c98d91076222b44ea45df849a08ea2eec5c90b360a4a024c049004a00ba2edcd071a1d175e49b8935043917561d683af13e117365bf812716f908064f087950fb2080422745cb8b92173410c41d383fe074c41b456f912e15ba2a3c54713b5014e02985b48b8f26644d284988b7f07fc0e9883e8b6b00dc01745b391420e9c445450793c20874283879504021f622d8ca5908f116be52d83c68b5b250c4f041e18fa6) (ReplayFast.packedGroup 6 0x10fa003c4ef000e19723dec5ad0f6f1e643e844c98d8e08bc36043018602132231ac64d000609da2c4c4f31a9a12ec6b38634825f04bc5bf446f9316162423743d787ae17241e342bd9aea0af23dac939123a11622cac59503b11ece2ca843e8ef303042e2471d8d1a344a0e2c03903891bde26f85910ef1128638e86c0851b0a3425045499092152224fc4a3093d0e465308390832f065c37b47b18a0a140c10c47af932a0bd41ae47ad88aa17123d5c23107b511f627d850508f91dce2c387728f5316b40ea45979196165a3bcc5c10ef11e9e1ed87ce8f4b33f46798784848b275429a824507e10f5610c85050c820f523c8c7910c411b6635181850db10a5e201897b054d06260c482968f47157c4c884928cb7196c397479d8e1e1cba3cdc527148a0d723cbca45054d1e4e39784da8f1b03f413f478b9a261e2669485508edb3564224435d867e0d7225acd131a52097c26f84b4893f127c03a4719895a1c6225acd0f0aa216446b2876c889b33cc3c240e781da039c25a809308991e1e6b38d788bb7176c2c84785886e04c468384448b7730a461e831888ef225c3758a5d08ed15fe2dd857e8e1b314c62a827d0e191d666f286271bcd136e166875889930d1c2d5424b8026005412542b589920ad212ec25d0569132e26484ca85530974265418983120aa212fc25f09b5170612f8d528aa3097c6a8427984f2154211dc23b0aa10a9663b82a48a4b303c29245178b82145a384c5ad0e1100ce4ee83cb00ae00ca325c10d0c950f9e00883e688f7233423d4045808a277a13dc27b13a9146e28d89d8845b1acc4668653045905660ab815884e30164138426f80b209ba136c05904d9012e01c812103ce012c036472380ea1c8c4f847838ca618a23c0c211010a0892314c9db0b4218a23bfcd791ab235923bec2d90585163e06480818132020218cc58f06311d666ac87588e2b0bd438a455b9ace156a148cd591ac1092612482908e9f35e43a7477b827e08623bccd650b6a35e434487779ba6278c4f08dc107861caa2abc4f30aad1dd617786088ee7212423b46a9806210921ccc10d0731093612685248baf1aa429241319a4e175a096cb7f025a2df2097cb7d025e04c23b8c4ff0ac6087238ec2310d8d090e12186ca8d4b076438e4243848608ca33cc2b71bb909d602c827488f71a9433c414d829a11ea3b3cbdd13ae27645f885770ecd1db66bc8d4d0d12358415f861305951dae63a82a48daf379436b8de68ed3303429245919a4a175a1e9c59107a5099613284fa8ecf09fc0184765841a084410a476380761f423accd4309b11d5e32889230c8e1d56380846c8ea713ac6bc87518b6a1d3e344872a8453089c51282288e9b00c4619474b806210aa277cd1b1a3a13bc3f289f28e8f33f468747419ac21cee69285d71a990cae68d832b1a39179e2f385d68e6f09dc002864c8e1f30cc3874735800a0762399c291186631c4387cc3d0cb6311c38747319ac2184a397cc7105210206040846a826304c44f8472b89e618cc2abc55709751c9e29a87d282d737940b58de68cf3194c33c411b80ea046a391c29902291c8615185428e3b33cc0bf4719893e125a38bc445088d165e3c68620873303dc1778597073111be424846e8e2b0c5c35547138246071a2fec8490bf915fe35a857e8b27164c17e414d829a0be22bfc59f0afd1c46177858707b101162c580448df7083437b45e79a0e33f468785e684ef314c13b8c548df3194410e46f782a2052a293c9e7067e149a017c22f04390096012802e88a316844cf86aa871311441c446e591361fb42dcc5b9116a222a26cc6f90df61362365c6fb0dc90b2e37d82b70d960b2a155c6fb0595030e37b80c3055512ee37d84ba888f1be4223424981861bdc12444db8df2136a1cac6f90729066e061819a8567030c37b82b287eb030c37b83f4855b030c156458f81861bdc2c740fd818603f2018c6f7006112f637b84bc80171bdc0058c271875062637d818887131bec1c445d78df234ea2a8c6f71849149637b8c2284bf1be469e4045914a1492017c045005d0616380855082ff1bdc37c80c31a0e097a0b5c6d7045e175a078c9df13c21e640bf821901e205ac25b417f82fe06141ea470f98be30a4215470d84e627c2384c4030f321162383c7990dd51bee718828b1c651be669888051a65188e626864e85db188c4ee427b85f2294c176427784f609dc10d46f79832306c35cc6b913b51bd668d87e11a391af66ba86bc8de718cc6ee45158332145221fc43f0631145e18585168de320e454488368ddf16b421740018432196400045af93ba0c1418d429d81860a742d740c3967a030c59f45fb8d02344a203c9df114a162c20345f78ffe17da14ec29d01fa17ec5b446ed8a5e1eec44f87d68dd7277c44b83c68dd306740cf82f08dc3275409086e08dcf0a4462e8c708d7b08cc6e342918d7a0a4218cc6bd06310a9635e82a489931af4264425d8d7a097212fc6bd04bd1b966e989e3056e377416584f91b8e12ec6e183c31bd91b8e0658051005d128625082388dc3275401c84b4806b1eec01a46df83c214e44eb455993aa229429c847a89b333ec68a86dd099a34f426c8d5109be35942da8d7909e61a242ac84ba8dbb34542f646db93ce26e22b9cc610c9e112c2b946d78832177c10d43e587ca)))) (q (q (ReplayFast.packedGroup 6 0x350c6e080571372387c1c78d811a0e1fd41b184d104d237d4242839517b6137c06185b518663134327876b0d02344c69485511aca35e434486330556371c1198d751ac2353418a8cfb0e5e1c3a059c9d5112e00f41a980a705920b4c22082b1069a0b5c0af82d105d21fec11a80570166056444b803d06a6029c16482d308820ac41a682d702be27843fd83cb071e0f041af834b0f721eec009822104220184033821901aa0f7c4f1822d13b5056618d826907be05641a580130422018403380650232049406a4281851202820acc3df06921fba06ac0b313aa27844a08373075610d40c980c701aa10f4251828902b211bc1ad420b841a063a01ec03d137907ee12b85e10ed1071e02b8333065e1c8a0dacdf505810636422884913c2054c22e81b105de113c34a898704b102a63f489f2807b27841b9803d07ca0f7c1f689e301520c2c22b894104421fb444b87d10a62276c310822d0431059629981c702ba1812072c51307a2161c33240a9807a0f7c4f183e513c20dcc4a0878b02ca0dcc01e83df13c61fb444b83ed015218dc4f0805701ca015c1e2832504ce0b4417482690b5d03963fa826705a20ba419d8269063608fc1e583c106be03941f283df13c627844a0878b07da107c063818d13c208b44ed418d8056088410a8049066e1fac1ed82ef0b250396217819f07de0884072802a82cb27543a488a50a721f3c1a785c30d0e05e428f863f01d3098c10e40e5845a276a01ec9e106e600f407288970eb903964f087f9007a1d241b988a50a7203944f087f906e600f445285390fea1f3c4dc824705ea1d2402b83a30b861fb41d584350c06064c0ce867108b60ee40d183f90c7e1ff42df8165081a0daa072c34f08261a1c28783ab0c7e064c22d40bb863e0fe201ec9b9048e27841b989d5074600f4185880d06c20a5c052c9e11282225c3f682f5078e0f5c1af882b0c8a113c0da818d0087124424a8a7713b501060fd8de4807b29ac4dc824705ea08d44ea87ed13c21fe41d18c690b9a2d545b480fd082a08ec005805719e6225c1d584350c061fd40c9819d0ce22f6c12b80c3186e30cc2608c4d0c9e0aa43b586810772039431b8a19014a0c8c18d80bb018e036406a8041081a0b1c16b82d30086110421e84a305120a9c4ed86b90b3e0ecc01e40418fda225c4458d071bea36041238e1f0ffa276c4f0863f136e225c67982f5070635644ea8373006a08b44f184ad0e1e1cbc04580410512038c25787cf08b61f943f486c30e3608244c18183089e082c2534041818e275421e89f108860a04020803c81cb1fb41d586710fea341c21a8df5112e091c17a89e10ff236044ea8373076a0c8c18d80bb018e036406a863919e6091c17a83831ab227544f08e1f06e618fc07484a305120a9c4ed870f0d7208b4397808b01ca0ea422d871b0ad103a64ea824713c210f422182d5058e02444ed822d13c612b44f88075050203a231cc7fd081a0b1c1698441087a128c14482a713b61ae42cf83d307660d6a01ec0e30c7212bc01e440d8fda0d8435c89db0cae167c40a883a87730f2c019831b018e0294133821505a6084422082a7094610f21dac2e3014a1aac10a831700fb084403e43a993aa03a407282e50f9e118c11885bf0819022e67d8dd51a2613346e089e10122022c6a184d9096a033436b435b93aa03a407282e50f561f3a06ac35b01aa0b1c1da82d307710e8e11a89b9048e278402b8305078a1de43fc832506b622841d483a30e4a0b1c16882e901820dcc17a881310de00cc3ec83330d5a02943e648198ba617443d848138fda030441f86ab10920c5c08b82e5046221f42e4480f93c211cc3f382da8f172784322892308cd1d7618585228d0f00ac29145db8d721ce218ac3151a36176a056c0ad016608fa11ac2350d0e0f7c4f188b5060a276c2d0899f0d560b8c356472585c60c6a11ec23d04311a1e45a89db0b4208d426e830513720eac374824705ea1aac17186ac8a4335943b5878a84cb12bc3e742358fda08d445a83df13c60e644f083e50b9e0dcc44b89b3136e1f8c343859d0e4a099404b88110a421ad44ed4265928213ec13285370c1605243e74725908626dc4d989e10eba1c941c383f31022025a3f1c89706be1ee44db89e112821ff4287863f0816082448e84fb0a6e1f3c0b287e30d861a42132c91d123e09920acc9e11282203c21e828901420564112480f850606ec11242358b9e08d41858897116a222a11ac2350ce20eac4de480d841a084422b423580ae22d44ed89b3136e16844de83ab032610d42d6875f0b9e26e41b98897111600d439c873f0dd60bd41238235014e08443f746eb906a20ec0c582e304b20bbc11f87e90a6e1f3a11ac36106e6125c12384030946029c37582c904b20b4c11a84410879202e4c583d490130b8c11f436186c20d4c15348078c8a113a3fec8970056222a12bc2bb04ae1492192c0ad01660c923fcc94508691fde05680b306391fd605680b306451fc633883aa8fdf180c3f083aa8fcf278408681290c8a06c422747e1833a08523e6c269095a12cc39147c783da07cc10d47c598ba0a923c1c9db133e1e0a3c5c6810f151b6607d86470db1183e4ea85350c1e11e227ec4fd13b501ce039821a8f8714d423c4407950a101a3e0cd2904bd1efe21f844b0b7519762dd82b30896) (q (ReplayFast.packedGroup 6 0x180c1d5819d059a0cbc6fa89b70e7e1d241438d431baa278c6e089e10fda0e0c6ac8d8119e6225c3cc84ef0d02341c2678d13072a34a426f85510b6a35946bc86890c66377427c84bb1bda37946f3892d08361064361825905ca0f641dd809305c61c941b781030fca0994076413d96d2030c387872f0d1a042e1c18d591b0233cc2778cfb1a0e133c25a40a5937a00a46c089b31372279c70f838313c2370401e87490e861cfc03e89db137a00a44dc89e713c612145ed861504761d0c6148c350e922d5414e825718623134327800b098231a43b582b50e7e180c01e83ab033a0b346fa8e1f136e26cc2e680a50e361c7c02b89bd0e7e0cbc4f089b7136616843f688970f321baa052cb6901861c3c397868d1a8637546e089e1070635646c08d071a2613342f683950aa2137c6b285b51af21a243198ddd09f212ec6f68de51bce24cc27784b519e633ea03ec9e3090a2f6c30a823b185230d45aa829d04ae30c4626864f00161304634876b056a0eac0ce86031baa37d445a85ef16d21734061870f0e5e1a3467984da807b00a44dc89bd038600f2033c9e10fda18441af8645034604f4333403d93b600a44dc89bd048e0bd403e83ab03260cbc3f8806700ae29ac01e83cb10b621ac18d82e301a500f64f08067045a00a44de8a6b007a1fb408582e10149042e3f782210ff9034e4f087ed0b2e278411687ed0f32095411a82d70cc61f9c32b859f10221bc203ec9db007a26f401489b90216019c38d871f0e9227543a1807d18d22da407e841504760eac0c98bdb04ae30dc6148c31189a193c3b58b550b9a030c387872f0d1a002c26082b5048e0bd419789e100ae37041c18d591bea387c5358d81045a034c4358d071a2613342f6825f09be16d43bb86891af235942e08c3d08561e643d287b30469034e3f680a505c21fbc11087fc814b1fb436a87fc80fb279c12382f50756067402b83e107f61fbc31b807d062e0a8448a815b07960c6a033c029137226f40e1803d13c60f844f087ed1372279c53589bd0fe20cbc30183ab090a06740c1820500ce00f44f183e1005226f41d5819d0c6e26e44f384850fde180c19787f113c21fb44db89b3048e1d9414b86af01a621ac3cc80a4840b27543a4889b02ca27844f38765052e1abc3cc880e838727843cc830b13ce203412382a7052e1294052418385ea091a069c9e700fa0c5c05d883a80cf00f44f183e1021600a44de83ab033a18dc4dc89e70fde180c21a832f00ae29ac4db89b30e921cfc38d871f048e1d9403e84ad09660a9c040831701a60a840e18183040a0f2c4358033018e019c0e384af0a95081611087ed0ff9070e4f087ed0592070c42d886b115e0812164c70913c1070e4f3807d062e0a840ba856902b6189c164410b937226f412382f5005229ac45a89bd0fda030408589e3073200f40e189e10fda1e643fe88cd0fc5070e110859d0ada1fba085c029137a1fb445a80c1065e1fc44dc89e714d612144ed875f0b42091c17a81df106a070c01487ed137a26e445a80c1048e0bd401e83e1116a1fb44dc89e7137a1fbc4ed85a100ae02f441a807d05c6042c18d41c393aa0ba43a486e50a5a1ce40e1866281830c2c44b835e8177211c4f087990fce02ea014c0291372279a014c9e1128200a44f083df13c60f9443c886510e221f418283250a761e643c582ef0776276a014c305137a29ac43e8865065e00a43f889d50e920eac0c989d50ab214e41a0858703460fe40f086b680530c144de89b910fa21c44328879065e0eac01487ef0dd203041e280570e4a056e123871500f900a637483c513c200f418089e3060a0b0c16c82e10f32056c3cc8255048e0bd4355881300521674282878a8677100c3cc815b094a13ec40383d6866f229432f4333933e17f2197c5ad08690c9617186ac863f276c331862885d327542db874903460ba2102c9e10f321f443ec85110cfe081410489f2862b194c23442e993aa1d2438942d7912e250412a87b085ab068c3d341f183e2086a09bc13704350b4e20b841113e102ee42182ef0a6e02ea0f6c1ed13e10b4611987411ae909563dd8254807b00f44f389b885930b8c20242c794d61402155c5d10b0108d644b87ed0fb20d7c1e580330e4a17f41ed415f8b9e1a8c3af85008167067c3f040a782ea0942033c9d50e4601d40628528807b00f41a98d430ff6029c6e089e1046a2da407e84150476002c02b89b91c3e0dcc6ac838301660c2c182880d1b0233cc1648941112e0ac42b7875d06be341c1a689d516aa0f2c1a585cd0fee01840338065033631a408c81fb02420b9461b82770462276c61e84c105de0f5c62582a908ee100c2b98c2901421dac61882830d02311c5ed8d1318ba030c266872f08560e542f6843f09be15443d285b51aca35346bc8d610d1235d431982331b8e26f46fa82aa82b318fc22d40d587be1c62059c03d06a61fec05389e100ae0dcc164894105a20ac4174834d01661d2429c88a50f9e1dcc3fa80d5071a0c6c1ed82690c8a26f4242850b08b503563fd88a50ee627844a085390e920f2c1e2834b0b86104c11087fd0a1e26f431f845b032612141d589e307ca1f8a059c9bd00ae02cc1c689d50166346c679823518d22da407e84150476002c5aa85cd033607ec61b84c1055200f41a980a705920b4417483831ab2) (ReplayFast.packedGroup 6 0x1f5a0b8c17109f9060e61f831882d7085418686e282cb1be437e415b96d217341564159801a0b34044846a827b300c60289d90b4607c2088c3170c02044208fc1f907f1045e5aa89d516d217342dd4031853a10545fc876904fe00c43878c29049230f2085c55f0fbe096a081c9410f6d039608f82e501760b7418e40d3810a03b2054c7e5015103363868327006502ee19a85a681570b9410d80990cd1020610a87650c6e0202053c253014d02961ca84de80fb374c1fd8dd480eb004c00b807480f31d94357407587da1fba033c053042900ce6298c5504fa09dc139832d0c2d00a64ed80291372279c01989e107be278c11683ed07ca1fb4033830b08ae03043c889410442216c03a821880cf27844a0806680eb1e6412a4067805226e44f3803307be278c4cf87ed13c208b41f288970f321e2c033886b0056184436a853700ae0b8c3e787eb047d019e02b823480cb1fb445a87fc80c316443d2832b019a09dc21f403d8fda260c4238706806700a43f689e1006600f418580c110b625043cc85970a761f6403087ed14d61cb4394850f13b6267c1e9859f0b52019a030c9db137a00a4535803d06061fb406083cb116a00cc4f0830b0b2e0cdc4ea885b12821edc3cc82551372279c6c089b3136e37d467988af16aa2da43ec80570b9a0a7420a819b03f6203463480610a76267c116866304321ce411085810cae0f4c2cf825308ae02cc049833b09f616a4128807905f6089c10e81750e160192033c18b04390196322869708d9018614e84150476002c61b84c10552341c4f08799128237041c18d591c3e1d0c39f86830cfe30a41c38bdb1862113c0618c4d0c9e100c4c1870f0ed6125c36184ef0e5e1a043f484d119f60c7436e8d0f07f6097c37b403d93c200f44ea806110d60cda030c029137a0eac0c9803d136627543a489b714d600cc4f0889b01ca1fc40b2832f13b6226c3a487ed133e15fc033403d93b600f44de80290756064c19787f1006629ac4cf80610796216c435805706360b8c0694061806600f44de80290756064c19787f114d626dc4d989e1045a1fb43fe86b50cae167c17e8811017500f64ed8029137a0eac0c98bdb0c2a08ec3a18c29186a1d245aa829d04ae30c4626864f00161304634876b056a180c01e89b913ce06741668d4313c200cc1e18dc1070635646fa8e1f1b0201846e98065116a2da42e680c30e1e1cbc3468cf309b101964f08033045a00a44de871f0e361cfc1978a6b136e26cc4cf87ed112e1e643fe859f00ae1baa030c9e1006608b438f873f137a00a4301803d1372279c19787ed14d626dc4d980610796216c43586bf05c602ac1fd83330eca0cec24b406193c21fb43cc87fd0cae167c36a82fd121a096440887b48067276c0148d81007a1fb401980c119e60c2c4f083371282216c3db8b55053a22d45b4841513aa17340cd81fb00c208ec0058c370982341c29d83cb1baa278c6e083831ab237d44dc8e1f13ce26f4406871918d20aa403e80570606064c0c7843308ae18dc21d843900ca045c03a811080fb2f6c0618c33189a193c3b586811a26133403e867717e23014387872f0bda097c26f85b5187a0acc3df87a5088a17046b28d790d120b2c31982331bba35d427c8d610976353c6f68103088d01f663480290fda03041e588b50616278419b89d500ae0294535873919e60c2c4f0833716aa0a7420a823b00521fb406088b516d227542e6819b03f630dc5ed80c318663134327876b0d02002c26082a910b625043cc87d904aa14ec1e58dc1070637d44dc8e1f13ce26cc6c089bd0cc61c3c397807d033a05b41f1815708ba081c04582f7130608244c88201089e07342fe81b0820703340b540a584a6044c28d806508ad022e34d861a80fb33cc181830908ae18dc26d8065022e04840b54075853e01d2030cb55053a105411d800b186e13044ea88b50b9a12bc6838b691baa37044f083831ab237d44dc8e1f136626f414387430e7e1a0c61485ef18d22f6c61882a901863134327870f0ed61cbc340808b09b20a6c1a88d428067278403089db00fa26f401489b913ce278c2428603007a0eac0ce832f0fe237d470f8a6b136e26cc01987ed112e0d7c01a87390ebe2da42e680a480c32754030886b066d01864ed80290fda27542bf89e1137a26e44f38a6b0fe2278c2428749065e0182063c57b0e2217c2030c7fd0a720562019c3ab033a180c21a89e7079622d401980c700ae1afc05582dd0fde1d9431b806500c21c6408b811105ca094c14f873900ea127c3518280814b2f6c07e8257059a31a46e089e10fda225c3cc835f006a1ce43ad80a513c21e643f68649031a11da052c0a501862d542bf853902b21a1a052ccf317b6185411d8c37185230c4626864f0ed61a0400584c105520b346ea83831b0202946798bdb0c2a08ec61b8c33189a193c3b58681001613041548d431bca379c499810b0f390296387879280fb276c05289bd005226cc4dc89e71c3e00f43a487430e7e278c2428bdb0c2a08ec6148c3516aa0a7412b8c31189a193c00584c118d21dac15a8603075606741668d431bea26dc4c885cd027a26f40148d81136626e44f38e1f070627846e0803d0e921d0c39f807d014a264402b89e3090a2f6c30a823b185230d45aa829d04ae30c4626864f00161304634876b056a))) (q (ReplayFast.packedGroup 6 0xa820aac2590506055410d82e506c50bce17982f706bd08d60ba823489631f543e983730c19058625886a6829f053c0b083ed029517c645a835e8bdb168445a8834899f29ac39c41cf9a8a12c4267416f82de073a2ebc9d50a7205e227fc9db0d461d7c27f44199bca379c49a8419005e275c2d8c57713b107964ec81e50326186a24dc4a5088b26f41ef849a826304c468384448aaf0f240044513887e135e1fc86cf0e6d133601489d8895737546b284eb1af616d434482cb0c6608cc2ab8d750af6009a064c0c90c5a11aa24fc51308c50a164f28193091d08e62558285074a08e2218c05705f510060c98023003e006c12b43f18b620fc207ac9d701ea03744a08531093d0fa638589da869f0d3c12843dd87d611521dac27319e61a021b1c03901dd0ce64ee83c50b2502be4ee8365060a0f1402b80af07190c9e100876a8623100452383108603064c12842f98f42000216cc3b5070d09f61808d6c84170fa41054273899a341c6894195832a2da407e85d70ece0ce20e5c057063506560ca8b55053a175c3b38338832b27744ec8057049a0ce43b3829d16a617b417c89d7032a30a41088c3118d230f4623872f18ba314c62a827d04e627940c9845700ce17bc0e582d908620d8c26b832707b9072e4eb828304ee00e40e5419593b61d7c2db89d905f2275c4de85f1032a17ba2f8c7450d721ce22f7c5ed092213e400a876484ff0a7413f458b901a1212227c7450b16262c22745ed801e005c3b245878516161a17cc2f9049a0ce43b3829d16a6275c4f2805313b90f463c18658870b27843ca892107090be63b283eb13c9085e1e882f88397275c62985ff042e072a2d7cbf90ed11166634876a870b11644f0433998d21cca169c9f10672249416989e28247275409183848b4f1aec4f043c793be1fb41e345a5989631822d1c12d0e6d00be367802e8b3b075428245978b1617d2018cbf113b2275c5ee803089070f940ba83f7090516560d3814a84f71d1413d459393ba0b7c35f458782ea18a22a5c54b13ad15ce2b989e48b0b279418283ce8b03168445a81de8aff22d41dc4573860a0eaa0a8c15702a2116a0c5c9db0ebe16840c5457193b2015c4ec816d04a115be4eb853908bd0b16162877c8adb07ac34b89d6861f0864015830e8ad31e5410e446793ba341c36384d088b3116453784668acb1924348456187de279c4dc4301860235ba018c577006109ee2c2827a8ab3275c2878555928219242f941f383e627c21b0c9d903ce0d821adc9d70cda0d6a2a5c53908b514764ed870b0a3914ce1e98561075514b612981d68a2729cc22f44a79a9a12842c84173894e05cc15045119ba60ffc6ea41038a62040a257c0dd005612ba286c30b095d142e3218754807f00fc4ee44f993ca115c1d542978b42267c14b402f8b0600bc09e448193161c1442c892f09010c660138003070d025e22c80970b5a0c644eb44ef8b5a0d5a26dc28b13320e4a187c659088d0096187802483230c3c0c844d994fa1f5a26ac8970f6d12ee4f2830509090cbe6a68d6709d616d4279832f0975133e3b68d76897f137425ac30508ed12be337850c8947279c3cb8400893f275c287845a892327941848602891f27941ef843288f31ba41de4477867e07320bbc17d02ee1242237c57113b509e613c8c03047618545ee8bdb14623012236c9d913ae0654339446993c6276c4d184be887b16b421e426b93aa00ec13540e581ca27721eac3d513c105ae059816a80c301844ee40c7818e277a22ec7ef13c9113e09486d882b308440ac444791960ba204fc743013d01d603a89e481830c1406040d581aa279a146c3af05190d761ae89e688871e6c4f344418f6a278220fc56513c1106e3b989de882f11bc4ef44118e0e277a1c9c9e70726123a19dc30b067501fe05e807e8723276c1c884a68223094c088403d807a277a029c30900a510363f9857e870f0e1c6b643f9803a006409e43d788ee277a1e9c9e5075628bc21a43bb81660ef21dcc99f0b490ed611880268767064c18583aa8753279c3b28526874f0b8c1b243a3816e0d8a1ccc1810ef50e3e34f83f8870f35bc330855486d7064c4eb436593ba0c143564361809e0bea1adc9d70c7a17ca035c3c500ae01aa08fc539023d08e626a8238823f079c08f4353843a0f6c39341dd93be129419f8364805b0774016825086a3029c1a7ca2d03ad0be63a2847905f214d42c284fa869b049c305434b93ce26e219dc2e306350cd64de84348667276c2af86a309f90cbe6f68ddd0c661a24196c2911af50c660c9842e861b115c1e7409d812a088c051809d03ad0c06427885513e50bfe07a80dd01be1b1217ac2f51332123a174c78f0c410b8632e8595087d0b5e4ee82df06350b261c18d448573024c0488306844b35dc119409f850e0ae41124095812a027c0eb4297916a0bfa140c02913b909964ec821b0986027430d425b8fea0db405b80b1064507160e2821a84b30a0c34e425793b2130c10d81670c350266125806788ae019a03fc09900fd092629d821c846b094c15042098b5a10c2103c1db02ea08164ed875f0bc904d60c989d88217042c3ee825a811b275404683ad026a038a100cc3113b631342b941fb93aa162c44d82f883e314e44a08690839b0e9c3bc41c3894a26f44dc8496836310e4217418d8616) (q (ReplayFast.packedGroup 6 0xbec0f581f117ba1e343a6865b19f61254687806d065e19742c885a782560a822cbc1d90cb90a3e310828e865f351419741ff93ae19240ff4435828a050c21a45678c3e09ea0f8c64903e1154e0a287c28a9725042d8452d87ca13ba292c5bd07fd14361e983e5012d140e0c982fa893735e41968661094d12562f5855082c305841194493896612b44f8447d8122154a036ccf3086e1e142a8832e809f079c027806c807f2774182803e88eb2794182807488c733ec30c44358e8a165a1ffc2190cb21e8428143d9861612121ebccfd086d0ea60a187d482c305840e7438f82da0b341a543518e2e215c250434f8342276219cc49306a2125218dcc690ed50b0e6f289331bcd0a8636389dc853b083c12f4295805e1d2a147c551041f341c68741fd913e16e2053c76b0bf5010e24980a7008507463808703043a275c0ef81d310be21d40e887030e0208744eb81fd0acd07460e8883683ff275c4a0854a838727941ef87030e020ecc14285ad113e042c3e987d90a6a15a20d6c47d13c5065e14e852517e209fa0bec34f13b104e66b084aa820714dc1c7406b878a27744ec806b007d03b635486170c4d034e3b485e101f902a63a585e1085501ee03d89dc8107277403dc0a913b6065c03d89df01060c2c4f280d3112e040c4eb80dd0f320c0c05488c913ce23343f680ed13be1fb446e841110560302076c4d50fb2075409c89d50ffa1d8c1e5882b08220f5c1ec840301260d8c40682830c6e0284076817d01c9065e2cf850482fb015c4ec408380f6277c4de89e507ca0f4c4eb802913b101ee04188c9137a0f941c983fb07fa02a44ed89e70b3e141410f859913ca242c46688cb094a1abc0cb84a313ae20140be88df11ba238401585310faa275c298862f01ea0fd4257809f028e016403d81350c0227620bec0a913b623244f3859f0a0a26f41f2839307fa087c35789e5032e275c2988941094a128c40283fb0b322334465862f095e05f4471879501ea0fd404f814700f6087430089d882fb02a44ed859f0a0a275c46588cd0c5e12bc02c8531128200ac2cc890b0faa052409a86450b4d04d61ed821d063a0f2c2df40838152276c46489e70b3e141410f8599137a279446683e5010613943b284a5101a0fec23a82c307a610d41b989d70b5a00ac15c85a70a6212c432283db0645020e46489e7137a279409a88c913ce279440688e111ba237c20186b90152276c46489e70b3e141410f8599137a243c46688cb07ca0eac1e9853301060b3424c83fd07f618bc257802b0a62016423187d506460f6c0d686970a5a0e4209ac9d7101a1212069c9e501a60c144ee40d38152034c2cf89da81a7279446489e709ba0f941e989e51192279c26e83e513b2141410f80d313ca27644eb802913b9034e4ef8339075102a605489d707ca034c1e989bc81a727744f288c913ce20344de89e50152275c069819313b1034e487890b0086279405489d71192279c48683e509de04d4069820b13b1034e4ee830306120c2c22b86af0de2277c0be84d50f32225c35589d90b9214bc3ec83cb00ae08c44ea80e505061d8c31b80d2826b276c4ee89e5121e242c46585050cc60884150865508ad02a64ed89dd13ca23244f3890d121e242c021813503fe277c0e186b9041a0a843ad876113b2015c37883ff041e087c3b282cd05be0f8411f8373128214c43dd87d50fa2227405441c3826a243448588c907ca279c4ee81c300ae27620e1c28f07f6070a147c9e7094a0c6c1e58835100a128c4de41ff93ba00a44ec41359196233431789dd13ca23244f3890d121e242c1f28309101a07fc4f289dd128223244f3880d06120c2c487890b1196276c1f28295101a04d44ec83fd051e00a422b89df068a126a14ac2a10cc614c426a89df13ce276410586af137907fe0ff825313b200a402b89df0a36129435782cd08520c441fe829483ff2504185804313b60a84331866f0a1a14c4378817703fe18f410e8149028e1f5447183f48c7b19140d6846283ff07f40ff87d487ff27744f2890d121623342828659044220d41e582d7063602cc1ff8294826b04d414a46398ed60ed2316c799112e1f62313cc3d0e9516c629c889f0fa512f662387c481fb03f42928bf10f19011602289de880f0aec3a685b117b501163cc898b080e0112193c4bd064d097621284b90982182c12e419b8c1a066a2a8cd2b0aa1170669585c084bf34ac12f46218d1a3452139c68104e518663408d14854b317c152461798be1cba308cc4b18c509e613c8c348b3709e461b400b84f2002a11dc23b186912e611d8c36884b08ec00540c381861092215c0c308550aee0618c32853b0a7415d4415853a105207ec0fd057511e65208478861b0c344f2414f833a053a0d8c1b113c90c0618089d8886310c44ec427b84f62752257c0df095d100620089d887e30fc44ea43118622279a065c59b0d6a12e2012c0cb0049111e3dc87ff088d0c9e260832684bb1dac12e4327864e0972306c0fd0829182e4ed8c3d08961692301cb690b9a066a24fc2791852002c61a84c087eb127c4eb436b80520daa0c1c3f503051476129851c8917122c4eb46018ada186a0acc01302b10d464ec825302ea0d422fec62f0f4220620e5c1cb13b917ce04884a506c5002614f83c900110d8e106861883071efc0c142e58ca6) (ReplayFast.packedGroup 6 0x4fa031cd0716aa105421289db089630f426386a304d636046a289df026a278c02c89b9133e05a44ee89df13aa018c1f583ed01320d14033409980c6370409a89e304d60f9413683ed07d6064c2bb89db133e341c4ee86a31a8a277c5aa841513aa01640d6806307da0fac09a89e313b6267c4ee86a313be2754314849b021202620d6cb690c061734033807f04961da46348221062e12e412e833901e6182c5f887030d820c6c0ad84d10e9a0e5432d871d092a09d40c28147028609ec6c08c6913c626e470f8c3d13b60f0c6e98b5517ba19742f38df5065d05a64eb8bdb0e862504324822d032e117c07a84b90cb209bc30585fd079a25340b483450686356405982a316d211b418d871d092a0ad41da8d65072a13ac17489b91c3e06b40138d790d120afc16d42e993b61a8c2cc8703008506b64f184fb13b6267c351839901e6194428586950ec2167c4a481ac85b737046fa82da8547276c351875f0b021dc20b4c9db133e129415383e504da0e141ff8271043a195c0b480f284f71d0c4a0850f0ac909d6002866b098614b2031c26b026a278c4dc806313ba277c1c9819313b6267c35180590b42161c1038275068a114c2ca84f884eb277c25282a680c7278c4ef8d591a8a15dc5aa89d5082a180c3b48c6904ba276c25c860b06360ed41ca8cf31372387c4cf8d0713ba1a8c6c083c31ba601645f8815b0e9a196c6fa80631b82094c2a382e884e3196413d426b93aa277c19f818113b907ee4ea833f0302277209ac9db13ca04d40fd89d7005227720fdc1930a0207ec1ef83b3112e1e644ee802904ea1edc099826b0a860a8c13883a98fda17c218ac73d0eb61bfc24641d1862a0ffa09ac3a913ae19243a1894108be07ec02c89e516aa10545ed81970972182c61e84250982275c324874301ea25044ef86a31b020f7c26d813509b61a8c2d0815f116a010c0e8413596d211b418d82b5026a01ec2a489b8826b26e41c9854907f60c5432c85fd07fe167c2bc80f309f604d410e87950f3e077c23f886b10b617222a4cd45076a0e54683871d092a27542e68bf113ae2f6c5aa8c691ab2387c4ee8df51a0e35146798cfb1a1e0cac6a68d611b8212aa195c59102621bd4195802f0cb90ea64f289d513be0f7c4ee805313720ea2280c5ad091d0ea610586ae83f727940fd83a913ae00a44ee446d96aa065c4ea85cd057631a432d43a98976277213ac149075107ee4ef89d513ba07364f2833f0301071e68d81c71a3906a64c587990352225c3f6853b0a92141a0c0c305039904fe29d87d104ea1c84135406d83e2170c03689e513b61a8c28083bd0616227c4db89b30b7a123c2d681fb0e8a1ce409f826f054619d40c0821908da15ac4f0435b8fda1dd20c0c18106b60e440e189e08aa7217c3eb42138b8607c403689db0d46267c2de83990a8e27941ef8501075610cc18585ad042514b602c817503b5146e70f832e82e3276c351817084f715e410c41718e0605c413d44a9835e05aa24dc05902ea0c021fbc34f032607fa1eec1311a990e6e5fc80d28733276c4cf856285d3341c4ee8d4519f60a3c6878d65093613ac3a842db9ba6278c013839b0e9d09b63dc87ff05d107c64de81f10b7a276a0f8c06d0e8a27944ed86a3058e278c4cf89e1113e151c2b181f10616084c53e84ef04da0f944f1899f043a1e7c33585f70732133a136c1490d1d084e4f0889f03f608743ca859d070907ee0a4872683e3278c4cf86a300da158c2a389e513c21d1416381f1113e170c1e986ef07ca0e1410e8145029214d42fa87d30056194c369839083e3275c4a081b9913e275c2ac835b0f1e1a1a0bec30507a5046e2c885c080db01b43af89da80db26f44f28597032627744dc89e704a601b423a830500d60f741d5406d8b2e27944ee89b913ce2784129805905b61ca44ee89e50b2e064c4dc811b1a8a277c4f0805904a6140c0f58cf30aee341c6ac8bf1001616e43068bf901a6166c260874503e22f743c6874d0c46132c634876b076a018c2dc89dd1372165c3a289e100b2094c6348213113e170c6838b530aa609b41e6876f00da07ec3f6860903720bbc22784a880db279c3a289e5032627841e18d811b8237d470f817d07be374c036417d93ca064c4f083c31b0237040be8df51c3e1d1424883f7071e374c03643f793c20f0c3a2851b07ee374a28dc9e5032637044f08df51c3e01b216dc9e3090a146c1ef83030612276c03c82da886b27843cc880a8237227c2e189e1086a1e644c587ed0c120bbc325852d083d018e4f289e719e62fc42cd86230ed617ec6c081931b820d8404d83871bea387c1ca84df0b6a018c1ef87770c7a1a22031c9e500a6279c6798bf10b36188c3b585fb1b02064c28181e902fa37d470f83d306ae0c0c21d8063092a196a031cd651af21a243bb851b071e0ff4186863700120e4c24c8063093a046a31ec65b1af212546b245978e521d140ff89e088e716442f386f50b2d01ae4ee830500d50fde0be83f707fa091a13ec27d004d0b6e2e189df13161fb444d844f08e610d416d46198e3a1252303cd6d06fa35ba147ccfb051d07ce6b68d6f05b20df41ba81f28c031d34354427d8d2a09f222fc1470286117a2dcc60716d101b66a28cf317e2002c3068bf901a6166c26082a90c161dac13983950bf630f44ed85770136))))) (q (q (q (ReplayFast.packedGroup 6 0x1244181830d0c6e02ac01086d701ee350c022814316aa01b422640f780f2279a07ac0f5088e29ac06989e5032626e44f389bd03f612bc4ed899f045a0864110859f13ba014c02b83ef086606cc07940f581a6278c07a86a313b503d607a867b0cde19b439489bd1372279c14281b3037e07044f283df0766064c4a089b714d626cc4ed861b02ea0e440e1810b0faa1f4c3c788a104320a6c049865681eb034c4f28193137a278c4dc89e7050a06cc3a18a6b0e72094c21889dc81e7076c17d817504a61792069c9db01e6275c4f289dd14d61d0c32480f512821a8c0af875f0b42015c069899f045a081c0dc813481a703cc2d0875f13ca057c4eb89b913ce1a8c45a89dd0052277c4de89b714d61d0c32480f5128226cc4f183df077a124418583030e7219b432c85f10b66224c44f80d3069a03dc351802913be04e40b6861b0d421e8c0c341398606279c1ef807881ef0fd401d80790a5204042b840f393b627744f289bd136e29ac4eb87430c9203d44d986a301ee08b422382710432195c2cf80f303421ca40e640f393ba03dc6838bdb0c2a2da407e84b90b9a275c3a181ff16aa0aec31189410c92054c07a822d088e29ac35189e5005235144dc89bd08da09440e789d70e862504324815301ea08b432c899f0d4629ac04181d10b3e15e4079821d0f3e1e5441a85a910d604e20e7c61919e633ec6878d450c2a2da407e84b90b9a0aec31184250982094415a83b5072a267c70f8df51b0209c410c859f01e61b04013859109ce35346b3832d0d120ec436582331aea35646b041cd933e1a8c02b89d7128219243a180f30086179408587050da205d430d81b909f608743cf87950132098447a830b0b92080c4838187039906e64eb85370a9904e642d87d881ef275c4f289dd00522fc44dc89bd128236046838c6919e603dc5aa85bd037103de6a28bdb0c2a2da407e825d0972182c3b58273072a30f42e68e1f1bea275c15d865b0c3233ec687832b1a9a359c19684eb0d120ec41658233039e03dc70f8df51ab2370409c40f797b6275c07b86cf0e2e01b62e68b6918d21972031c06d00c509ae2cf883484c703dc16c425193b630f422584bc8253275429a8128849315b42b7415b8eca0f8c10a40a98b9a2da40ad80a884870a5421f4213937a123a107c43b051904ee351889713c21e644c585ad0f7a18b420f853b0a0e087428287df0fba04ec267873d13e6263c240420593c21e644c586ef0132107c12441fb8426034a0e6c4890abd06b639481a2831b160c367818c8303083c2e0416596fe18945be4133987a276c2f3859108e61974086816481cb13b4072404180820b0c4f941298c4a0fc208ecc5507d2314a07dc02300420a8207bc0f701f61b0207cc11d02521b02075c01900360a82069c0630695025e0c089de80c7276c069875f13ca018c35c89d500b2173c0af89dd035a278c04b89df0b4222d43c1899f09fa08140ba8251026615141e88101021e03e41dc829705c60cec10c81cb0b6608841f9830901261b24366856101d613bc22f413380c606b44f186b901a627944ed815f133e16843af8783116a173c3b8879f0f2a026418583b9026a074c099855281330eac37783e50709025e06981ad13c613fc4f289dd13161e6404b84fb013106b606989e513b6057c4ee8063101a0f3a0c6c631027905166c089b90a35034e4f2806313aa01644ee80d313aa018c4ee89e50326014c0c240d393ae1d0c32480291282277c22f8bf1031a2fc44f289d70e86192407a894113b61ae44dc80d300f608b40e8899f0cb208842e8859f0af2195c07984fb043a1e5447a86d103be010c1e5819d0166115c16b40d39c3e27544ed89d713ca00a44ef81cd1b022f6c5b4846d16aa105430180d30972182c22c8cf319f63514147842509820ad41398395089630f42e68df51baa35646b284eb1b8216d42558d611a9a11340d68144831b06344f189db17b627944eb802916aa10545b489d50c06034c25c860b084a130422c82b519e609cc6a2839508da33ec14787430c9203d411689b91c3e25042e68df50d7207ec1a782c718d2122c3b0875b136609f42738c3d13b635646b28d071af2343c344832b057e090a0fdc9db133e1ae417481fb07ca0ffc131859f0c3907ee4f2880d075506b61fc841905b21d3a0c6c4b51b0106164f285ef07d61d920b4ccf3089a10dc2e04111873204440794165825612820a2c2b318d210fa0a1c395051e139c2da858882831a2470f872a827f14846bc41358cb216844cf82970b0209c40c2816480c7018c4f2409786d61e6444b809681331fb401489d7116a030428640978292050c0c687ce80c7018c4ee802913ae276c351813513c605a409a89e313b6267c03189dd0052275c1b586a30f32262c4ea805903f6225c3f682ab012e05140a4814702860c54029813f07ca0fbc136844104960c5c19c8705028224f437782f70181025e4ed806300b20dac09a89e3133e0ba401489d70f32262c4ea84fb01320f941f6864b012e0874184845704ea0b3403f416982d205240a1836b0f32262c44b82ab027e0f941368141031b063437741698f32262c4f1805902d20bbc44b83c682d3276c1cc875704a607ac281414187aa05043ed413f8052275c1b583b309de135204cc8970052275c1b58799076613bc26a83a90266) (ReplayFast.packedGroup 6 0x6846ac8d6083431a2427382bf09e606820c0ccf3025a060201fc9d913ae2504176803f0ce218140d182d502ba15a2095cc2917b630f421589db13ae144c2dd4119877e07fa086cb6916a61054614823b13aa08042d281190106047439a40619a0e33cc0028cfb1a1e2da46148b5300c20434095842a821b30a45a981971862311c67989dd13aa04b42c8842b01f204320f3c6e70bfe30a407686e7030711bc0c6416581d6098a096cd070c2e16340304119882a30a411d82010b4a079c041407198522da407e8c31187a311c4ed8b53082a08ec10089d50f8a0a940b2842a800b30a45b480fd1862311c5a980710dce185c0028277025a10aa038c0fd18622d4c4ea8c470dce185c08e81ea80d301c4034811880df02c418e406980de01a41114139847604e20b4cb69185233cc67d8d0f02d206042dd81830b222dfc5be82310c3e1b02082cb690209060e6798cfb1a1e060a103c3730126205c1b341ff87420e7a0ecc6b90c51060e0c1844c820b04140ec41838b22169c0c141d998522d4c4ea871703fe03e411884f10d490436250810d03b107fe614871701f603ac150827703fd08163c4849501f603ac13b86e683ff04ac0bf41fb8c2613243a041f58bd20a72082cc2916a609fc3a5810513a907ce2ad81a993c6374c0d441e38c4e0a920b2c1650b450416170810503c507b6096816505b107ae0ec842a83d303b437382ad03cf04b413b415f9ac2057a0f1cc29087e168c0c141c18d82164203bcc03180a01dc09e81f5038106ae0d5819683a31ffc14b41cf9ada19840a141a98de60f0c0d441cd8b9608f20e1c2cd0945068609a8613034107061b8837713e1061e1c381f7030d06e6679844d1a9a35840a98689057e13cc09a8189024a0b046f686790c2608946b7866106a211220d4c4f30351068633c81a08017002c4f041ab8bc216ba0c3c1f30006061a041c0fd0bc2020a0a1c28f19f6053c68785b509e604d40c48125058237b437986890aba050c6b78d6110ae129a0a0c4df0aba16d40a041a9826a06866f681a10311057e35e815e83430b04092419b9b8e057a0c3cd6d1ade0e1c1be837503d9061615b84f482fb18cc27a415f8c66377a0a9cd671af5053e6b284e8828735946bd413b884a131a09cc425098104d670f842c824f387c1ce41259c3e0e22089c9b913cd044617c821880f301e44f3410b87762792081c17d13c903de23e89de81eb040c4eb40f389a6083a061c20d029d02ae05580c281cb10ec11c40d38ba612ba055c1970575025e4ed899f0221021e05d804a8017002c4f2408383361da2036c0270d2609f2005c00b09c20d2c432887910fa01b44ee830508ee277c20b836b040901b61a5800b09c2278c1ef89dd060a15cc23c836b012d018e259829f0aad002e06989b913ce27940c989bd17e226dc07a824d00da27744ed899f0d460f0c5ee89b31b02015c02982e90106374c03183ed076610cc634808717e2002c07a8bdd0c2a093425c84c10c1626e406989bd1c3e01b44ee8cf309962794634876b04e6064c0418dd313b6267c02b82e91b820f0c6fa85771b02094c3af841d0862026c5b4838703d61e343ab874d0d82039467d86210f82341c68785910b821d4c6ac8d64810f0e643608d07010e0aac09d40878016185425c84c10c16279c67984cb0ed609cc2fd87c113ca0fb40c98dc113b61a8c6fa8e1f0aee277c6a28789065e16446878cfb030a196c1c9874d0f1a1bec2c38b6880c7020c6e980d313ca064c5f889bd1372279c70f80f5049a01b44ee89db133e015c174805300162f7430a84b90982182c67984cb0d46111c1e18d8100c60c2c3dd83b30dde341c1f7822118d200ac21a876b08f6351413985fb0e520e541cc86c1010d018e0418dd301a627940c98bf1136e26f44dc89e71c3e03d4126806d13ba276c4cf805705d2014c0058bdd0c2a12e4260860b19e6132c35183c31366360405583e507d60fbc31b806318d20e643b586c104e6341c2fd87c1010e262c3cc87ed112e081422080c107520f2c457855f06660e4418b882b02ea044c08c84110c360a7c0938125041e07ac0f483150e4608dc179408793ca0fac31b805307de015c0c98dc11bea277c6a282cd010e1e240c2846b1ab20c5c6b280f30ea6079c0f183868157034c4f28193136e26f44dc89e700da27744ed899f00ae0ba402989b307a610cc27c83030442018c09d807913bd018e05e822101a627940c98a6b00c601b44ee89db133e015c174844704a61ca43af841d0862026c23d81eb015608643ab800501ed020e06989b913ce082c4de89b913ce034c4f281930a0201b44ee808307be0ecc0d48053077a0c0c03c89de81ef14ac10e40e598d2196a036c0d31372279c4f1820b01a626e44f389e5032626f44f183bd13ba0c0c1ef849100ae276c351806d050a0ecc28089b7136618dc07289e713ca064c4f183bd06060f7c24889db07661404085862d01ee277a072c39102ea186c0d581af01ca04d2073c897075103963f688970c5a030429d83cb01ca039c227835a826b279c03c89de80c726e44f389bd00c501b65f8800b01ea2f7430a824d0972130406989b913ce27940c989bd13c633cc30584cb13b630f46e083df077a37546fa8e1f0aee3604129875f084631a45b4876b083a1e3413983870e9a196c67d89dd0caa)) (q (ReplayFast.packedGroup 6 0x41a5404592821e3c20940058aee275a000c9d5000a00044f080d1008a27644f1874513ca0fdc01f89dc808b01144de89b90e8a27944ec83f70c8e084c1de850101ca0d1407689dd001e115a076c9d9059a0e3c1f1861b034e0922072c4a5054d03464ee8005000227844f283df13c627544ec874507ee00fe4ec89db0d46267c3ab85630ada094c2184001800a00fc4de8d81021627744ea89e10e8a27944ec83f713c6111c4ed85bd0ab229ac44f800107ca14141d984ef0a5e03b2000c9e313b6267c4ec89d513c21d144f283f7012e01843608cf313b6112c5a98415187a04ec4ec8bf1035612e430584cb13aa27844f184470b7a15642bb81f1133e37046fa89e5136e26cc4dc8745043a0d6c3ca81030cd603943cf8d450616194c4a0893900022f7428b86ed04fe1ca43ee874d1a0e0ccc634825109a216841ca8b6901a103b60f080ec812f276c35187030b32015c021406193aa276c2de86a3113e278453589b7136601843a28097029a00ac320847b0ca6119439486d10721042e4f089d5000a01144de89b913ca0f7c1c9828b14d6227c3a289d907ee0ef4280830b0a82042c4ee89d90e8a27941fb83bd0616140424789db0d460f7c022889f09220b341c7865507c6186c2a381a70dbe0872085c005137226f44f089d5008a1294251410393c20fdc04c4061842e275201fc9dd000a27844f289d9060a26f44ea85c300c2040c1e2889f13c61d141fb847500ae0eac04c83eb08aa00fc43e8253012e05c410e410393c6276c4cf83050d4627543a2875f13b20fdc04c889f0205018625d8585069e0182081c60f0ee103b60bc85410439031e00380c681cb278c4cf87950cd60754329852481b712742568444812f025c4ea40d19a0e33cc5a989d50cb633ec1478d0f000e04cc063c5b51a9a06a40188688812f14d42a0851f09b101c64ea857d06a901862aa89d6807f276c3518115012e159c094821c800b00144de403d8c9a1f7419040318522054a003cd59029d00160028007007e12ec4ee400593ba276c01889e513b2001c00289e3060a0c9445a84508063277400289e500c20fac1f6803f000e277c19f84a513c60c143d7803113b60c144ec8325100217b2018c35d13b2064c217830513c2064c37789db0b421d7c1f280e513aa16dc4f183c508aa0c9444f81190bda1bc4018887701a200f40ba84830cd605dc491835305d900f601e89d880c3001c01f810313b900160388d4316a61054614813919e6276463482a9187a04343b58273072a27946e089df13c237d41c189dd00522f746ac800509be0a3c2ae82af137206a415e8d6100c23532038c9dd13ca00fc4ec8193000e26e429383ed07d60d7425289d5060a170c44f842f006203444f283ed07d611544f28193015e0d9413482eb00d6131414f8468807b015c180829f03c900c64ea8229011205ac29e81b70455001e01f89d5113e01c4003803113be0f641d4403193721294251880507b207f2003cb6900e2275444f8d81007e33cc4f08b53082a30a409c823b13ca37d41ef89b901aa03b44ef8d430f3226cc6ac87ed007a106c4ee8d07090a26dc18580c1066e0f2c5ee81970402132c4ec820b050a064c031805709f237042d6843908761ea4003822118d218b429d812f09a21dac0638031072a036c6ea807b022213ec20587090c76125c1ed83fb063903b64f28071007e26e425284a306860d144ee8515061a082c4ec407196a61054614813919e631a4154823b1bea26e403889d917e206ac100876b04e630f46188c47007e15dc4ed89e313aa227c4f0899f116a16840328d45072a35646e0814101da1b9c13f811d17ba14e44a087490216048a0a0ccf31a8a0a3c4f183c31ba636040a08d6d0cc22774683814280cb276c2e1889f0752103403280350f0501c64dc8c69007e27642bb8bf100e2351461e8c2916a610540d58c31188e04343b589e113c60f0c6e98d811ab21054614813919e60aa4139839516d237d44ee8d070bf6370410280db028207a46b682411add01c65a98415185204e467982a9187a04343b5827313b627946c089e113ba341c01485fb17ba0014030810503ea05a46a780708257036c164814081b733cc14781cf028101c61c181a0807f26f44dc89e5007e01c422181eb13bd00fe4f281eb007e2772067c5ff030500fe4f289df137201c4252833f0a4e0fac1f689d513be170c4eb8749113e175c4f0834105720d7429c89e513b20c144ef83c508aa17140578365074a09a417382eb05620b3c262826706ce033c23480db053e10f401f842f0b1e02ca085c79503a61f3a038c9d513ae1d244f289b913c2250429c889f0b86175c0f589df00e212941ef84a307260d0c1a2828b13ba2764085849101660c2c22b815b0b62078432a81510a3e087439683b680e327744f289b913ae2764634802913c2275c4f189d50b86111c4ed899f1a0e33cc5ed8b5317e209fc6148197186230f462381e719f6343c20a813904760804265876b04e60f0c6e9889f0e92175c1a08d811bea3514147839500e217e40698dc10cc605140c581c080e335146798b53082a30a409c823b17b6065c10084cb00e209cc1ca8b691a0e30f44f089e30786374c6fa89d500c235340d08d6d03da04ac6ac81b883d7275c26689dc8373053c0dc41a193c60f0c6e98df50f0e) (q (ReplayFast.packedGroup 6 0x275c4f2819d19e635644f18dd502da0f8c09789e102ae14dc3e5848b0c9a3474036808b0dce0104095413b916a1d7c26786b50d6605742e785db137a04ec0a789df026a0d241cb834708b903961478dc11ab20e1c052855d0b6a1a244ee817d08ae16ac07240bd87fa12cc0f24089842201fc05e8089094a02d40aa40e59ba603920b7c4f301cb039403040ed81da0182092c20d028501ae092806a80c304940304085810a275a046c08d13a9044e109811280930c24024416b897e0002002c00b000904a610083270c7103360668408824b0494094416997e22764005849e82c72fc44ec800b185209e2092c9b9024904b64dc812c80e326e40384131937204c2095c9b9025501564dc805480cb26e403240c79372031a030c9b900c101ae4dc806a82bb26e44f34079937201e20adc9b90621054e4dc84a2829f26e41c940d5937203520a6c9b90a4d05164dc86ae828726e434c41419372139209dc9b9048d04e64dc8498826f26e415340a18e7635641c1873080e7028403940b5816a0da2097c3e313c225040a840f9825e0002067cbdb0c2a153c5f885ae8193163406740498332012202ec05d13b1021614181930392071202ec05d060a277202ec9db1372279c43881370272017443c800113ce137407c832502760fbc04280c88277279c26e8193075504e626e839700ea0bc209bc191000103e64cf868b05e9017628c80110ec90136026805d01dd038e20184a5096e05ec20840b5816a03da067cc29019d00464dc89e7137a004400a83ef07a502361d6808d026e038a002cc290009033e39d80f9024d03362c384048017002c00040a78402029a019c0cd065200ca002c0cf000a078a067cc290f8a033c0f1410d83ee043202ac7890e760152096c9e11b8215ec096412f80162762032c0650f120f5c055805580aa00c409740718de613dc0308129024a01a40388de51bce15ec2ba85df03f504d63f687fc804b1d1c01241339a0e1862012ccf3004900fe2f5803e8263157434486f300d20494094806b09e616d42f5805482570a3c2c6855d0e761a246b08613057e19e40c2812a825f16d4344812d89e61bcc095c06100d20494094c1891379049e67980aa8247178c2ec888a82331e34062411586160f3a088c24f0f9d04360f7821a81f303ec07c80af0485042e057843e820b01c46e0857482071b9c26b80c481db1a24072c6f300d103462e68000818f129410581c2818b18043138616815f03ec0758276813315740188383013102ae1eb83dc8133351439d40978aea01c202acd5900a9024e20a81ab13b1020e4ec860d073501c66f781b480d737b409340699bda06d2032ccfd0c4101866fa813480ab097c0a74043872a053a01fc25f09bd009609885c0800f001c5f882ad080e276435485e10155001e04189d8800327744f2800113c227544eb8539000e1d1444f804500e21562000c9bd069600944068000804b276c4ec800703260d2c24289e301320f4c1f289e1133e025c01f821d00c100262c589e4800f26f402187bb13ba00044f086b901a2278c36d89b913b2279440680071b82064c2bb80091b0233cc5a98415185208ec5f881ab0402116468385fb186230f46238139099609cc63489db042208346fa89d509f210bc1f7805500d22f740ca827f19f607d43a5812d030200941c1806509ce04142da8d4f03e501a64ec819313b6267c11681b3061e0bec0ed859f0469010e4ee89d913c2000406889e30db6001c6e08577001236046798b53082a30a411d8bf10356080422c8d070bf630c461e8c470272132c1398c690786374c6fa89bd1372010c4ee89d913ca00044f086b901a2278c36d8211000e064c10689d5137a13e41f78055101a1bbc21789db133e28d42e1889f0a721d2418383410a9606cc0dd81bf03c2175c049816305f6088c28e821c80872f740ca827f19f607d43a581811ab204aa012cd45018d001e0048d8119e62d4c20a8c29047627645f881ab040200044f086b901a2278c36d84591a0e17ec4f289dd186230f462389db133e04e4265827318d2084410689d50b86227c4eb8bdb03d614e43a4830712820d04116827f1a8a175c0f38395040a33ec0038d0f004a26e43dd816f0056167c02189d7128214e444f834f03461814435815d043a0cf41c08840808726f44f28df509f20fbc6e080550b6a010c0d481a50d121b0439d8030804b275c4a087490a72227c2a581e102c608740d683b6801300044f289e10d7203444f186db13ba20344ec89db133e08441068a3513aa170c44f84dd01ca064c0d883d30dde10bc238848707d60fbc21d8055001227640c989db133e084410681d902ea12a40ed4009878a02bc192800908aa1eb40b58025071a01ac06281b7035e06f4129829900d2076c13281750906088c169817309f6024c1ac837b0489039606889e30002278435c86db13b6267c4f289d50b86227c4eb81eb0e920c1c1a085d7012621f44eb89410e9214e444f854b0a4607840b18373043a07740c583b703460e2c129867100d503464f2800113ba0d2c40680d1090a26f2068c9d5000227844ec89dd069608444f2880d13b628d42e1889f13ae07ac3a4834113be175c4de89d712821d2429c89e507be227c22e853306860f9c302845b0346171c1b9815d0c7e07543e887cf043a196443585be8003) (ReplayFast.packedGroup 6 0x227401e89b6803b00044f285ad001217fc4ec89e112820212007c163187a1844634876a801331a44f08021003a1b5c07d802313b600946a28dc102d2058c5f8805d01f230a46c083870012275c5ed8d0719e60aa42338d59014a16d4007889f16aa024c13f82010ed617ec3c4855d0d1205f40308c3d00d203240af400f9b8201746c08023003a0e1c010816913b6003c2d089d919e60aa423380251a8a277c01f8d59014a16d440289bd13ca0d141a180b3116a03e4683800917b618544eb80fb02c62fc4614835f05fe045401a811b026a0bf4065868902f615740c687890b5e029a01fc00f0b9e22d401289df000202444ed85a113b2277402b84a5016a26f401f89e300c6017400089db13b2277402b802513be03e404884a50d62278400489d7137a00fc4f1822d016a0ebc011802102d233cc1548467128227946838bdb0c2a00741c380fb1a8a37040b18bf11852360432c8875043e0954298814106e612c41b680bb1ab202c4037823f014a036440685b500ee04dc0aa85af027e1a22031c5b3061602b41b6837905f900fe4f283df004a277c25289d90922054c3b2880d0589002601289df000203e42f989e513b2064c25289dd001200044ee89e501f200944ef8091094a00fc1a2834300cd00fe4ec89dd00ae000401289df094a00fc18580ad06da02c41d1403f8002276c00785a100ba1d7c4ee802513be03e404884a50d622784223899f116a008c010816919e60aa42338d070be600741c380fb1a8a27946e08163185236041af8803137a03140a68c3d01be087c03c8d59014a16d40aa86890aba1e242fd876b04021694126803f0e6d00264f183df00c626f40048152806b27744f182dd13ca0f7c4ed89d900ae0c2c01a836f01720332031c02513be0d140ae403f8a1e0732007c001004600741c3800f00ba03e4614816317e22da404182010ed62784010801d0dae03ec0128d451b823604683812919e617ec3c4812b0b6a13cc6ac855d0d121bcc034806a801f008c00e838713ca27646e98dd507be277401f800d001e067c0ae403f9b8201746c0802517e22da4041816301f230a409480fb1a8a08043b58d0713ca33cc2fd8789025616d44ee89df01222784010801d0dae12946ac855d0d1200a42f980f3059a02d412d83ad101a056c06d80bc805337040be8cf3187a2fc404189db004a351402e80f91b02275c5ed878d01923584309819b00d201aa012c9dd00c601746798d0701f230a40b189d913ca00a412682010fda0e0c6e08d8100ae31a43b581290bf6276c61e803f067600944ec89e50052275c031830b07be14244de402593c615fc6ac807101f230a40b1824d04021dac4ec89d70aee2f743f68bf10afe2da43c68119004901c65b486890232054409a40258e96009201fc05d01f227644f2802913ae01c461e8cf31a0e30a40b1824d040231a43b585fb025215dc5ee87ed070637045f88d810796043c6ac8b690f1a04643a5803f004a16d43448135018101c64ec89e500ae0dac17d89bd000227944ec8c690052275c02980f905060dac031830b02661eec3dc8bdd0fda0e0c4f083b3077a01d421783eb07de278c0d3876504421e04187813b1ab2100c23080e31a8603c404084a101fa1e0c5b440639ab2341c02e80f91852058c4ec89e50052093410089d70aee2f741b587ed070637045f889e11b0233cc00080e7112e014c5b4835f18d21e341e5876b025204642fd803f0b1a16d40b589bd018a1d9431b8c3d0e9601c41e180250d1204d40be811300c6035406380610876071c03480a1033501c66ac8dc113b2278402e8d8113c637540638d43029e1a2403840258b1a17ec6ac8025013105ae6ac89d900ba279401489d7070637044f080f91b020fb410685f3031e350c0a78dd30d1201c20b2c11b13c505764de84f8806f00dc000414f93be350c147814e814302844ef40999ab2026204fc9d707ea18140ab809e82ab0f7c09a411b8236278204cc09902ca157208dc22d061d042e38b8160820b19e427b810500c1010e0528043070e0a3c27886e68183279406089bd090903f6683805d01f230a430a823b01fa08046e08d810ed604a405285b5026a1a242ae878919e617ea062c303002100264de8008810b275c2618084804b30a4062858d004a042c08d41338dde291c10440ab99e602ac6a2802913b9040e0818d45026604aa081c9e500522772064cc290a9e040c064405580ba36042c6849500aa0594098405d80ba279208ccbf10106275c5ee89d917e215dc08c405d80ba277c0b589dc80bb276402e828113ad019e1b18066827f080409f4151807e16d20a7c3830efd05364ed82190cc60b9209dc4a504b102866a180a0826b374c4f189e11b820f0c0b740978b1a1cec6b08613076219e427b8dc1012e018208dc11b013104ae6a28d59008502de264831905a102264ef85f3059a022410a408b98d21b9a037c0b700dd01b64ee83030b25010627185da80171d7c26786b50d6600ac6798c3d02760a2c2d088b51ab2173c4db89b302ba002c2ed89bd18d2279461489dd1a0e124402086ab074e04d2020c9df1a8a12940a68145026e36040ce85f3100a0d5c4eb8bdb0b0220ec1af81fd0b5a18541018b550476065c100854f02521dac2fd8205008601040e88663039a14c40d18151043a052c0ba81768083)))) (q (q (ReplayFast.packedGroup 6 0x4ac2da89df033a27746ac8299021e03fc0838c3d16d205643c680b308ae1d2c21f874701321a24008832305be04d2016c02d1b8201746c0802518d2058c07c8c2917e2002409e89e513b2064c5ed86150b5e04a400186e71a0e351410087c50c3204ac2da834f01d6278400e83c3001e33cc01a858d16aa026439d827f0d1205f461e80610e9601a421f810b033500b6004813d13b2277402b81d71b8201746c0802518d2058c07c8c2917e227944ec819317b618542d7812900061b9c6838d4504021f1430c812b0b6a277c0cf819d059a33cc2c680990d12055400e802513be129409a83fd027226f200dc9d913ba015c01289df0072006c4ee83c90006356463486e713b201746838009027a278400e83c3001e00946a289df1b82058c5f880f9185236040fb84c30f8e011c02d8bdb0c2a16bc10081290f8a186409585b5005a341c0018c690dce03e4614816317e2002409e89d909862f6c30a85af04021f1438e80251a8a1864094805f004a01746e08d81025616d46838d59003a33cc2c680990d1200ca016c02d187a043c07f8b690f1a1d2c21f874701321a2400080290572181c0c385d5051203ba01cc61b05f60a6408780ff020e2da40ac8dc100ba3604012816902c630f430880030f8a0ad41da8c690dce341c6a28619025616d438e89dd1ab20074679858d01321a240088032806b27844a089d90e92047a008c9e1001e007401289df01f20ae400083c1079231a41e184a513ca0cc418980350c0e00a40338010806b00944ef89f10baa0a24026403393b227944ee8d0713c20f0c01289df094a35146e08055026a14440b683fd0646203422b834502b500c60048d59006204f40b4805d01f230a40b18bf1116a2da4041820100061f1415a83b513b227744f28d070796278400e83c3004a35146e08d8118d21b9c30c812b0b6a00cc0368c3d006a0264679858c806b1a240be806100d2066c01a89d913ca002401289df094a064c261820b04ae186c000863700920ff41c7876502b500d65ed878d0e9610fc0938d6102c2184c6b68d6f10ae1284679871680673704012816901f230a40b18bf1116a2da4041820100061f1415a83b51a0e351463486e70e3a278400e83c31ba633cc02a403182d2017407c8c2902c62fc445a8b690106080400187c5056a0ed468389e1003a0f0c0128d451b82360433080310002276402e89dd079627940368dc11b0205a407c8c2902c62fc445a8b690106080400187c5056a0ed40128d450cc202942da8d0713c200741e18c690dce18642ae8689005227944ec820b00a60082018cdd318d21b9c30c871d0261007600e8661045e00646798dd5000600946a28dc102d2058c02e8d811ab231a461e86e7055218443e2827300860a3c2da855d0d1204b43608d07012d008e2318054803b002409e8cf31baa278c0078003004a351402e89e51b8205a40b18bf113b2278407c8c291b0231a437382a9003a006c20086d717b618542d782010f8a09cc14781030b6a13cc0768cf30132341c2c6401d82d233cc0008c690552000c3738009027a278c6ea800f02c62fc407c8c29054230f401186110f8a09cc018843f0e96002c5b4878d17b626f44ec820b13ca0f7c1428509003a2772018cdc100ba36044ec81030b6a00946a28cf3051e27944f080ab00ca00c42bd8689063204143098d591ac1008e4ec8009043630f40b48cf300ba279463482a900061b9c09e802501f2003c6a28dc102c62fc46148d8116aa024c10087c504e60a3c08185b5006a00cc4f289d90002064c20e8101004500ce5ed827f0e9610fc05583d700621a246ea805d004a35146c08105025a3564019403582d233cc000805d13ca276463482a9000603e4614816317e22d5404982010f8a09cc4f18009043630f415086e7004a277c0488dd51a8a37046c0803501522f6c21f819301e60a0c01c841d011a0a7c14c840f00c900d65b48dc100ba360400180f91852058c5f88b55012608043e289e513b231a4373800f02d233cc1548273020616d40128d45051e002461e80d1027a375408b80ab00621a240bf81610209002e02e89e513b2276c4f080450e920f7c45a89bd00160d3c396866f0cda143c08a865902461772019c0b713b9008e01289df05061b82010c02513be0b34040400f99e6008c4eb8001001e00844ee40239b8201746c0802502d203e46148163049a080400187c5056a0ed46a28023051e04ac2da80331a0e000c07c8c2902c6093410087c50bf600d4045858c806b00946a28551013100ce34481348047000c045402193b227940c9802513be03e42f983df003a0ef44de401d804a277c4f2880d061210840a2400f93ca275c4ec81930225000e004802513be27944ec82770002048400189d7032603cc01c89dd009e0d8414f80328007017408e8025001e05a40b18c3d0c220ad400e80031ab237542ff89e108de1d642788319015e35146e08d8119e609cc05285b509e6341c2fd87890aba1a24379806900d5000e00189db00ba200c00486350f3e267c278800113c217fc2378759023a0c6413b80af004a35144ef89e51b8227646c08d590bda2da44ee8d0708ce31a40528cf30b6a17ec3c4855d0d1200a40c980f3083a012c14f80328007278422389e113b608b4004863504ee000c10c8795005614c412a853f0faa) (q (ReplayFast.packedGroup 5 0x4a41478463014a157402a85b50d12374c0148915063e2da2002c2190056143c10f80d30a620d7c2d980210eca227c0448b5517b6027c61e827f028e18440028273051e02942ae85b50d1204d4011807b025e186c33e856d01d1004601289df094a27940098124801b3564008800d1a0e000c63486e701f230a40b18bf1001204f44f289d903262f6c30a85af04021f1438e8129004a067c4f0801d078635146e0801b0eca01b46e98cf300a9006e6838c6901f230a40b18bf1001204f44f289d903262f6c30a85af025200944ef819d033e0b34252815b004e072c03e800318d21b9c07c8c2902c62fc4004813d13ca27640c98bdb0c2a16bc10087c50e3a00944f0801d078635146e08cf300a900360088003006231a437389d913ba015c02e89e51a0e278400789db003a08b44cf800901f200944ef84a51a8a37040b481631b020034009801707da0834061821b187a18443e282b5076a186409585b519e6000415c89410b1a019c04c86890046186c0a581f900be055c18e83f505c614c432c826b023500364ee801b02ba006c01289df001a005403c89bc804f00944ef89e513b206740cf82cd094a10a42138136804727640b681348037000c6ac8c690dce341c4f0801d078600946a289e51b8205a40b183df1ba633cc1548c3d0c221f141da80228023000c63486e713b2277402b805d13ca341c004813d004a35144ef8dc102c62fc407c8c291b02004410d80c3003601744f289d901f20024008821b018608c44ee83c10006356463486e700ae341c09e89e1001e00741e180251a8a277c6e0816317e230a46c08193033e2f6c16686150b5e080409487c50c3204ac2da802d021e03fc0838c3d16d205643c680b308ae1d2c21f874701321a2409a83e105be00a41b983231282009c3f58537022100b60018c690dce03e4614816317e2002409e89e513b2064c5ed86150b5e08043e2871d004a086c6ac89e1003a0f0c6a28dc1005a2794004821b004a000c63486e71a8a03e4614816317e204f44ec819317b618542d782010f8a186438e819f069e356408687c7014601744f28095000631a437389e1001e00741e180f9004a277c2528dc11b020ae44a0809d044e0a1c108880d01ea0fbc4de833505b2050406b81310926374a016c1d702ce374c67980548037026c08780ff020e30f45b481590c22020c22b87c50252186409585b5005a1a1401b8bdb0f1a1d2c21f874701321a240aa801a805b27941f7815c803727944ec80c302b90046004813d003600b46e0805d1b020094634816301f230a45f889e513b2064c5ed86150b5e04a400186e71a0e351410087c50c32) (ReplayFast.packedGroup 4 0xaa400186e712820f0c0128d4502c6360442f8255187a0dcc30887c504e60392008c0111379004e0b48cf300ba31a415480030dce278400789db003a2504002802513be00340478661045e00c46ac899f094a35146e081631b0230f430887c504e60a3c052855d0b6a1a2409a807b00261eec069853106be12c42df81490f921e2c10e40139b8201746c08d59001a19840128d4502d233cc4f2800118d20aa4001816313be129400289e1001e276c00e8031137a004c0088c3d0c221f1413980a50b6a1b9c147855d0d1204d400a81430d72267c1e1811b13ba341c2cf80c5005220d45b489150c51004e4f0800f13b6007411684470c5e00c44de89410002001401289df001a023c117899f094a27944ec821f033e014405f811b0cc627742cf829309220c24342883505fa0f94404803b06fe18ac103878b0f4d00460088020800b0034330822f006235644f0800f13b60074116800300ba03e401289df094a35144f28dc102d2058c5f889d91b0220141a28343016633cc0008941088e18bc63486e70552001402e88050062278400789db003a111c00189e5000231a43738cf3004a277c1a1834501f2003404786611ab2267c1e18009094a35146e0816317e230a46c080dd0b3e20d40ef89dd1a0e00bc0338bdb187a185430885af0f8a))) (q (ReplayFast.packedGroup 3 0x2fc46148005113e2d54049854f187900164de800d01f200140018bf1185200444ed875f004a277c2528013004a277c02e80f900020244001800913b612944f28c29069e19b432c85f113ba0c2c08a83ab13c60fac4cf80670b0200bc0678c3c8027010426781530d6a0592008cb690106153c61e400f800603e4614824d0a9e30f2003c00301f230a42e185cf16aa2da42e68006801b276c01289df094a0884108811b02a6278a002c00301f22fc4614874916aa024c2a78c3c8007001400689e1001e276c00e822d0002004c32c821f0022007c00c805d13ca0fac00b8015001e27844ed801d045a19640b48cf318d2) (q (ReplayFast.packedGroup 2 0x278c033899f0b0200bc06740058002001c01289df01f202440018009094a27945f889d913c230a40078941000a087c33787bb0a62034c2588059187a153c049808316aa2da44ee8749113e26f40ea804103c2050c1b9802f00fe092c1b380f70b5e04240708615013a01cc0438bda800b000400380f90006) (ReplayFast.packedGroup 1 0x34b000600244ed80f9004a277c25289e517e230a40008091000a20141a28343187a153c126809301062d545b4800b13ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800040008806000080040000000000000004010004010000460000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800040008806000080040000000000000004010004010000460000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800040008806000080040000000000000004010004010000460000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 54, 58, 76, 86, 100, 110, 174, 187, 205, 206, 215, 219, 234, 251] 0x800040008806000080040000000000000004010004010000460000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
