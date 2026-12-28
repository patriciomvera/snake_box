import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021842f859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ea1d439835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb8569236)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1b42682d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1161ef)) (.fork (leaf 0x19623c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x124898)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f23646b859)) (.fork (leaf 0xf21a433829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x104a07) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc8589310)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61d439853) (leaf 0x114621440))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ea2e45a895) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x16a2644a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe3dc024e)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x6a054)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1101e9)) (.fork (leaf 0x1021e43b859) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d639c728e3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61cc35863)) (.fork (leaf 0x1762d4598a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11018f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdd5b3364)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61bc3582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3945686d)) (.fork (leaf 0x12622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x122894)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1e61ec39833) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe95cb252)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe619c31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x7)) (.fork (leaf 0x15629451883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a472869)) (.fork (leaf 0xee1cc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbd5732e4)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c456831) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1ee3d479873)) (.fork (leaf 0x11318d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdb5af24a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61b43582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x420740c815)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x121812)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe65c5388)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b452825) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc4d82302)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16228448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe05b9370)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b4558a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x123896)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de39c638a7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb4561234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xed5d3254)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3544a855)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c828))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023e460881)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21dc39837) (leaf 0x13a844))) (.fork (.fork (leaf 0x103145) (leaf 0xba56d236)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be36c6b85f)) (.fork (leaf 0xe21bc35867) (leaf 0x133836))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456891) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023c4768e9)) (.fork (leaf 0x19a2b44888d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd95ab248)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xf61bc3686b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xda1341680d)) (.fork (leaf 0x1111a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xca58d240)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61dc39853) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x128820)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 7 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ce19c23827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13c848))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc357f23c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x108a0f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdf5b724c)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61ac2582b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x15a29416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x18624c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd1d9c336)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d239c638a7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb255d2b8)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x112a23)) (.fork (leaf 0x13225c4a889) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xeb5cf252)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe61ac31823) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x5702e)) (.fork (leaf 0x1c62cc51883) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239464869)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023846f8dd)) (.fork (leaf 0xde1ac2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdc5b1360)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61bc3584b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2022043e879) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xce595242)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61cc31853) (leaf 0x118629450))) (.fork (.fork (leaf 0x10813f) (leaf 0x1de3ac678cb)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 12 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646b899)) (.fork (leaf 0xe21a433849) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x14620c11803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d638c5586b)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc6d8623e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d639c71863)) (.fork (leaf 0xee1d439863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16625449883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe2dbe24e)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1141dd)) (.fork (leaf 0xfa1b43582d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x10d1ef)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xd5da4246)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6565234)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xeedd63aa)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021842f821) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1d42a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb956b236)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c4568a9) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd85a9248)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a433849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021f43d86d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x120890)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xea1cc31853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ea2d44a835) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1161f5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe45c124e)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x73066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021e434859) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11e88c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e440879)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11718f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12689c)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1181ed)) (.fork (leaf 0x18622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd159b244)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de3a473867)) (.fork (leaf 0x1e61cc31833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x104159) (leaf 0xea5cd252)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1c61cc33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x4e01c)) (.fork (leaf 0x15629c51883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11d80a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1de1bc35867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x10e1b1) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e2444788b) (leaf 0x142854))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdbdb035e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61b43582b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2022043f879) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xcd593242)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3ac668cb)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe75c7250)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 8 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x11620c05803)) (.fork (leaf 0x10f1a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11f88e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x12e25449883) (leaf 0x145683504))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x12789e)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xe21b43582d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x104139) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2c45688d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c6786f)) (.fork (leaf 0x19226444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xd4da2246)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb5563234)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x110a1f)) (.fork (leaf 0x1b627c4d893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee5d5254)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd619c31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x5)) (.fork (leaf 0x1101a1) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1dc39867) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbc5712e0)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21bc3382f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x20230440841)) (.fork (leaf 0x1e22c456891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023c4748b1)) (.fork (leaf 0x10e18d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12581a)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1d61b435863) (leaf 0x130830))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xcb58f240)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe5dc4250)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021c437851) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762dc598a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224447889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdfdb824c)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0x106605262))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd2d9e33a)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb355f2bc)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12a8a4)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee1a433827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x5d03a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x106a0b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x104147) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x16e2d459893) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdcdb2362)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x4207c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x20220438861) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xcf597242)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc29833) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac728e3)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x129822)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21c434867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x102a03) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc758730c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ea2d459835) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16626c49883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xe35bf24e)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1da1b43584d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1121ef)) (.fork (leaf 0x13623c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xd65a5348)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d439835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11b806)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x12b8a6)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021842f851) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e26c4b81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb8d6a236)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1da1b42682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1181ef)) (.fork (leaf 0x15626c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd7da8248)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21e434867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x19222424809)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10817b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120810)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61ec3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2d452895) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10f1f5)) (.fork (leaf 0x1aa2644a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe3dc037e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x72064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1111e9)) (.fork (leaf 0x1021e43b839) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11e80c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023c440871)) (.fork (leaf 0x1762d459893) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11518f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12681c)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x131832))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x14622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd0d9a244)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61cc31853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb0d5a2b2)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe9dcc252)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe619c31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x720d412815) (leaf 0x87)) (.fork (leaf 0x16629451883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ee1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbdd742e6)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be35c6785f)) (.fork (leaf 0xde1ac3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xa213c2684b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2444788b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdbdb024a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x121892)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc29833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x17e2dc53837) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe6dc6250)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11f80e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021c428831) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc59833) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe0dba24c)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43584d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622b45288d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd45a1246)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de39c63867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb4d62234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xeddd4254)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 17 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe61ac33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x20238460881)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10c145) (leaf 0xbbd702de)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822c456831) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd9dac248)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x10e1d9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1131a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021fc3d877) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xcad8e240)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf61dc39833) (leaf 0x13683c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1288a0)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc357f2fc)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62d459893) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16224447889) (leaf 0x143856))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdf5b736c)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x18628c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd259d338)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239c63867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12a824)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be3646b897)) (.fork (leaf 0xee1a433847) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x5b036)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239454869)) (.fork (leaf 0x104177) (leaf 0x13b846))) (.fork (.fork (leaf 0x101147) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023846f8d9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e638c59873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdcdb224a)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2022043c861) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xced96242)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61ec39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239c728e3)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe7dc838e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a433829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1d632c5586b)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc758723e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1d439853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16625c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xe2dbe37a)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1151dd)) (.fork (leaf 0xda1ac2682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x720dc1a833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1101ef)) (.fork (leaf 0x13623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd5da4346)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1d439855) (leaf 0x139842))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb6d66234)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12b826)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021842c851) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x720d419825) (leaf 0x2023fc60881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x102145) (leaf 0xb9d6c236)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10716d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b454831) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c4778b1)) (.fork (leaf 0x19a2b44688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd8daa248)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a433829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xba1340e80d)) (.fork (leaf 0x10d1a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021f43d83d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc9d8c240)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d2394718c5)) (.fork (leaf 0x1e61d439863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa25449815) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe45c1380)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e42c839) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d459833) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12223c46889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdedb624c)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x105603262))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7a0d416825)) (.fork (leaf 0x1762b45582b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd1d9c244)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1e61cc29833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x110197) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xeadce252)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe61ac31843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x5602c)) (.fork (leaf 0x1662ac51883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a472869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11d88a)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x1101b1) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e27c4888f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdc5b124a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61bc35863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1da3ac668ad)) (.fork (leaf 0x2022043f871) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xcdd94242)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61dc39833) (leaf 0x11862926c))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1be36c678cb)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe75c738c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12620c09803)) (.fork (leaf 0x1161a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc658523e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62dc59893) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13625449883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x101153) (leaf 0xe25bd24e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x10e1dd)) (.fork (leaf 0xfa1b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd55a3246)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21d439855) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb5d64234)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17627c4d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xee5d53a8)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd619c31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x85)) (.fork (leaf 0x14e29451883) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1dc39837) (leaf 0x125643274))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbcd722e2)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21bc2782f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xba15426845)) (.fork (leaf 0x1622b448831) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10f18d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12589a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61b43584b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a453889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba14426845) (leaf 0xcbd9031e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xee1cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c678c7)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x115195) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe65c5250)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 7 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc4581300)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c434851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762dc59893) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16224446889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe05b924c)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15224444809) (leaf 0x140850))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x123816)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11a804)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b22e44c889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xecdd2254)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ce1a433847) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x6704e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10e1e9)) (.fork (leaf 0x108177) (leaf 0x128649276))) (.fork (.fork (leaf 0x107147) (leaf 0xc0d7a2f2)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde19c2782f) (leaf 0x134838))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10d18f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdd5b324a)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da394668ad)) (.fork (leaf 0x20220438841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x122814)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1e61ec39853) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1298a2)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23646b899)) (.fork (leaf 0xf21a433849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x10317b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xc7d8830e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61d439863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2e45a835) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe35bf37c)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21b42682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x114a27)) (.fork (leaf 0x15623c45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x124818)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb7d68236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc778df)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x10415f) (leaf 0xf05d9256)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28921ccc39914350f8e10e825a87bf2874332871c85270a4c50e43d1943e0e24548838487130e2450f43c38d62289a1dfc29b0a510ef63188a22814302842f18a1a853b2874165829c87331ac41cc43b7853a28721dac4ed144d0e7e19c833504790e7650c815309260b7219dc33d06750856411821510510e6650d89d90dbd0e360a9842a86ff286c0a3824a86fb287415281f305310dee13386230cc2186a1bcc1e505390dde3bd882286eb0a74542829686e720ac568882886e306f450c436f942a024c15280d886bb22ec45e823e86ab2754513435390fa2214519433b867608f21a8ca1b0a22027c120434f821e0444126434d813e276450d434b942a0fb404480d4812f28541f6809701a90d261d983b104790d1e1c7839504990d167618ed285c70b8c683433f85c63412199c2e31a050cc61718d00865f0b8c67f40f581ea3052196c0f518250cae07a8c10865303d4607432781ea30320abc157180d0c960ab8c048647055c601432182ae300218ec15717fd0abe1578be886370abc5f34319855e2f9218ac2af17c50c3e1578be086170b7c5c4430985be2e1a183c2df17090c1616f8b8285ef06bc5b342cf859e2d5a17ac2cf16a90b6e16d8b4885c30b6c5a342bd96720b8415e8b2a85e70b8459342f194261e12177ca130bc90bb6509859885d7283c2c542e994220c6209dca0d02750156508805485cf285401f80d485cb346c3c18d1c85c733ec0008cfc85bb06e450c42c994320b0e0288a1e857f022403f42bb917e230411f42af97ba099c5ef415797f62ff40aaca1902aa055c50d864114490aae5f58a6917d90a8e60b8c190363062450c40f5981209ec60540e581ca2ed2005c00b178a2ed40d8800b05820b7c5e280f516f22e245cd800b178e2e945d741b1971a298c5c740f5976a2dbc52d8b7080170b8c07a82df17160b045be82dd16da0b3c5ae81b105560abc15d82bf0546002c7688ecf15d9002e0058afa85470a8c58442bf85862c4a15dc2bf16410abe15d8b3085570aac5a041b185922d3a07ac2df058206bc16782db173e2e845c68b8f17122de45bd8b6f16d22d5c5a480f5057a0abc5948b2b164a2c640d88b1681eb2ce407a8b3285c72e945d942e185c22c5412e8b1685c30abc58c42df96fe09c45c042c1835e0b745b541af85be0b8416082bd055e2cec59e8b3516522cac5928b19035e2c5a170c2db16950b7e1678b5885bb0b7416d82c916990b761678b5a85b72d0c0018b44859f2d441308b5285930aac1608b3e85570aec1558b2e85770afc15d8b1e857f0b0c15f8b1085870b0c1648ecf1d9a2baa164c00b15f10b0e1518b0685830aac15e8b2c85570aec1558b1c85770afc15d8b0e857f0afc1608ecd1d962ba2160c00b15ed0afe1518b04857b0aac1578b1a85570aec1558b0c85770aec15e8ecb1d922b9a15ec00b15e90aee1518b02855f0aac58582af05763b1c7628ae28577002c57842af85462bfa155c2ab055e3b247638ae4855f002c57942ab96020a8e5088afc80172834577400980122aa400542a180122a9c005429b80122a94005428d80122a8c005428b80122a74005400780122a340054005800a290c003427b800a29040034271800a28fc0034003800a28f40034001800228ec0014267800228e40014261800228dc001425d800228d4001425b9426283c517424d94222834516423f941e284c515423d941a2844514423b9402002a11cc9f7001508ce4f6800a845f261c005422d930a002a10fc89d001508763cb800684371e4c00342198f22001a10bc78f000d08563c6800684271e2c00342118e9a002a106c659000d082e32a8006840f193400341fb8c2a000a0f1c60f000507862f78006836f17ac00341b58b5e001a0d9c5ab000d06c62bd8002835f15e400141a5800615ac00041a3800615a4000419f8006159c000419d80061594000419b8006158c00041998006158400041978012156c005419580121564005419380121554005417d8aa200220bcc54f001105b62a6800882d7151c00441698a4e00220b3c52100110596203800882c7100c0044161880200220afc33300090576198800482b70cbc0024159865a00120a2c32b000905061948004826b0c9c002412f864a0012095c323000904a61908004824f0bdc000412585e60002091c2ef0001047e175800082330b9400440ff85c6002207dc2e1001103e616f800881ef0b7400440ed82d60012068c1690009033e0b38004819b059400240cb82c60012062c161000903060af8004816b057400240b382b60012058c159000902be0958000815b04a400040ab824a0002054c1230001029e05a8004814b02cc00240a38162001204dc0af000901f6056800480f702ac00240798152001203bc0a7000901d6052800480e7028c002407180fa0002037c07b000101ae03c800080d301d4000406780d60012032c0690009018e033800480c30194002405f80c6001202ec0610009016e02e800480b3016c002404380b20012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x170e51286cd0d9223e203fc261010e01fa2e0c2610172027c03f45bf942e254c318867e8b7b26bc51144c584a204dc26284be8853099c21444ad9436051c25645bb866e287a1bcc2050e850b5e10282d685332874152837883f7018c02d810c835728740fd8a73053106a650b81a914ce06aa0f1c1e3142d108e211810a816f09c405b44f189e2289a274c4e9144d13ce2798a26885710ac51245b98dce286a2dbc6e3143516d63728a1a8b671b8450d45b18d02285a1e3c3c7144116be00087548b5b2354511454991fa2892150c2a10a9116ae06c8a148b531c6c50e45a78e2e2872177c0a105dd0be600082f88b47099c09643c5878a28821e4c3c914410f2e1e58a20879f0f3c5104409851610221e6c3cd14411686130807e81a7034c50a40dd81ba285206ac0d51429035e06b8a1481b7036c50a459f84ba00ba0dfc1bf143116762168a24886b10d4512443388662892218c431144906ee0dd8a188b3706a450b406d800601b22ccc1551426190a2cbc2670c3509161228a1a848f091c50d42438486286a124c24914350e0e1c18a1e8b2b235c511459391b2288a2c6c67d142d162e33b8a168b0b19fc50b45838cf2285a2c0c8db144515fe15089f887170e2c50f43818702287a2bec9a3144d15ee4ce8a268af31c7450e457791a2288a2bac9a5144d15ce4d08a268ae3267c51344eb89d6289a2b7c29914390dd61ba8a1c8aa709842df443f8e3e287221cc71914390c6638a8a1c801300242a94307887210fc51842db86320b6c5e98bcb1792045c50a42db860e28545d28ba905b62e3405f8b8e8adb33341598cca8ad736fc22d8dc0834f069c50b456986820d0c11e45679432060c0a682dc8acb2154569885a8a7f14fc59b452d8a5a3a5a2b1c52d1d290c1e1838bbe8a4f149c5b142a7854e2dca2b0c9671285157e738896f1ce50e5e6b783971ae1157664f86f31941156e10288890c1204122acc36302820d922abc7b910ad1556670820519bd15466568caf193e32846498a891915153e36f8a1a8a9b285406a8a5d01a5152e4ed89d5144a0c4c21a45478bf61c522a2c7270e2d150e0a98432885f0dac5238366877b02ac05482dc8383070450c4387840a286424f805105b90c260a78a1885ef285406e8a4701b10b7e4ec89db05ab286c1278248858312640ba8470855f1984334823e855727cc2c6420585aa2862101c205040608f20d7c0c9090d055e1ed8a2082730e1c50f40f58cd619b411f40e5885e2892070c25d0b09032609c83bd142d002e155854301ea055c1678bf9055e0c2417b800b035e0b0416f8bd917922f6c5c68ba501c22e345e48b5f01922852070cb6716f603945c68bc901c22dba072cb8916ee2e1c5ce8baf01ca2f0217bc2f7172e2e945d64309974a0c245d78bc300162f6a2a1c2a318450aae61b8c350a8630941558c268a870b3c5fa8325065a0c6e1518c20859f0c6c2a1830717860b3c1848bb08a872f5c1838bbd176a2f545e58a6517910c1e1678ba517590b6e15e8b92859f0af417b8b98857b0c1c2a18545059e0b6c29f82bc8a8b149c5b24543854e2dd229fcb3300a62cd2003cced000e33ba29ecd29000a34aa29dcd370f7234e229ccdfb111237e2299c5331446399c4b08e688a67285c73384831cd114b65118e9309b23a42294ceb305423ad2185cebb00123af2184c2f7173a0c2c15382c116f10bde18485290a4e0bda294c2a716ed149e5af8a15012a2d82151cc17054628743378c1885cb287c68e8d1b05ca0c5c5124525811a2852120c2411435148e513839913390a9e5b780a116e106f666582a7199906e650c81b9016606f2109ca23042e084c468452182aa028436d8240875f392c21e8e4c874b0ebc1d2824c8497092c50d451b80e601dc1124515814e026c112451389b2288a277c4ef144d140650f8347049a011c1e844f9944e2754459899c89db22ac456823e89c719ec50b41b18362199c50e44d99362140451344cb83ce07a411e42b38e5e0acc50b44c788e611dc51844c594ae08a20d6ca17026e071c0d644bf84a204dc11544bb869e093401c80de8973140c12a8226896b0adc06c405380a6286220bc419082e08f223cc47508f228c2259ca1f070e29341c544b1868e0d92257c8d314450f8e41683e3104512b612882488957090412380b50937094c12644958e5e28541f6848d81260352245ce4b121e3932244c9510f4224fa243c22514a608a2242ca1d059605c41ba447f886a29b42174469821a096c002834e88cb286450f840309320fcc1c081b9025602cc1264463943a197c35c871688c327544ec8a25073a286a22fc79f047d116e421883d04b5116653581be88af22dc45a823e870b0e1450f444d98a631a2225cc9f04ae328214ac82d156220aa0fdc2951439078e0fd81e2886f197c214c6250c35109e51289d506ba23f2146ce7b051a39f21f1c1b707c5108e52c8106884336446d3441d9c0e0a2c70444019d3a100220dc2cb020d101e54d84f0880b1ba450d431f89520c7a201ca1f09320e1214dc29b1d4d100614d8ea4852f24244838a328527287414b8a7d05250ffe332894287fb287c24c838687e7286424c837085373a8414d8ea287d71aec35c823e87331adc35a823e846f055411b839887d319944a141e383c619e20e1c1c314310ba617483e58f06)) (q (ReplayFast.packedGroup 6 0x62449f4485943a02f424244a38946124c4a241179796045c5e446e78bea17e411f437b847e115c31f837a8dcb013437046e39152269a370c0330b3d11c62498470852728740c382cb05251b7e18982f88dbb31340ee8c4e8db7327c37b8ca08db3316436bcc3b06410af65d282bc8dab00fc06a46d398760bcc50c8c5b18ba1b2c6218c2505b51b466a68d628d9f31343438c4e8d9b392c48d8e4c80bb16ac02e80d48d9731340e78c4e8d9328940728a91086518a650b86290d0e1612363ce2d1c7d1b1637c825a8c3b31d463e42af855e1872361cc9f0df232820f7c1ef03e208f2360c09d016d1afe02281ba8d7b275428b8a248d6b0d3c06d41b7905a06dc411461d8c3a165a33cc6eb0d69048650d86ed0cf104765e58bc9023a048412646b78b2e08fa35ac6f114651a9e6db8dcc810302042d0469d9a120c0c68541b58b0606d42c24697855e24fa34ac15704991a3673884a31ce51a26183824c890b287415484848d0b1bbc12d468398fa324a340c68f0b1519fe27f84ea8bbb17742a943038606288233ec47b007a0d8a33dc24514d6091a33cc63d0b71156650b85590caa166a33bc319157a16a214bca2314660a5c4ac85948ceb0b1414f46738cc6197c11f44159186289c20a88b9144919c60a785a28cdf197c214421b8b26086c257466d914a229c11f46698eb616ba333c7270cca1c8221fc18702ea285c39381b1087d1986485890d04b519764d785708353285c0e5803b0351116650c845906e1136627f84d90ae1123650a82b10919196e51384ff03f213ba0ffc20103fe08f232cc205058a0c6232bc413082208f232ac1c703960932329c093078d11fe23f8a2489b313645114651806a062c2cf464f915e22c411f464d8f6e21521f7c3ef1441192e50a80dd14aa035a324c08f0b55191e7148e408c8b38a471e43319c3637bc19846439b8a37622f5cd9b1b6917a66cd8dae8bcf35d46c44007800e357a2f2cd491abd14ee6a48d64865f0cbc29d45e3994a32ea2edcca51981175663c8c8e8ba331e464a4327864e31a2151c2a31889173e6158c448aab0a8c61f4321985630fa17ac2f50bd6371a17ac2f50bd236c217ac2e50bca3672172c2e50bc6362a172c2e50bb635da172c0070aaa3582003c2e505ea0c840038d1085cb0b946a542f58b9e0bd42ea8cd28b9f17342e88cbc8b9b172c2e78ca68b9717242e68c908b9317242e58c7a8b930c9c2e48c6a864f0c741938c54863b0a8c18e8c40857f09840098349057d0a8e18782a3185916960c38a1d02ea06342a28a16805f003c006825d009a0e7c017443784ce22c435c8436846f028410282368b231d242d24541912e21ea299c97f0b2114b64f486488a5327d44bd451d93ea1e22254c9f50d2d0b864fa85e680af12a402b413f8a3a04fa13ac54104e90af615e8bb905c214cc5e8430f857a0c3c2948bba851b0a3429645f1851a17c22f6c5ed0be119067248e588c77391c72c46379c92395a31ace471cad18ce7118e368c63388c71a462d9bca0cfa310cdbd1ba5187e6dd8dd28c3736f46e846199b76374230bcd911b5118566c98da88c2735ac6c046119ada360a307c32b1aa914f629e8d5685c7331c171460d99920b8a305cc9d1961182664d8cb08c0b3274659460398e23212005c00b18c117de0058c5e857b17dc15e8b948bef2e445d5430b9d560c2a196cea906150c967558eae86373aa475742cf859e3122179c2cf188d002e167800b18950b6e1798c2e859f17dc18d832d064a0b6c1678bf68bef0bcc61945f385e630c2185cead06150a6e74f829a8a5b3a3c29645f19d1a14b22b1ce8b0ac517be7448562851b399414645ed9cc60a3229fce610a7d14e672f853e8a4f3974293433f9bee0cfa199cdf5066510766f9841d0a72380220ec41d1c1d17ae6d685e99b3217966c385e39ae6176e6ae855585ca351a195cd17065514f668c832a8653345419443239a260c8a29dcd0f06410b96003853b0a7a34341728d1e8a7b14f4696453b8a7634ea171ccdb05c50c5666b8314860b3354182432f99a20bd2003c5d5065e001c667855519c5001e0038cf08bab32e42e8cca30b9f32342e6cc770b97319c2e4cc51064f30f418ec2a318510c3e5e782e0854714cc1518327063a2fbc5e6830e85470a8c60d4533976e14a65c88ba6854f2c94153434596460a9a185c345061614a475c430b86163b021a2c3450a6614a475b453386163afa146c28d1cf214cc737428d851a3a0a29fc53f1cee14cc736453f851a3a02293c5271cea14cc7354527851a39fa19fc33f0a72381219fc41d1c250cce19985391c050cce20e8e1086630cc429c8dfe86631074706432b86560cc41728d26866314f469a432b8a76350a194c32906560b94692432b8a7a34ca194c53b1a810c8e191832905ca348a194c53d1a610c8e29d8d3e86430c8419182e51a410c8e29e8d2e864314ec69e42e385c60c842aa8cea8643001c67c4315867e0c542aa8ce8862b001c67b430586660c142aa8ce6860b001c67a42f586620bd42aa8ce485eb001c67942f385e60cac16d8bf306450bce1518c1e85c30b841948321062a2fc2170c2a318390a9e18282a70a4e0bd417082f30a7d171e01f8a148b8b28846f483ef1bd50fee1fd8a1e88d3178405085d908d112ae2558a1a825b099c0c1814d0259) (ReplayFast.packedGroup 6 0x1ebe11f87b510a91ce639c8a148f5b37546ee841d0ea638b471f8e4f0a7e17bc20086f88f57056c1264229844601f411447a9943632242ae87a7992632a237aca15174a1bd23d0c751066637846e68db71b46363c38046c1869e1b0224dc25109351e7650a803d0562034a3cdc82d1056028455880b704a6286a215c42b026a10ca2a9c5df0aa50e1e18483868f330ec417f83350dbd0c1e50e823f07d617f418c411382260454183834e8aa332bc2a88c8919251e5e44385648f2b079425c46db87f61592361c6db0d86096a1f2ccb7052232d218bc31707c90d9e1b38a8f06c91db605c80bb047902be26f84c3015e28543b647938ea238c2394c49905b915fe394895b0afd1e4654783ca8f1f2894249842a8f1b28942498432888b11144878a248f0b17fc2fe823e8f03040c52e81048ce3060c3384545943a17fc2a2477f819215da3bec6b10eef27644d3477194420f3c52a83c88b771a9435885ba8edb28841f68093079515160ce81990a8a28722a7c73b0a9d1d3602884028d6b0fbc42b40af815e28821e0ca19078219a650f8a19009212641c2806707e516fe02384228b77136c50d4095812a28520d3ca1708f6069a2a2c7270ce6169a0d3c03d034d12c619b84b089b704c41288486889f00e438240af815e287c24c8a1888931dec2d740fb935e269a057c0fb0eda14dc29585310986136c26684e109be02ba1ecc6010ee203da057c0af0b75091650d824914b209121e9ca19037e292c0e0417b82660ac411140af815e288c50b817b0266168c3a68223056228521e0c05108c904661f6867c815f287405785ff04ce17f411f8a151446193c08c83ed05be1ed42d742df86060f1a16ac79f0cd104663bd877d144a0c2421540f7942a00e41f680da815f287433280af0d4a1512057c0f7143a1cbc50a82230ec602bc055811902b61ddc1f687608233093416a8a1902ca070207bc0f702f604cc08c85a281ef287450c81830cca04642d3843901ee168c3588205026209240e08a2302d20b542df824d03be0b7a07fc8550c9a03fa16fc3d314610b56033805f0eee0d941e08366823302a450e86650b4e1ac450d812d143103fe3da83ea815f02bc0548785056e088a07dc76d0a6e14ac29884c309b6133427084df08a2113c22480fb0b4611ec50e813101fe180408c8a1d142a180408982ad05ed046650a83ed0f1a0f1c1ec835b0d6903fe2d18131142e046407f8a228233168c50b8a1902ca07041de805b049a0f641e984c681ff287407b8677040a168c09882df01fe228c3c040ff943a269c33b89af040a070408c80ff044d03de35286b114360b5412780f7044d010e02f8043037d1c6639780d3007228520b2ca1d040a0b3438c867681f702a407d874d144503ee112822302d202d407d84c702ca05841e9824d1432011420147778aca0fec50f83850eee011c3bf478d942a11cc26383ed0ebe0f4c06d878b807209323c4c3ef078d1e1e3cf85ae8f0b1d3451147838c021dc406e474d815226bc50e86a50e9a269c4518a25029e28623c0ca19040a28941848737038210ac02d877f825e09323bcc2cd05b91dde50f8139149a0e2a3a6c9d913aa1d323b9c8a313aa269a3b8c11114291d36512874d14351db60498a148ed70bfc11e45f5820e01d408145dd8bea17723b4ca270d7a15ca3b3c9d70af51d964d78a228ec7088c06582268ec30c041b5475f82260454518475d942e18bc4a985828cb7289c3ae84190cb6105a3aeca2709fe13c427981f70691196e1a4865a862f0c5c50f46f5822e0c3a369c4ff078d1a261f783fb10bd02ce512842b086a02cc344468d8c9e19a2316c55f0de90b6e2af8c3b1432285c61386cb05b6310c62b45c58abe1b4a293c5c50c590cc634685c506610d161a28526883b171420e45f38abe17ca197c69d065d0c8e34e83228b9b157c15385cd19810ca634e83288c1f1a7430742f38abe0bca3acc55f05b50a8e153855f05450b3e2af82ce800f0a9c2af869d000d0b962af869d054e0b922e5c55f054e172a2aac2a70abe15523aac2a70abe173465d43278abe0a9c193431d8abe0a9c18e430f8abe0a9c18742bd8abe0a9c15e45c98abe0a9c2e48c948c07002c30145ed868a17b2146c345051917c61a285f08a7f0d1429f4539868a14e2319c68d0c6518c6346863086671714199433f8b8a379c19f47538d1a387a3a8c68d1c411d3e50a8111006e03723a6c1510b451d2e50e82c705311d260c0818504791d1e512874382a609223a0c44b19591ce606d8a450b551cde249814f05b91cce0a2824c8e6306ec53a81c28e5700d406a4723993e09bc650471f8d620f7a38ec39500720da238dca270d6227642bd47198d62286a0d5ca1d054a06aa38bce531caa122c71d8e3e8adf287416380bd0add1c56153855f18760c9a389c8a90ae91c3e1b2870b87220e4c5184709868e0c441c54705942a035c52980da8e070234129822a891b285401e83ed09191c0650f83971af91a2e62686cb0d16285a37fc5b31582153a223c90f088e289237ec499094e1e8c4a889448bef024c50a400b8abe17dc37e8c390df61bd400546fd85e6002a37dc6cb18491a3670a84151c2d157e5f580c917d90d162af8a250d1a2862153c2a70b8e0d1237cceb106151bd616d82ce8de7124421546eb87ce0fc451846e9830e))) (q (q (ReplayFast.packedGroup 6 0x13040128053142e299c03d83ef0a4a1e720d0ce25021a356c50f839718ea180c3918609037a0b8c30786130842186429386310b8a0b6c6378c6d190231f464b85511926330c6548315197e0ca41828d510646359c16c417982f209fc13b85f482f301ec0398105050a042a086c2811441015e712805680a7014c26e84c1021a01ec1528a14821b043402980bd1429015e6d08db91b9a378402b410d80a601d41528a14821304fc0c840e182122934086407380e601dc1134075942a023417b405389ba13242608a1d0a3a0ebc397856d143601d418c82290a3a01d418c84dd0982132450e83af0e5e15b450d82b3109a287426e84c90a3a0ebc012860109820fbc397854d0b8e15b450d807506321abc113826504da068451180c912a61634443888500a614c4295846b08ba05e2029ca1f127e250427688a1045e0384512805303661284176821712ed0ace2a088548453150442b42178b22260a0bcc3fb143e1c2c1c28051143101d603a8a1e82db3724091c7531bba107203ac1bd196a1c8c63a84dd18c6068461285c518de320426084c90a3a28741d7872f0ada322464b8cad19860c541948b8f023a2e9418787590b9e1b646368c7d192632a465f83050646354c50d873b176a1c542ea85e3065e353c6b482b3004a180403a822700ee286432083ef0a9a1f2429d8d7f0c06182c171853d0c2236146c78615040a09941368a151b7e38940648e991baa137c7438051020a156c0b68dab07ee21542b282170c32365429383971b4618c46bc8db71b1a37346cf8de11b660ccc6e487511bba38c420e875302f2396c2958499098e24ac1d683bd024608a2320c85b143e01442ad43af943a008400c84390b4e081456384ab013a286a0d0c4dd004a1804260813314ce068403d856d1436089c03b8a150a9a03741f7876d10ae216c0008a1f07f61edc1d74601811a28522b6c0210032126c113808d14290ace04d82b28a831edc3da82f080af0ccc3a88e3102f21d4c20e80571bb914763328a1c85b3353416c451b8042006450d849b013a19ea0efcc4d03be313a20dc051083512d633d8a1a8813026c05382268147049411e407b80f6028c11343af943a0bc433b82050f750eb63dc836b0e16287a178c6af0d5a08fa114c5c7006a160c11e80710969085e42a80250992130426e84df076208a472d8537127624dc49587b70f6a14941598a230a4a01d42b283ef019209c41e28a150f3a0c0c2ca84af047208cc4e089c3138a14742a08875043e1e6c18b821705e20dcc33080a1036a02dc25a82530eda286c13385df0f5d08a60de8ba504510ace50e80a700f20aca03aca1d014601d4159c22705661e92106c20d04b50b667128a1f1ab61c041cb8d631b1e35e46d18d8d1b6e367c6e68db31bc237241998ddd0ea21074718875302f10b5e010801f00320b5a0dec56d037a2872114c11d050208a46cb42d789361b02140cdbf07c2370208ec021003e047450a42299b5615946a28759171e1c8c63a8d8509ba318c6ea830f0b8a173c36c8c6f18da320463e8c970aa2324c6618ca9062a32fc19483051aa20c8c6a68d690f42356c6ea856509ba132426f8e8704520e5c50f42299a8a1c8c63a8c630eb22e3c18785cf0db231b463e8c93195232fc18283231a9a358c6d58d850b8a31bc6408c970aa2330c18a83291aa2180c30482e30c1e35a430884210c32149c3198e991af236346cf8db31b92377420e87531c6605e65118e251c5a391432085ed05361be420085ef0e2e14e2012c4dd098208a40128a1d054a2852012c4dd098208a40bc80250f820a0450b8a1b045219940b541798982137401080190936121c50a416b943a0acc0b1c439158e169a012c4c109ba0b5c26084dd00fa088c01282a51429009626e84c10146146c50e85fb0c0200941fd81090216292c50c40258982137428d80a3143a17ec30082d909ba130403e822302d6099428d80a3143a17ec300817904da17f42ff8ba518ea1c8c28a87c104a6286c644856d05661f0c42f83ef01b6132463187cb004a28c46ea8dbf196a2e345da82bd0b8a31bc6408c97184a285c5e4875905461b646368c7d0aa2330c18a8329192632a465f83050646354c38a85d50bc60cbc6a78d690f9214ec6bf86030c120b8c29e86111b0a363c30a8d7b1b1a369430d85270cca3a6426f8e871b56058c6db85e71b9a36846f08db3066637243a88ddd0c6610743a98e33143e293408682050af21ab43c283ad0ef6289471d83af1c8618dc72985f11c4a0a6c3d643ad878a0c0c2d784ed14450b66084810b1496286216bc4871429015e6e48dab1b6501566b783ad1ae1009626e84c10a2a094c051807d10be0fbc28d8179044605ac132826d003200941fb8a1e804b0424085840900a6009452582d705b2015c385805482f305e40b68108875335c41d48d6e8f97287430083ef01b61f242b68cb50e4631d45c68bc9184a2e942fd8bb50e2a17542f1832f0bca356a3e4c3ef1a8a0d7c1e241639ade35c40b183ad1461190e32183308f8728742fd86010bfe17f450e87b50f7e287c11f86ad0af22864102805102191f0629284dd0982088c1588a148f7b1ef46a247bf8f6a03d23d2ca1d0872169c1028ac7048d117e3d2845e8f771cec50c87b380a204123d8c05114311ca650c81870e51115e2ff85fd08ad) (ReplayFast.packedGroup 6 0x1f8e31f81bc8bcf012c05d833c87eb00d401742a1856a0fd41504007800e0e5c2f347e18bca179a3d6c09d04991d5650e86650b4d1ace13383328d3b07b40fe85a6814b029412646978d7a14442ba45ef993e09ac650455f84e2096a198c63f08510106018804085eb17bc20042a79b0a1eb4359869706621a74153855f05ea376238ac6b30f5a1c522f3cd850bcd17363d686b30b99185e6c286168843361421042a38f5a0a8a003c7ad0d66001a2e5c7ad0d66172a2aac7ad0aa91d363d686b30ea90c9e3d686b3064d0af63d682bc889b1acc22645c98d661eb42e446038d66180a005c6b3001631c4643429b8e9a0a6a200c74d08011f7e6c28d8c8fbb1acc63747db8d6631b2376cd851b1d0106020859e89e7289c2798a8309d51a1637686848fb3112c64447d7995631d42ea472d8fa61cb23eac9530cca24fa3e9c09314411f46223859c8f9f1acc3d68555089a1bec19345db8bb60c123e6ca9306c10bee126834705f60da23e5c951115224fa3e1c0ed0499199e39d86990ccd1eae05280650f551d363a68a251d32278c74d474d9d32145c74d455199321542143c74d143d09be10282870b5109ae137826b04991d060bb8a188d67318c0f68c6483eb286c6458c970e8107b60fa8a1d0d6607b450d403b80760e541b347c18f26390a2e3c5c706c51eee2f1832e8f67285404783ed0e710c763d68bb5022e0c722d7c5af047d1ebe50f8499066e0e02125c49b04951bd637a87ad971a015c5c744fd98fe324c27e47a18ada359a350c6a10d4608fa3cec34704ca1c2a0d3c0c9034d0e966b783a51ae11e6e1828ca9197d1e66067824c879f1e642bd409b878e026c1e743058d2e0c12197c697065d0c5634b83148c1b1a5c30642e38d2e0b8a003c697000d1e6656285748f1f144c2ba406f87da2882034c06900de09023bac8ad0379187665685510aba1872396c513135e088a223c445088e0932347cc4d0d1e313a27ec44b195108360da820d0b090a8627e82a08b6316c455585848e4b1c943968a328ed31c7c0d74753800a096a3a8c07b00e91d1e51286f30922030421a42d7811a0b5a379c6f314491cde45884288e63287c1a383fc8e5f28940a9878e8e3f09541278a308e2f027407046e18f6e1b820a5ca1b04a2052c1224713943e0e2c52681388e1f0ec451046ff943e127c02883808df31b8c51146f1942a043c03a46e58c7e165a360c6c114491b862fc86268db3126c0d746c1893e0e320d0c253011a0682241c4831446254c50b46b78de216da34bcccd056e332a167c2cf1876310a253c4a7143d1a3632786b68d17144c1e5467f89b222a4511467b825204bc1e6467782be05641e64675942e1c9c3ae438d944a14441c6451d944e0d2433f417f82fe1472338ca1507da00f42a646698eda0afa0a8ca1902ea0b72072c1cd039228c2007c013001e289432b851102a20392328c24d09360244324c07b081201cc05b4641928a2afc49e405980b2018c0dd463383ca19d2318c2c905b918b604982228c4f221c42a46238f6a1edc1cc460b92a61a5a302c60b0c0a327c6508c9719162a246444615944626bc25746018f6e24fa2e7c2a503e60a7a119c4af046616522e2ca270ae22b242ba459b80ae169a19fc4c70e1d0c8e19f859a860b0c1419142f385e6316a167c2cf18b9166e3a8863286571d44719432986521a741958d568b230ca46a9456d86523542253c4a71431145e4f3851714350ade15b8a1488cb19a4232455b80421b0206dca1502221db406d454383461a322a0c5110ed1059616581648a7b276450d89d50d7a1d1a293c71f143914963898a268a3b02ec37244dd83061cda19ec33d0ca1130651285110a850afe00682be80e306940384229809608a2250c4110f31103e207867089031cc450c442d8cee28720aeca2502560574216441d8d42188c32f859688071a2c62743e58be6173a1d6c64914290ea637f8a1a86f71aac35483338f6e1ed411f430f93aa15d2176c2cb0f650b964ec857285b3289c20b84ea8567275451242859bc20cca140c04f0b3d09fe24082a084ef285401a80da842f289c3db82bb0af506f631385968367289448587750a9106860f98179854a089a085c69f0eed02fe06d8a5f01a501c60cf819b0d360dea02bc0bf1429014e2938630804b28640d9885b07f6215c3dc8a1f09ba13040128053142e299c039807b026636142648e9918c6375426f8e8700e206cc42d83fb09ba13040128053142e299c039807b0096042c05d8ba300ad042e443810a80e30d246d58d95110e01440bc810b020a32d403882cd047a322409283810932396c3d18d450341015e50f8397037a0f943918c7509ba318c08e8053142e309c01281b310ae1ee413b86cb18ae31b463e8c3b171e0c3c190844d0ba232a465f83050646356c10b8c6f190232642a88cc3062a0ca46a98d670e02180c305860d0a7a18446c28d8f0c2a009c0b9885b00960fec2608a6700e601ec6ea84df1d0e13243d18d451a9a358c6bc8d8d00ae396c298852b0806114c1c983910b3628840e48091146209b411340579c4a04346d2861b0a4e18c41fd811d0e4606f463a8e99110e015c5da810505ca0b3464442778eb22e3c2e78ba5061d08a605d81730dc1085e613862d0eb2285c62d8c5d0d9630e462140558752015451841b389ba)) (q (ReplayFast.packedGroup 6 0xfbc50f88d909be130c50a83c701360224057856902fe08f222fca1508be155c42b87a302322882184ca25104e0c5c18486f281030264040445f944614dc50e8a15143e23940bf88d911d208f413387850bfa17fc35288dd1442046422f8543103e217a474c537143a28542fe80570bfe1a9426f84e1144623741a6807e91cb0cdc50f48dd935e193c4d348db869a18322adc9af0ee5097e2ad825904be28c246cca2111b2024c50a48d99442137c26188d905fe288246cc3c707da285246bc1550b6d235602b8a1505621d8c3a7824c91a70ac424d8297026e121a461c8c3144d234650c849900a2159a467c2b70e4e19c450b48cb95260e0a464cae1127d220611e839f0f231d2414043c994421e441e444fd9442029c3c884fc8c3b17cc50c8c3b188622022e4cc7d03ea326430e44fd814e01f41e44279856e07b413c85a6860b1bd42f98c430ff231fc2e484fd0609231e4a9893e8aab2ed408b85548dbb287c1c18a970711181e0068349011616820accc4d189e286436e81588207028430381028ecf289c3588766918b02c406283d28ffb1ac42bd47d9944e27542bd41ab83da06aa271c1dd09c515be50e82a503ca15ba2edca1501260ac433845cb974a28545da8117065d0c1637a85f318861fe4190844d0ffa31d42e583050fb2176a322c53f0c8a3942211c3110705030651280510932054c21185bf059a1304288842b021e1e04060824c918714441da40c1813e2114060412b820e04ac1a748bb869e093404c80e08dcb22ec11e412b82560a1a060c0d1018207121aec35d0dc922ee3f8876d010518a6314837091730e14095c12b070122de18b838091070814441459f8176167a43dc14710f5199e2fd8666916b289c2b8857503da14f2458c3eb0ae11866210861888e711cc1c9842e854314ac15048af87f62152131c38f072a098a44cc7f10a39209639d88988baf175c412489f82ea227632a81c4913705fc11e48998d5e10b244bc6cf0d1e096a44ac7270c5e1612131c26904c5224e18b84b28acf0b342b348918a1e0fe4004435786ae0d642a6441d8c7e1072106c20d0b2503e60a784dd01f206fa14bc49b052e0932172ca270d620b92221c845047a013c1ce415983aa0932094c159025110f6024838483a7110c21e8a30825304a42ce41d183a60744518488f819a0882446c1870af1222e166839c9113221c2fd8564887f17ec34c873b087d21160c58844910b030406883d29107055416e426d8e4e15e2134c26d04d20932440c6d70df61fe243fc14910f7075424045b38b6616dc5638a1a90ef142426346f18bfe17f43784649944618ac4868594852f0234324423384660a5a439c1f703f215a2438c2b701a921be18b813890d70c5c398486994361444433c15304811d0e50d85110e85218e39386a10b4d1e9e63e87a70fc9218623d82c0854311dc15046d787ca1b5c3ed485d86ba1122407c1b9101d20e629b80bd1071213e050831710451c5e0878716909b04a40a08382909704a40a087129093047c11e48478bce08f2422c183047920fe156822a9073061c16585ce83af07440eb824c906f1a94393859b8b4e2acc2bc42918522166a18acca9062920d6204824c863b28545d2831c8fff35f430b44af890612ba185ca1f1ab60e5c3ff429b85360c2a419c7a312810aa610180bd055117062c88d66840308042e0440595621012378c66d05aa08fa196c0570de10c6e18d832c90072a7c27542a9855205c44014831857a0c82417cd7d0fb920866d585e887c724341f1481d89fe024c11346459c4a191240dc04700d91ff663a8c7d0ba21ff2197cc750b961eec3ec832e8f3b02743c043a7910e17ec42d43a18e3e0e9c1d042638f3a098c385435194360b341a846ed93b21b8a334c113020d0d2e250834b0479183600980150cd10ca6306832885c70b8c194460f8c1a183a192c2e30c1d0a6e14d832486370a6c18d46178dda185a40cc6ed1b491f763768da285e70bcc3ee42cf859e1f7218accc506291f6e62c87da81b30adc06c45478a8e287240aca1f07f601441c2455b803e156a2a1c19d0a8516ee0f685ba8d37229c34d43f581760fd2137c05704dd137626e8a188f531ab4453863f0cdd04ee064813a89fb13f43d448138222072c022806c8b7f04442df4811813e08f22a7c0870b810c3650d85e10a9d0be618682f8901f0d3c083474d856e0aa42d340838132020a290c2cd0a410cbe3a6832e901b090403b824890171aec199455d9952176a27ec55d09f90e861d0849a8b9b36ac6d943058b9a0c12262c4c509fe1942404c44d0ba1201e1a3836885b70b6c3ed47df9af61f7a402c5fd066515762ae8ca890070b2c14f428385060c622aec55d1915178e2f1832e8a8f1cec2a347e38656390a2f1c5630bc51a6e34d87e29003351450f8d5b072e1f823f9ca1918761b2c3f947ff9ac61fd23fec7a9089632a23fdccc30629111e72584471c991fe662b87da8fef250456e893c8ec30e3c3b047f59af21f7a1d0c3a10e3d1fce190844c8fe307dc0fc823c8e97287405e874a8fdf089453382268fdb113463f4563889a1752200c56308011fae6a78d628fd335e43ef8d9e8d8717bc00286c28f5331fc3d447d7860a31fc65f87a999121ea464987d68fcf36cc0b647e5997e0c12041c0830b410dae1b58a4906d1) (q (ReplayFast.packedGroup 6 0x28623bbc1a310b91dc64458a188c0f07e4303420f914a083a020c727008111ce19b84728acf159c50c474790f6286238fc82514391c6e19b886089d3129c4bb4407944e101c274451b8a3628722dcc9a5144d08061d98200810302e40404405943610142dc4103840a040a371c3fb116d058e0b18a1c8b37166c50e454f83d2153a0bfc34302fd16f62de8dbe861f0c3c51346df803a00640ac46dd8046007c0ac46bd8a260f1a079c0f314411a56451830e8d171ff45134669943a1994431466384f615aa329c4a71285150635e85410c9f2b7c2bd46399162289a1c5c1c100b61e621c4ca1f0712293c1c5462d9442024c1e383cb0ec6051414b4435944a10d453784308c2b288404983c70bef288c45483fc8a071c7c28181ae8487029c03c82428b7b370408686948b5b056419741fb881212ea079c2ff078d03be08780ef01e603c407581fa875b043c1d642af8c720aba271c1cb09c515f623d8366885f10bc5124557871e0da41b087b90672120c28a845080b7070402d82dc8a3710e456183188a2b23244a044fd94e206ea279c15505b90b961728a26899b254c01e8a168987015c24644b5943e127c02888cb0dfd12ce45487d48497092c50d44ab944e0b961728adf0e3511962878876840302241004451944a195c217c3110d810ff628984ff0af90e8e50f83fb0966293c1c4436d8a2626bc27943098cca285a182c3ab0442033c05a848085670a9427f81f30c590a9e0f984ff0ec507ee0dc837103f6093212ac893104d083e3ad84488417228c5114115943e212c1c7842e806300c450c40fb854e365a074ca1b0936093424380b10489035e50a80390222035a057c3050fc900c60188a2080ff1c8c0ac40318a6e2874018807f0bfe17f43278a2280ff137c2618a1507da024c1e580e9015e28541f685e709be130c03f8261047a0bfc1e3407f806203ec0748a1507da00c44cd807f142e130c2708537143a198c2a285a7056e1d8c2a6803907fa093207dc64f144503a650a8031133601fc50b84df098613342708537143a023c07483c91446193c33185450a3503a650a808f07da179c1308031132e137c26184cd09c22a8404d83c909fa0bfc03c83e1096a288c11e85df11460c2450f40c182ae06bc105846504d5010615b85f7044500c650a84e10062024c02089d91432286c166853c8083130c26f84fd09c2285401888db09be14ac2988aa1015e276450d824f04a20954060804105fe03a450f40e7942a0bfc180876d049a0d3c07b4041867628541f6876d047a09dc01a8115069e131c180836c8063010450f84e1142a130c29b8a1d1446039c24383ed09be024c018851504a61a2c3be8a1a81cf1a9407d4031815e2854049833707da130c51184df09c214dc50e852b0a62039c0578a1501260fb426184df09c214dc50e83c705fe00c412882250b7a1a944d340e794361ac44d389af078e121c17f826314320a1c2f3849907f608f4389884f0c1900c610083cb078e08f40a2824d0062036a026c2cd0e2d0106159807f142e130c26684e10a6e287402080b1019603141228a230d621ddc4d78a19143e12ac02888c5037621140d882050116039c2bc4041943e114450a82b309be133427085571436153c1d185ad047a013410780410db6056c09786dc808328542d6876d09c2137c50d854f099a01022d6c4cd09c202bc05480a70489146e1d782b708110e8e2ab83a28083286c50c88d10a36211411e8569008209321d1ca1b142a024c26f84c3099a138429b8a1d07da0f641d182cd1431155e2288a1501260acc03f8a1709be130c29b8a1d0d6212ac1f683c7028a0d3c2ab8a15069e024c1028a1900a2179c1de86e50eda03dc1264557885a015c06c86650af112ae24c8a1888cb000c22d4451942a024c26f84c307910ff61fe8051143d0ff60ad812f143e0cdc1fe43ab8162031424043a387920f1c0a2824d003201e4255420f942a02ec04983ed074200d41fa8277041e11440878245016212c21d0ca1507da00d42a642b385fe137c2618a1507da194a074c017002a15a436f82b281cf0adc11340c184a2030206eca19049a195405a83d28183094c1d083a307560932043c24d068e0c44389407f942a01fc06084c309c202bc046817a80ff01fc19b8a1e80ff01fc0ba8a1880ff13840608a15007a130c15888d909be1db43a8807f142a0fd450f407f847a021c03f80dd01d6039c07484648a87212c3b8815b025e1c4a22fc2b10c59096650c8655049a05241e9423780fa13f2060c0c1143d074e50a81c70caa0d3c0d3c08f0e71030650c8a21154214dc298852b09c2236422f8a15018213343ce8a2509320c0c50e86a503a605d41818a1d0d4a17ec3138937127624ac41b874d034e18520e9c237015e053c2078a23086603244d7825907ee074c371425980a2150c4d786a50dc508de0288a25093208dc3b6810b151e155a11bc76d0216236c30680a110460c5c3a386f3086a08dc33441d3932e27642d68a1b048a09640e9454393b2150a3ceca1d0d4a156c5114557811218340758738818314dc50e86a50182156c511410b8ad2226a060c3fb110e014450a88d90a6e2a840608997132614dc50e86a50dc6288a060c0c10eda02bc51189af0216150a060ca1d0d4a030450d8777135e288a2a1ca1b059a1e7222fca2108be) (ReplayFast.packedGroup 6 0x10a4401828d11e2286c26a85211045117e33588b300ae250c51183c792a628842468a16818328841e388b301120034009834904c2275402b885306661efc06d86b9057e080437c89a70142286c3b283730c7e066c2db80c107910f1e1008a1b04c217fc22f800d00260d2404489d50402286c35886f906060fb41e3445f8eee08fc2f28a22806f117c1588137049a0d3c01b4561929a15822f2c7a90986285a2d1c0ed090d15ae10282c508590b1e05e82c70e2d106650c81dd083113f650c849f02a61de4166805109f9106650c82cd0d7d050e09881430832168a27ac03f007a160a270cd970bd61e62149ca1d017a0a4a1cec1b1073911167258e4d123211142af8a170d96286224ec4ff092b13bc018840b09e90ffe3ef8d5b0bc90a3613388b3144201bc1f68a23047a18544a9866f0c4a179c18183ff11c61652114c0930ec502ee05d81eb1435036e05d81eb143500261fc849d001102ee0fb80db04c2285427380bb047a03be4808a20817707cc50e80db143217f450a81ed0f7200d450e80bb0452285c3aa84951441036e3d18d450f6a1edc0f98a1d196a2e9437a85f3059e002c50a8dd509c207b43dc833305761efc1338547176a045c30e8c830c0a0c9450c8c3b0f9e31fc3eb85510ff615ac0088035017608a42f38a171cb603bc51189530f52189471d8dab1442365c3e983ed092a09dc06d81b51c4a043c223828c8ad7285427380f2851b15ac14649158f761b0e36f868f0d8503ce51089010fe101be03780f28ef32864028849f0ef1244e51283130d81244628989af0fa608822c5c58b0b19243e50e82f10a8d243650a809307da0a94395490980a20fca483c1750046007c00d849304b112fe15884be8973024c25c439993b20e642bd46738402105a2c3ca17033a06644af85870ce51ca602b870106311bde4b3894b128d12de37b82571435091e50c80510e51029e27e82dc8137356c50f83970c2501f604d807d096e091a03ec0a700fa0f32481c13710e924061f688da806f00dc06f46638b921fea277c4ef15420ed2019c033069116e600c80210ca1071e0e38a1889a3105428b84d10b7116be3bd85ae871b198c2de413594322894260838d026a100239cc6890e7118463088d5b1acd0e06028849907010c8637a832091ff054c3fe47799432054c3bc48fd98861fe22c0c58114451f5e0f981eb196a1f5a3c7c093044e20743c747d991461f6247dc73d0cf1168604485a082831eac1a78141078923e650e873b0b511dbe1998a1f04ce128411e47578ede1d5c2d748dd992e32b2310c9510c411dfe3bf8a22914b105c38d455f8d1e157a33ec2ff0cf921de1f7885a90d3144c3e983c690071f543d4833287d3254c1f447cd92a60ffa3bfc0c90efe2b7c2ca41c7828e071c43b4701817a2852310c4cd09061f32200ca1b02a6016c3a1886900ee2172120ca1b02a621a412085170af50d164018a26851b356c2c88d670c221c0421087dd1b6e188402986351b9a0a143c98e431ca614e4146831b08020d147278e3f1c5a048c6e488a51b651bfe50f83130dfd1ff646e8a188f631ec43fe45e18bc2221c10a4133819204cc2c148f79432014447948f586662152479ca19029e237624f82dc8f9b1f3446e42fd86261c4a17cc2fd05f1073e0e78687142d1c2650f8347093e10f438448eb868e0c4409c42ed80e601ec17648e9894a0022472ca210812024411b80b68ee30e3c3b848dd890613341b148db9442024c27f80f2900f36fc086856b077209ec40348d9944e1ae43ec48cb944e1aec27c45818b022ae42ca48a59a9a2292464c595036a198245bc3010aad22c63d189510a291a6e335869a89e713cc0de40998132289a318c4a70c6122961858d9e91370e3c1ca8650864f255c19346b386921acc42b48938ef615223e5c0c5016221da27dc49f14490fc650c871b0cca285a089c113087611043af403b88f60cdc01d42b98f461f2a13fc2b909f60fc413f472f8e5e288a3b8c30106d1162e55e858a8e5f22a450c81eb143a17ec0f6857b0fb2189c28b8a25143e1dc4189840d0e5d1dc650c81e903ce07b4157893b0cb1012e50c818b00961dc2445c537143a17ec216487b8042008c50f8337068e0c44248871287830f0450f43278f46218a061c0c3006a0c9a43bca190382293c0e1487583d6121a431c6650a2909b634c826c8abf1b3c2af8158813322a404c47b3942a043c3d948618ad6000c2de485d87160524126484f8a2e2764203483781260a9a04cc9af0ae1021604280990b411e4651382030f2120962b482c09043288c31789530435207e50a82a50b551c26384824c900727541878ac50af51c460f682a50e211ff60aa87288f3b048c3ccc8211b95146e10282cb0a350bbe17788228e23015c38883b68adf28742b78a770e951e46513880309dd1be628986f88ce7285c33985828efb0b3402881c486bb14441ae41a7942a0d3c0d3824c8d1b06940cf80c90d1a288a381c1e5054a1c0a2e3c5a70b522864102805105ba06c40bb8a168a2f145c4f18a248a830cdc2e342f385e631341678759184e309453c8c4e831f285c0d8818e8a33288450a83ed10e9110e5128a1b13ca1462175ca15007e0baa1aec541144d0abe2218a1881df067c15740e381c603ba193c0110f21066e0cd835c815f0c9c05740f981f2))))) (q (q (q (ReplayFast.packedGroup 6 0x5343be433b84020fb419d867d04791b3e367868f0ea51226455848883970d1c0e5824c8617353c1854783804600841d24527840a149a352ca270d4a0262293c2cb0a4d1d4e3a9815881e728840fb834901e51dde3d186650eaa17f420940e381c6203a13fc86d04fd1dce2fd88f888ff0c040d343f58a2e11fa0b9c17307e91d962f388a48e37102c38d46ef94361a642ec86ef0b65196635080f5047e196427942d5883a0b523afc4151152101a3abc80d113908365118a170cca254c31788210419036e30480da8d270ffc6cf46079886181a085c201021519ce2f38672853f0b14380829e8ab71a942ad427b84f60754349456d8fea15b2376c0570e02169a209c95109da24fa034c41300d113a64d786ec845f08bc27444e18b8213822bfcd4d0afd1c563f688088b1731f42c5457f8a5a15fa386ccb5089101b60ee806c8df30e7c3b841bd914e06f237ac701196914f650d849b0a7919b650d82cd10cd178e50d8c8b0896178a270c397105d1126225879a8247138409141a388aa0d8a0cec19d03460d8c51183030cda1122369c0930da51bce010801f00320adc393829714291b5e08e81588cd719ac49f46bf8f720fec42a41cb83960124036441b8e02106a16ac23f0ef60b5234ac201047914ee6a7853a886328942ce8a9f08611a360a9814f14360d24255465d81da223a0f8c65d144d031e06381f1010519ee50d87ad049506360c68a188353285c0ba847b035119de1cb8a1e8aff15fc6ad8d628cc71ae435d83330e1a17fc15d8a23118e285c2618a208cbf231c511463f8bf6189a2dac0c3047916ce2da88830b65187647387d0850707b4102828287cb0f943ed8c3b0641029e0538a188c2f19dc33d859c8c2b1424287870a8c23048c4308dc88c13286402882cb0371181e3fc86fb0579180e2b186fb08bd17ce25384991285179620683130de5175650c82cb048d174627e8a16893b0d2424e45b9912a285a2d8c70b0e25127628881eb0939166664485628b2f124c44f4591943a01dc35883188b17324c18a42bd857a1f6c61d883083eb180c0fa44f3914e13ca151c1c3054515fe6bf87dc8adb35fc40c454f9afe185a2a4c5910c2114b62c88d688a4315b430844ef99561f92179c2f319010b3e1678c8088f30b3c641400b859e002a23ac7150ba1117e38a85d4889b1c5463f43e58dea0f9221bc6f50be50af615e83e488031d5c11f4135826a286a1f3c40114310f3e42e8a18875b063444643998732289a136c26d1439081e117820709d21664296897c8287060c0a1433992122862192c695144d0b7e00f85b885831f64513428d875a2852140c8a90f9909fe4dd857e81870ce406140bf817e2852135c3cf144d09a64838a1884cb13bc513420f8f3e083a0fac6050cc60b8a0e1c2bd0be5069650d8c8b089623720cfc19f0eb20b3c0e1819f0eb20b3c00581a518ea3204302860f0b921bd436b41c39436322c0e1844b0c1e32b464b8c830dea1b5a0d2c265142e07d408b819f0eb20b3c3338bb5057a1b5c0d28c830c1e154463f8ba50e2909960cf8759059e1bd436b81a51906183c2a887f318fd07d60cf8759059e32dc19281a50dea1b5a0cfc19f1431070e6458a1b0016112c30441a58016320c302419f833e309461386cb0dea17cc167800b0c3a320c302860f0b9207d42a88c7518fe113461d8667174a15520cfc6f50be60b3c0058cb7064a181430e8c828337153c11e416f869e037a0b4c2f318ea002c640860482a3162c50b410382de05340e1406980d200ac11e40e18b62285a009c0130c0d036e042824c80ef01dc50a40c18592129c50c81bb14e218c203bca1f033e0cdc2908a2314421dcc3e98513033e030450c85e700ee099c11e834900dd01de51185210ab6067c50c883900ee179c50f849900a228841f682a10bca00c41f887730fa6144c2fe88a30182275402b878508be00043bd80db06060b7c4668845047a0f1423984d5051a038415b8579070e220c2a440e18f1e0bdc0b4875e81b7228c27380db05be112203bc19f006214845118a21143e17ec2f287730fa6144c2ff85fd0182275402b859704ce01dc4518a1f002205fc4a88281142d01de1a4823d05f201dc26b80db03d6286c31f87a9142e0ac43a7827f14320ac40d287d300a20b04146847501ea1a34488826b04d216dc202875f0e72040a03bca230b2e099c2f2852114421dcc3e985130ab617ec50f819f0062030402b80771446165c29087730fa6144c2fd855b0bfa228c50f819f0182015c4af865f0f52189421b8a1b1432066c0aa805109320b340a8858d0b0a00fc15b87630f060a5a03bca1705621d3c3f788d504d2043c03b8265075a03841f38a1905a611e441245e5833e030420b85e714310a0632f86251432066c2c68845007e0a022cbc7850ef61bc2290c6b90f0a067c50f86b1143600040608a1911a2211a246c5fd0f0a0ccc224445f8bfe1e142d785fd0665066e50f82670ad2286424c80510336165c50d8155059a013420c82dd0e8e0934422870f0a850e061c08a1e8853236c11e43c7812613fc0bd428d85a60fe4474417b83ee05ea0cfc19f142e130c510419f944619940cf88b3100a231a0cfc057033e22cc335893f078e288a0cfc0db08be286406089d500ae214c51188b30d72269c289866b033e1f4c510848d142e) (ReplayFast.packedGroup 6 0x1ee43a68a21007a1a941f680db021e023c46786ed01bd01b616686a501b61c5c047806c81b700f41f68771040213f451288a102e601441668655020603ac11e86210e3a0bec4a18147018102fe01d807d0f6a1edc35087b9005e1a9450b86750e4e18bc4a985b9036a036c51288a107d202fc2fd85fd10a6201417587750b1e23c447682e1036e0bba05fc03b005e01f450b89530b721c9c3da87b70d421c8410887b9143e1bb433a803f0cd21a9406d8a2511420fa44b585f30ac218bc0da8a1b14420fb410088b701ca0fb401f8a1f00a21ed43db86a105d6163c254827b069e02fc325809504fa177432c40e584220de43a282ab05d5036e35087270dda287c0288a1b059a054c24f8779037610640ea80db0bf61c5c04340db943e127c50d851102a60b34334869d030206141a8880d047a0d1c17e407d80fa00bc50d803b01b613f450f407d944a00ec45088c7142e1fdc50f8515099a120c253802f14361a9416682c902e603040a6814700fa17ec02b8717068e204c1268115073e039203eca1f059a133442b83ef0c42215445788870f02213404e807c81d708043b540e3943615ac3aa828f0269036e50d82cd0d4a14440a987f7094e285c39389530faa16e428a8415115622b420c84c108561e1434e8245101a1f0a017c02f012f176c510407d869e072a036c8cf0dd900be01d8a170cce1a6439386650dda18bc4a984f5143e014404b8a210076285c4a986650b72287c028849f00da01f4165837103ba23dc3fe862f0e4e13d434c86ed005e1a941f684a104061a342da80db011216841c78311103e03ac1c14097944a228434d85150be6200c3dc88050aa61d5428d8a21012a025c1f68771103e09f4071407d942e199439386990b4e01f42fe8457100501b601d8699142e1c9c33286ed0c5e254c27a806d11421a6c4018515100a154c3aa8a2104fa025a036ca1f0076285c39389530c5e199427a8a170d321c9c33286ed0d4a01f40368a2080fb285c39389530c5e19940da85b90eba1a642a285a70af20bac2fe873d0b1e13b4294822f128501b613e818503020d2a01dc6a50bce01f45128493081601b40ba8a1f00a2041c03e8a2500da287c34c8a2104d2014419b847b007a05d401d84a1034603d413788f30ed9041e50d81530a220b34217891303fe1d5a07ac3ed08fe0462072c03d14420fb43d983490112069c073836102b60f32036c07d144a285c0728a1b01ea287c0368665142e254c33e85371442128434c87270bce09b41488387020e08f2036ca1b0d32285c393840b07e2199c376806d029e0e1c2bc82cb048d01b620583f1142e254c51084a11436179c11e8107059601b2083c699142e1c9c2bc820500d903d60728a1b0d32285c393807d144a06c40c1843f075a081450f8a21094221143b6895300db285c51083ed00a20cdc317872709ea16e43b8887f11760d3c1ca806c81cb01f4512840b143e244c5108201108a1de203ec55b144e287c03e88a101ca03d403e8a1f09fa039207aca1b0d36288434c871b0a6e05d423d803d00a20cdc24c803b07da128408c81a30ee20c0c3b9848d02c6171c2d4826904b224ec0a78205069e023c3b68739020d039650f80510bce01f445084990ab6289c50b87270c5e28841f684a101ca286c34c89e1083a19944a98675036a03d450b8a210e4e19944a98a1b0d321bb4333884508aa0eb4102836281eb1bbc10686610a261604181854108a603d42ff85fd100a100412d8121040a18a207aca210e4e058c28d82470d1a1e42072c55b144e28842508201108a1de203eca1f066e01f40ba803d08f603940d18a2081cb156c5138a1f00fa039450d869b0d3222840d98a21126624ec50d89e100a2179c23d803d02ea0cdc24c83ed0232067417f80f50f0a042c2ef85a910aa16cc37185c28367156c5138a1f00fa039450d8a210d321bb42f3803d02ea0cdc1f681190ee20bfc085857903a6081419c41a38e4e0adc1f688cf011e1562085c5370551039650f855b144e01f40d185310a56288416680510bce00f419b849907da04643b8857d06760bfc1c98391029a042c44f80e5011e0f7412f41a380fa156c5138a1f0eca0804510407d943e0cdc24c8a170e4e18bc51083ed00a2068c03e89e112a6199427a85850ee206cc13886ef059a0db4229874709610db62f38a210ab6289c339836c8367285c39389530c5e19940da88a10f52278434c80510932198422c82cb0f6218a40d9825a88b319943aa85790f0a220c449407d8bce285c51083ed0c5e1c9c19b855b144e286c33989530cca13d42c2877100fa0db6450855b144e285c393862f12a619942c282cd00a2288424c88d1037211641a481dd06da0934138820c80fb0cdc51083ed0ee2286c10082cd00a2179c24c88d1037211641a4823d03ba0bfc03e41a3943e285c51083ed0e4e06c40c381a30d321ea445084550eba1d542a08545100a17f43c283030b5d0d8e1f683370ec2278450b862f09ea16140da836306ce0c0c1ca85811176242c33081d50d0a176446b84808347287c50b8a210ab6289c0d883ed0c5e1c9c19b8a1b0402211417f895309ea068a03eca1b14420fb412681eb013a01f2214ca2107da0d24214459788fa1652022c0450b2d15565d285548ea7045c5da85550c0519f634c873b1115042e24c81750216)) (q (ReplayFast.packedGroup 6 0x36ca1b6c56d0fd203040d1837a83fb365c3f4406d9436286416281fd144a127c036842f0e920f9a1a5c16d05aa36fc086880102ae16b2197ce4f06d903066d5834a812b10dc04a847901821fec2bf86a7034636fc6e0810d0fd2210c367832f0a75072e31a81ca815f10dc04a84790016030430787fb0a4218641a28dbf1b8204342bf8843015d0dee029828506f506163f1863b026a0a6c090818504d90dee3e081b303ff04ac1b181fe851f28640c0828e840710dc1018a1886f328640e1860684db3954136436d9caa14fa095ce5302550d8e729826c86c338b432343519a9e14b209ace5b026905ce72d8172833b1ffc0ce434b8a9e06721a2c42103390306060855086870ffc6d0433b856e0a942d3430b86162862003c007143d0cd622b848c8113102c044432b8c062862186ca271352271c2ba430b943607941628153000a092c29e80a104290bf62ce815f0789025604a8a1885eb289c17a857a80b7289c4ec864f00b50bee51388a90af5046608c8a26808b007402242f987ba0efa17acadf0ae5040e3218e2f0fc6040a177cd9705a90b9e27b850709290b86456866a85ab17ac3ce41a38b9a068a164c4b70d890aae63a8c251912117c50d8a17122a0cba022c0190089075663a8a1b1916112c0ea87ba8553006400d87088547286c0a982c50a22203214eca1f06260cd409c4299943e23ac1264087810e287a10bc623042d09fe332816284d707b40f584f8849321bc41141f1825e0e0a0dec1ed03d60c320a7c30b1b3d04664518766820738ec31d8e3f1caa053c14d86450285026671781bc80e306cc31d848b1c75016e51389d90ae500be0178a1d00b605c403882c5017a0a62038ca1b00e2289c0818a2280b7016c038827e80b701c45138a23135e026420a857100e2289c02d86ab0d520cca02dc1f1142e288c4a98099082a00bc50e86e9144a054c1628071144e26bc3178593143e127c2b881ed0d3e09ac45a869700b6203408c8311079d07c60388a27144626bc04c841514361a7c2b8409980e209fc5128071144e288c4d78a171152254c04c802f143a09ac0f885c50a2e07b435586a914360b140a98249101a0ccc251842b07150a4645488c681872ed408b80c2851f0b2c47b4099805e28740c48187142e01c45138a23115202641bd88c684ff289c459834484fb1b9c313427b82860a6a0e5c7c11cb6072a03ac70500ea1e2a137c0bd0539080e10183e484db396c29c426991fa1e9a12fc05901bd091e2fc864c83ab158c36b8602830b38943634089882a197a038c071005e20e450e4071805e01c43a58a2100e208040178a1d0302061421440858666182a038c02f143a0b2c05e8071054a0dd2038c02f090a285c50d808500e2288c4a98a1d031206040c28515066609842144085805e28741238a85143e28945118a21059602f412f8375030206141a484a10e920214510802f143a0b2c05e837509421d2404483ed030a06041a48189090a285c31780eb060212ec0a4849f00a2285c4a982cb05ce16340ea81ba84bf00bc1528a1c848f00bc50e80bd05960df2106c205059615e2017c02f144508260db86ce84071bec47e41ff82420a6a04ac2bd0df602520e5c1351ca6072c18d41d388b6175a0e5c5390241069e71681a6837b0cac72241b38f2618da0d3c7931c89068e6dc8dce833b36dc30f400b801618120b9ce850bd9053e74285f082873a1417a41359d0e17b2095ce870be1048674382f48233145c30e410b9132289a083c07300f62392081c69f09d103d647f8a1881d71b4c51040e58bca2892071c1f70285030e0608474801b003406140db89c2287a060c3e5089902fe0608a16815f1b3c057409785961d242e7409585461fe203ec4210c3501b65128411122500ee2fd80570e2d00be51085db005d002628682d3001100be50b87270c5e00bc332875d0d4a1e8c2c3895f00da01f450b872700da00bc31785870076083c35082cd0cca1bb40708a1f144212643ae803f0d4a080402888d1012e105c2b48747047a0d2417c80db11121e14072856480fb0c9c419841309661f5404a8a25094e1a8c2fe8a21082a144434e80e3080d00ee0368a1f144200ec352406d942e1c9c317802f0cca1d743d1858704fe286c34c8a1f00a2025424c806d11421a6c10789e105aa1bdc3c285df0aca1694390887d11f616ca036ca1f144a127c50b8a1b00a21c9c33286990dda18bc01780e10f46257c13f807d143e289424f8a171436014439386650d321bb4017895f0c5e06d407087a304fe081439a873d10fe02fc50b87270cca286c50f8051040a1a94512875d007e025c2058a2109ba11b434c84e907da01b205fc3f30c52220c3488469017e03aa03ec579075a0b2c304807d10fa219442f40958e4e199434c86ed0f46104c3bb85fd0aa61ad404a82a50da903ae519835310ca217a072c3fb0255036e02887470dda12640de84f302aa061c20c859b009a093203eca1b142e0fcc16e807d0d221a1c0aa8469080a0ea44ef8678817f286c4e686b6812f01440c583430b3d00ee512804b007501f650b85890d0100ee4688201007501b6049854d04121472017c02f0cca025c50b403b944a195c489823c805f00ec03e8a1f0f6a1edc35087b9005e286c05f80db0bf601b451040db807600bc50d807d143e02fc3da87b70d42) (q (ReplayFast.packedGroup 6 0x5de00c801f00420a5a0b8c72f144d0516152816a8287061c0c481710522285a09ec3370e3901960a1827b1c750186030806501bd03be510834901dd00160028a18822b12e4375408d83e6289c0f681e504120bd2044c14501d5001650a800501262882002ca1f0dba313c62681cf0d96285c3478115142a06dc513808d00421b3c510808903e6288c4a9800503c21452002c6dd189e31340e786cb142e1a3c50a81b7144e023401086cf1442022400240b3835a03aa044c0ed056613fc01087b9060200341a383ed01d60f141a4845b025e057c13380ad07460ccc2e9837307ea20a2002c08d144a0c4424f80ed000a1b2c50b868f036e289c0f98a15054a20740bb82b30042313c62681d90dba1b7c0f0828f011204ec360813d04ea09cc0c98195032e141c05941a19142278428a86530f720952046c0ed036e289c3658a171446254c50a82a502b2157c0d08213142a289c28980ed054a07cc105840900f602341118a2107da0f2c50f821b04320ecc1d880ed03e6214401285b504ce02b4199884f0bbe085210cc85500ae0dba109c21301920acc510421383e6288c4a98213144213fc10582190529086e07682a510b6015c3a84219843a08642bb420b81da0fec44382ed143d068607681f31446286c15187030342289406485131142086a0dbca150416287c01086dd068e06da105c20b02b106de5118115142a0a943658a17059602f40db86650362095c0f041b78d96285c36788a912a61b7436f82910ca61ee40438713102a289418b89d5036d095e1ba805a8417023415280bd021e0bda104c9d91435078633281b10389016e0f681e500b6286a0efc27110d606da0e2c2a504dd045608a88391429045608a8a15054a071414982e51445071650d81e5038906ae2bd81370355045650a820907f6287c29b8a2708ba114c23585350a5e061c3658a170d1e03b46278c4d039e07640ef86dd054a02f416580510baa0fdc2308155146228840498795143611a410a8829112e157c0f081150b6e1c442b2420988d6287c1c08537144e288c4548317189a313c3658a170d22100c50a830d054a08241528a270d96285c36f831102b2157c10589d91436095c1854209944a2754187820b135600841a9820884af221c163420b8d96285c2af815901da1b7436f82fb0a4a28840f685130ca20bb42f08a1a838b061c14f41ad87960174204873282ef095c1648a1a82e7286c288814a826f289c4ec868a8227286c2258c8b18ea070c16781a502e503760688a18816302d4058822081a31ac44ec80ed01ba285404985f701a2129c24f8a25116605dc34540d193b21ac407685f7142a014409b866502260adc19d852701a21ac40a48a2500ee13e2068c1bb01a20a2403b82bb07fd044e02880ed026e19944ec86b10bee28540498763077e044c1e981bb14e608140e2820a82ef22cc50a80ed00ee0c243b180bb127a25143208483142e05dc0d642bb89ca135c36442898bfa17fc15d89d90d15082e50a8093074219944ec868b0b221fc42508a24822702c408941c5916622fc4608a250f0a052414183190512071209bca150126285c1588670822703b40a480b5144a082c11040ed805e285206eca1509320144358809307be13fc01880ed09320144011801f0036015c1ee8a17056204dc0ba80dd044103b61ea83dd00ee28940a4840b00120f3c15b82b5055a03b426b83ff07f903b6512840b029213fc24c80e50f1a033407684410876044c44284870dd61c1401487f0879f19741e786c887ab13fc049849907aa285a1ffc0c5019e121a1fec3d3090206c410643df8956288a1eec6b102ca0c140dc81b106750f56011801f00360ac409b817501ba0882184c2b106120cea105c20b07f90f3e25e84d70ec50efe06283be879b0a9414d419f9a8a0e5c0cf861285370adc15883df142d01fe16785c911ba01fc47e4173857a162a0a1c7e30c7605cc0a1829a83df243402e81ef0ea209321dfc0cf04410ea61f68a1d02220f6438c8754844f03342d1417d81260ad4282822682c3059c0be816082431f04090438b81b6356a197c531092e2242095c5fd0bfe1e14276875b0f0d048609586c702410bbe0958121865e0482136ca231c4a122c177412182420a6a0a1c143077e09b20b0c161146100be0178a18816f20bc05b437b8ada03040fe838a84fb22fc460893704f9035e34480d685df1b1c095832f05dd0d8e0178a188637375430980db068a1a9c18d4135822204d218dc053075104d601c8395103502de06087e903460e2a047c08f07aa02da08dc6a7050a1f0431d8135063604841b1826d088a1b1c0b6856306f502de08d80b684d330943ac8a170d4e07f46df8dc1021a1b4442186cf04d10dee3dd837a877f3894363437d8f361b0c1a5c71508921664277434386960df2042c9531142218c46588d90f6a02120fec1a303f906161428184839715b46a288010686067203ece2500fa072a0c2c32303090ea631a82850751072e02981ca8717014c142838a875b288c712848b03660ea63e0813506c60bbe090829a83ff0db46cb419d83460a140ce805305de07fa13dca231c4a122c0d981a704f50e7e29d869283971a9c14281ca87171f040d9827b82e60d8c13d43839ab61b421becdc102d907fe0d981a703fd072e5118e250916072a1bdc53b0d26) (ReplayFast.packedGroup 6 0x132c32e806f024e0862017c02f14360b94511402f80ee0ae450b802f0cca287c081807303da09e40f381e514f609ac5128153093e285451180d70ae2288428987d301ea06ec1f68221077e04ec09f8191031e00ac3954073820601dc50a82b9142e00bc3328a1f1446035c139829112a60fa4255830d010a03fc3dc87b70f6a194c51283fb10ee18e40ca81530482216c28987d306120bec05080730ec6088c0d68347053204e401c871d062e0c0c4158277043e08b439286ed04bd040e15c8165142d03fe33280d70522254c04287b90f6e1ed43298a2511720654154828105f501de50a82b9142e040c08981ed00ee05ec1e180ff06660b0c35a816514360fec4438781013e28840498a1f09320cdc3d785e7102a22e41ca8347050212b40968a23047a149417f81250d79044e08182b9142e00bc50f8a210126126418482b309f2289408982b9142e1e5c2b282c307f605943c0813701ae288a09bc4f9144a287c09b857b1436145c0b8834d144d05c60a980e5039d044e1f68a2309560bec50d85170ad6054c0cb82970ec60a0402480390962115416e4105943e0d0437f4103944200bc081863f04fa221c37087b5073203fc50d830909b205c416f4103943e0ae450b8d97021a356c082819f1b56186419b83971a8a00bc3918021003e126463a8c251baa2ed40288165057a040c2558a228207286c6458113013a0b5c16386830f42040c443820a820732d44178ba5063a03fc3cd86a703aa13e4142814f100238ec19182d50bd2040a082c2b9142e288404986650f4618fc16185650d6a0fec0878165020a027403c8a1b054e0f0c0a282af0a9a0d7c1e242b98bb6288214bca21144a0c0418882fc848728841f68297049a132c12182ff078903be33282b1142d02e62fd843881031f9c0c2403783f2020405c808b09fe022401b401785720d0a008c011002e03ba177c2a5005e20da0ffc363142900c61bd803103fd07be01781ee816f02dc018836c816702cc50a41ab854e06aa03ac0751429075607681d485030a9c14042ed854e148a020c01b0081016e542805a8327064c50a4217854e085a157c4ff055d0b46453833082e307940b842b389fe19fc51341c5838a287213ac2d1065d025e04b88d882f300bc0bc4131805e0aca096c0ed026204b426d851304e900ce1b3803306d10b660fa809a859327841bb404f809e0cf20b4cc3b01da05a215dcc3b01da31d4179402f805e285215cc02f1429052e0a58a268287050c51342898512289a090c0310241085e10b8a26855f17dc51342a793b2289a136c03104d90a8e01882ee84fb09f4513411b8062046a14fc03106350a461488a26830b00c40c241cb8062072a0cec031033901f6018807c853700c41d642938966289a085c03102150a0629e8a2684f7198c51342658062099213bc77f144d09d62688a2684e70ae4513426f8502289a12bc031118509563968a26849300c428e423b8e6e289a117c03105b103fe07f8a2682cb0594513421d8062196a10dc5bb144d08662a58a26842b109c51341fb806213c20f1c8bf144d06b64e88a2682f71aec513416f9146289a06bc8a9144d034601884ea817700c41da4097917a289a043c8c1144d01de35c8a26806300c45104033860612ba018ca15036e13fc049803102f60ac450f8033012e0224037803d0986034415380868063035c0db8031142a13fc0198093012e02241e58a23142e12cc3db87b501760fac06e83a900ee039e3b1883480ef00c45118a1709661edc3da83eb0f460a0433289531152285415b8309079a01dc3c2823b0cde18940f181b50b0a0bac11785290b1d037604984ff054a0a9c05e81fa81af06dc50a84ff0066024c04b8089079628740f982a5054e02f420484ba812f0fb450a4087943a06dc0188a15012613fc51180dd143607ac25f8763142e0adc18484b308c6202a019c1b7142a024c27f84e709aa00cc00d801f00461d8c1528a1d143e03740744033812e28741d98031142a024c51188a901ae00cc15b82b1142e254c25986650f721edc3da865307d60ea418486ed0bfa01dc512876f010e043c13b403381ae2854049854d036e285404984ff01ce05ec01940e7944600c450a81b709fe139c0498223143a285c259866505021edc3da83a10692099c05480ab060e081431840d787da2852068c76d02dd025e1d98a150e1e137c50c80bd012d02ce51080930165020e0438041803200742804031942a288450c80ed107206b450d803105261ac450f8051093213fc04181f7078e285c068807702ca0ef4020875481a306b450d8a1901da00c414986b11072287c04183c7142e060c0688a25070e10b406b82671009035e14d80d6811302241e54083835a286c50c80310526287c04980d10bce0fb407980ef069203ac3b6823d0106039a109ca2501da0524113878c81af287c02b832d01ad06b650f81ad1429082e1fd88150f560412104c051014202741a38815049107a650c88d10bce1a520d6ca211432234410083ed0bce06b411e41d9825e0f120c4c1eb031203a450b8a1d0de60eba0e7ca1911a20b3415741b7805e285206bc337092221ec04380d70a0106b638788da832f07ac0f682c1144a0d740a98a1503d2079c50f80e50bce08f20cac3eb144d064e088844e8313126c1588903052d052e0f686b10295)))) (q (q (ReplayFast.packedGroup 6 0x285402a8a170e021bd40138a25064e35146ad83971baa067c01587fb0f4238945128055142e023c33289531142250c4b580ed1b560c9c6a2856110c638e463a8c3b184a365c018882f068a014c14d82850d4e36fc6e0810d108220ec0ab81590e4a02740b1844b143500ae0768c75057630941f285c8804f02a450a8a2107da28545108a1901da031427f8093044601a41d8849f0086023c02a8a1700ae1c0437a80691baa031415d80ed18ea30941f285c90ff607d461d8321142a288440e84ff0126088c3b18dab076219944a98d970b7a00b424d824d0bde039c50d8c8900f6009434180d306fa009c712802b0eda15241c382670c321ca41c580530d5e1acc19987c90a2a38ec08d40a983ee2854008876c80871db42a680a90156010a016ca19093e2854510809300a2034407e802c81bb19942a388870e3e1ab447a40d194321db402880ab11e503160478dd50dea1c0402b8a1900aa285c3328a15056e05ac21c8a1b040a14440a98743095a2034062801d014d031650c80ed057606943fd81690652286c2258c7500aa30941f28c8b0d061e6c2a483a502a630ec190808f1b56127c50b866512a6365c24d81590092178c0dd835103ba138c4178585068a18ac43086a7018a1e8c3e38856818b35141cf853b1b6605b40c28e3b091638940e540699432127c047870100ae288427f8a150126015450b86650112031415b816b0872286c10282570a22054c1f3841100d103160768a151442024c27f83cb0112039c50a8a21012600e42a6402b815600ac09d8109031d02ee3668db30c220612047c08f144207fc27f8a15012628740f983ed0792022406e408f9442287450c8a1503e60ec41d98749038901fe20a88a100fd00de51083c7069200dc11e408785aa061203fc257144901e60f1808700f101f60cc82ec80f31e1401740558bb62882018ca251c72122c1c180308067356c50f80a7005e06dc24d844b03d631d45108d9709fe024c40e817d11a6121c0d78179056e03bc0a282ad142e309465a84391916286461d81690eb2081403f87fb1b560ca401980ff0a1e1424267805500f2105450b8a2104e20fb406280ea80f3056412688fd0f96089c3418a231c4a119c725879b12a606d41c6829e806700bc0db81eb014e126c510881d01de13fc0498179056e10e41028a19028a02ec01780a7143e06dc0f5849b1442207407784ff012605e415b8439040a01344438a2311a606bc50b89530b0600fc0da88a10e7e0ab4243817d0a1e142403c802f036e07ac053849b14422074156817d0a12143c02a8a1f01de051427f809302f20adc0268887035e234c50b8953036a0e342c1803f114230ec612875918ea322c03f8169196a1fec194809b1b56365c6ad8855099237542b2824707da0e9c3dc87bd0f421854175882f06ca00cc299807d08ca08e443c828b0a3101e606880790a2e254c45088871442024c27f87b90f4618541f683c906ca0da4229830307d2165432488e103a6198203cc8c708da11ac42c87cb07de038412683cb067e01e404740bb83f602ec25680f481ff10540db81eb0936288427f809302f2207415b8439040a234c50b8145035e1e94256824d07da09c403c83c5018b0c0c5118953119102fe102873b0e85029e0078a20813b1d6447e8cb50f6a1edc3cd834b0d0620c4645890f176900f643189531445003e0178a1f07da024c27f808907620ecc18083c502b6057c097809d07f61afc2b2836906d600d450b823d0cca003c01e8a18813b00bc1f6809309fe0c041e2812f02b602743dc83891431027650f8855110e002c50c402d909a0f140ad81f080170134017800b09320272005c00b0cca0b34026802f144213fc0498201005a0c9c00883ed0602155c1e28035025e08f40a6803d0f72288c45087f70faa02fa04ec8d1144208042b484ff0a860ec40f4403d87da0e3c3b08713090617cc4508a22805b289422885110622054c3bc849f005a0574389400b805e2ed461d804d004616f450b8c271062002c0db82b100a20b340f5827511a205fc0ba83f30392073451084ff022a0d24316400b805e06dc63a8bb503860b3c61d83790b92002c22586cb0e2a0c5419484fd1c7228941588dab00a20b343c181eb1442365c40e8201078e093c5118e251142122c01e802f036e112c63a82311916158c2ae829f1ab500f605386fd094a123c08a803d0df1013601781b703d6040c017809d143e288c07f8a251142286402882cd12a617cc062804d022605343b680108227287c50c8051059a00bc07f8a25144606dc04e88a112a617cc062801f093607ac33d8145103a2882081ca170562131451040c5836e286424d824d028e06ec062887509fe2882070c1b7093607ac4368865144213fc40e81af11a60adc0708a170872160c10887c50465027650f802f036e31d45da81c3059e199416d85c90016112c50c8a170d9630ec61388310e2a0c5419481eb01de126c40e80ff144a288c2458e251b2a1d041668e3900a2071c1cb8dab049a16f404e82c70f021c346ad88af12760a7a07fca1f01fe19942e840ff805e06dc2888a21093607ac27f8093103a05e40a2818881eb00941264077943e0d3c0a08422805f00bc50c4073807e21c2017ca1f00a200ba037ca1b09f228940a98a151442024c1598a2305f60d7414b82810486) (ReplayFast.packedGroup 6 0x28942058069004a11c41f88145000a287c19b801f144a28540088a2107da024c0368a190bce043c028807f00ea13741ab80fd050d005e11b8017010601840028a1f142a06dc0088a2107da024c50c84ff1446015c013804f01b200fc040803501e5020603f84870cca0202041c061000a28540db8a1900d228842f380f3103a19940a2408192a604ca03fca2106921b9203eca15006e285a038ca231c4a069c0388a251c7209b203dc06d000a28642f781a900c201b42f78a15022228840498005143220e41f683d90e3201de034827f00c101ce24c8a1e80df07e451080a10c1901b650a806c806f001450c85e7006d01b650c8a1f00a2287c51080930042008c27f800514320fb4180833703b21cc2034ca1b143e2854032ca21000a00440f44061942a001450c88391439017606780b5037d016e61d81b718ea375433b868f01f501360a2804d143500de0db8a2100220fb401b40598aaa285202ac1fd0ced01262fd80dc808f0e6c02383f707a1010e04c8a231c4a122c0388361054500f627f82288063287c1a38814805b30941f24029844229fc115402780ae1c12006c047072a129c1c283370009002e6cb8dab068900165118a151432002c06b8055142e254c0028293127e287404681e0800b1e8c02a800b142a288404983ed000a003450e401d943e0e5421e400d942e09bc149866512a628540178057051209ec40282fb047618940d68355040e16140398150800b285405e8055142e254c00e81b10016035c3008dd51432050c3dc8653128629cc0c08a15054a28841f68a1f012600b450d80050006018438e8039009200a417f888101be04e41fd826100b20c5c0aa8153042a289446f83e2800b023450c800b02861ed402a8a1712a606c406b86010ca629cc15d80ed18ea30ec6128759000a23f42e48a1f142a0034152839714420fb46ad819f1a8a024c6cb844b004e36ac1cc8c8b0d060c5403787a1032a20bc65b83450f3609a436882850fd20c8c6d9806502da36fc2de83bb0ec5009e0468a15054a28841f68026805b1ed403e82168053287c030843c804f28545108a1901da024c005862d0a2614941928517050228940a98616803b007450a82a5143e28640058055142e016c0138a19003a016c0058a1509560712013ca1b058a0edc04287791449007650c800b142a0a943198a1b01ae06aa007c6db0105002e510801d011e002c5108a1505de0a940f98043004e286407684ff0126015450b866512a602cc02e85ab01aa01ec50f824d001e099c01487b90f460ccc3b085df06b20d6c02883c507b604bc0d084fb027100a628a828f144900761f68a14801f28541d983b10b69002e65a800b1912010c0768c7502d230ec02a8a17011e19946128a151b2e00ac5d287fb07ca0c84194868306fa152400787a30f6e1ed450f8d5b1a8a243c17885c101b60e5c3688bb501821fa408b82ab03461f8400e816b0f0a0b446ea8e3b010d00765108a1507da009c0c9828d088e37546d58e250339003e02a8a170086023c332802712a614543fb893f05c21054455878500aa285c3328a19142a05142538a25144213fc049885707de0bdc06a800f10aa0fec50f805100ed005e51084ff01260f2c04480a4801f288407684ff01260efc32e80b10ec610c421981f903ee0a0c26981c101d600a4424400b804e288450c8055142e023c3328953142a287c007801d00aa309461d8a21142e023c50c80ed004e1994021800f174a0c841f28a1f005a0e5c50a83ed1a8a32d46ad8c751b2e1edc3da890f05e22ed4061811703260df46d580af012a1b443f48db31baa002c00b8785030a0b4471d401d8a2a24fc1708a2511560072016c00f1442015450b808f1432009c50f866512a6122450a87a311620b84512801d8f0a00c40168854801f2884047802703d6010c27f8a15012605e411a82bf144228540988a1909fe0bbc1528a1f0126015450b83ed002216d413380ad03de0074007842f100a00f2021c027144213fc50a809300aa285c047866512a6286c50f807f054a0bbc09880c900d2286c0f584ff0f4622c449f8415008501a61f6801100d21f543dc806d03dd01fe65a816901da0aec0d287fb05c6015450b808f1436026c6ad8a1f0896322c63a8c3b1b2e37540538a1900aa285c0478a1f0cca254c03f88a110c6250c47787b9093e286c28881eb02e60824336407f9432288402a8a17011e286c50f849f02a6144465a81eb09fe2854049809d1c76286c50c81530a2237540b480ed057606943fd82e31442015404780270136356c50f844b03d6322c27f8c75187630943ac8a151b2e105445588ad00fe1d7c364842f0f0a36ac1138025074a056412688fd00061a0c3cd80db068a00b442a856507da1ee46a280390da209a440387e9010102763ea83ed052e02a46cb8055142e023c0768a1b143e1e8c1cb82bb034a32d43fd8d5b1a8a1e844178e3b1baa05a4171809b0896322c63a8c3b0cca309400d86df013a36ac71286d104d20d143f480bb016d02a624d8244814f289471c83271a8a36ac1cb87a1105e09a41a2828506460a6a036ca21142a0fb450f8055142e199400e8771001e1c1c27a4069943607ac27f84151142010e03f83b300d900c650a80a701da07ac50a849b009a207405f82b7017100b61fd88870b7d009e50f808f00ae)) (q (ReplayFast.packedGroup 6 0x288c4348034800300041aa402f800200ba021c001005d00fe000812c807b000403c40378002052a01ac001064900ce00082a6805b000417a402b80020462014c0010501009e0008276804b0004192401f80020b0200bc001012d00560008254802700042bd40118002086a006c0010329002e00083c2801300040b740078ae2000600081b7187631d40038a1f00ca2852003cc8904061a0a000c00100222852000c001144206dc048800909fe0f241f080071446018403e8069002e1ea41b982950bbe1dec11f878504ba1fc4083800b056e01da005ca2109fe001429b80c7045d00266d5800114420ec4005800507662864422800d142a0474086801700fa01ec0348d97144201840028e25057630ec50c81b718ea375441c85e7006e0a8465a807f043a1e6c0168a1f009200ac6ad82d900a20cdc0328ba5176a0c5406d861905561a9c029814f050a36cc0b680710012109428380f90b6100360308a21036e00040488007144601f403480170f52278427f80250f0a28543bd83ed105a0f841e283030669002e0028073143100060038a2300c201f403480170f52001450c800b001a004c3c28a1500020b2403788448027001450c8a210306062c1a48a1f002621cc3f88381023e285407583ef10b5004e0028467000a28645108183031611b4124400d8016286450f800500da0034071824d066e001450f8a1909320072006c00b1432001450f80130016287c00b8a2109fe001450c801503f20ecc0458265001a0cdc002400d8702109400640138ad20a1c0148346801b01b451084ff000a28641c083c105d20b34169831f0a3e110c0b383c88017287c036800d049a00a403080051432003450f800b00a2288c03e8069002e1ea4510818d004e03f4078810100262114000878514422854049801f00d1009e0db806d00c2001450c8a21049a038c0c5818d144601f403480170f52278427f83ab00660014036824d07562864071818b019e009c0088a14806712040aa80b5004e00043c28a150126121c18281bd009900a60028a19036e014424c805d0372231451084ff005201f43328060805328540498487005207b415b820c804f06dc51084ff0fe208f40458224801b001c50c8a1f00a201840028499144601f403480170f52288427f800d0316060c1a4802700be019c233846d08de115450a810b0e2621bc1b38093023e04ac3c4885a804f287c09a8a14801b286450f8051000a1264006800b00c601f45108061142a024c1ec83ed0e3201da006c37101fa03c4006401f82d60bda006ca21142a024c07b400b9432001441c8a14800f36ac036800514320fec4438a1f093200cc00381870c120b2c20d824d00c60ce2003ccb500f606dc63a82bb1876221c5da83790b920c546ad8d970f36036c0368dab006605646ea8a15007e370440b8035142a045c61d888700b22e9403d81b718ea0aec5da83790b920c546ad8d970f36036c0368dab0066056450c8a1f00a2001424c83fb1baa04140138c8906561eec3f5814f00aa0a1401e8c25000e048c50c8061000a287c24c803307f6041401e8c251446005c7128dd502d206dc63a82bb1876221c5da83790b9201ec18a83290136356c6cb879b01b6002c0298051004e322401f8dc1102e285408b8ba500fa01a43d480430cca007c50f83fb1446005c450803f1b82205c6df8843107a01a44f080030cc2096c31e89050019007e1c6805b003e351201ac035050a068c0a785cb006e309201aca151c4a37540b481b718ea0aec61d8bb506f2172403d83150652026c6ad8d970f36036c005805300da056403e806100e2199401a8a2300c201f403480170f52365c6ea814f0246200400fc6f1003d00f651081b7142a024c0368005007a286201fca15022e28840db80931876221c02c8ba51c4a37540b48c7505762ed41bc85c900f60c54194809b1ab6365c3cd80db0016014c036803302b2286450f8051000a12641fd80170d4e0a1401f8e39020a009c644832b0f76053c6d9816d0086190c2f48007007a309201fca23002e122c7128dd502d206dc63a82bb1876221c5da83790b9201ec18a83290136356c6cb879b01b6002c02986a7050a06cc50a806d00660564090816d1b6600d40a7403d82ea0f1c15882590eda1d3a01ac5cb006e3092019c169036e31d415d8c3b110e2ed41bc85c900f60c54194809b1ab6287c00b8d9700c2389450c8dd50032043430c80530066285450c8a1f00a20fec00281050932005c51084ff0542179c25a833700fe109420f82870306137407c839307220b4c518826305f100ce71c80331432287c028888707f61c0416585f4806732d43cd8a15174a036c353828500e205b46d9814f0f761d4c6448033059a00ea013c0051432124c51085670096127200bca21036e28540498061000a28645128493081601b427f82a10022005c01383d9049a179c071814901e609241a4823d044e084c29883c905ce01bc2188517062e209c23683d703a20f4a013c06100fa285400b8665003f06dc0028a190bce03cc51083ed012601b403481450a9a00f43c54017942a28841f6807d09fe006400f801700c2001403e8a1f144a28540088a2107da28645118953006a015c196804f056e03cc03f810f081e009c064866509e900d60308005142a06dc0088a1914420ecc4228a1f066e) (q (ReplayFast.packedGroup 4 0x1424981531446007c50a835d00060fb45104007944a007c5114003942a10ac0948415000e144c3e983c502be04bc2ce4001801a285450f80050ade288c19b84991096179c181802b004a007c510851305fe065c0088001142a0b3400c82d70cf60ee40a6819a8003007415a8a150ade288c0cb80250fa6144c51080170002002450f8499066e014407680150f1e05dc3b1849b009200c444d80030072077c330836708fa009a00eca150ade288c0cb80250a26288400b80010012287c24c833700a203b41268347009200c40018135007200740ed81df0cc20d9c1fb83f90ed2165a006c0051446008c50f88d1142a15bc50f8035001a00ac51082b5055a11cc09e8093059a014401281970a260f14010849b009600ec017404b942a287c02880210bce03b412680e906fe058403580a30f5d008e50a8a1f001a04f40048a21012601440768001004a065c3c78513093600841e24011942a0b34128837f00222042010ca1f066e008c010812f0e61003650a80090ade287c5108499066e0144076804b056e0ac40008025002e083c00981970a261e1400686db0b0e22e400e86d8809728542b78a150012287c24c833701da00040128017041e065c3c780150f0a032c12980310ac9012650f8499066e01441a3828710de1bc436d4035942a) (ReplayFast.packedGroup 3 0x50c8a150002000c0028187038a02345114003943a000650c80011436002c019803d0025000650a800303da03b400282cd1442024c1f68001144a124c0a98a1f10f60cdc02880070032006c01c81a902220114020804707b21c6409a8395001e0e741fc81d703ba076c1b3847d08ee131c2818584800f285450f8051144a21ec0a9849301da024c2f382cd001607b4003867b09361034082831301ca0a740be83f9086a142c066883f0e15000650a8a2107da0002003ca1502a60b3400581ed0cf6092c01b809f007e08f2001c0050006065c5114003942a010c16680570006288c016802914420fb40c94003800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008944000000040001000000000000010044020000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008944000000040001000000000000010044020000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008944000000040001000000000000010044020000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 77, 86, 90, 100, 156, 174, 206, 210, 212, 215, 219, 235, 250] 0x400080008944000000040001000000000000010044020000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
