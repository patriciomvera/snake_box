import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2e45b897)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xea1a432825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x10f1ed)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a453889) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f22e45a839)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239454869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622bc4782f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba1542681d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13623445883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235469895)) (.fork (leaf 0xfa1b43282d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x110a1f)) (.fork (leaf 0x1c22844e891) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0xd219c31847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de33c5786f)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1ea1d432855) (leaf 0x10760740c))) (.fork (.fork (leaf 0xea15422815) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0xe619431823) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d632c5586b)) (.fork (leaf 0x16224446889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c63857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a875)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d2394718a5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b448831) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2dc53837)) (.fork (leaf 0xfa1742d855) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce38c63867)) (.fork (leaf 0x18628c41803) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x10e1d1)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x112a23)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1161bf)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e2644b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1181dd)) (.fork (leaf 0xf21d439855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x10c151) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5589b)) (.fork (leaf 0xd619c32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x11218f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae34c63857)) (.fork (leaf 0x10a16f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x73066)) (.fork (leaf 0x1171a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12689c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc2782f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023fc7e881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1bc33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1722644a889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21dc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba15426845)) (.fork (leaf 0x1da2b45582d) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe61ac31843) (leaf 0x120890))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13625c49883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21c434865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be2844f81f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239452865)) (.fork (leaf 0x1021f43d86d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1ee39c5b8a7)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722dc53837)) (.fork (leaf 0xc21742d855) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14622c41803) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234467891)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea19422825) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1171b9)) (.fork (leaf 0x1021842c851) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1101e9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x10116f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5d03a)) (.fork (leaf 0x10f1a5) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd219c32863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x11b806))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1962ac45883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3646a855)) (.fork (leaf 0x1da1b42682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f4768bd)) (.fork (leaf 0x14e29451883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023c4768d1)) (.fork (leaf 0x114197) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846f8d1)) (.fork (leaf 0x10a175) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61d439833) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc53827) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3446788f)) (.fork (leaf 0xf21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x102a03) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ba1742d84d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822844e899) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045c8a1)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e27c4b893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ea1d439865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe61ac32863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14224447889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021c437851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e42c839) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc54831) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822e45a839)) (.fork (leaf 0xfe17c2d81f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c64869)) (.fork (leaf 0x11218d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1111c5)) (.fork (leaf 0x1ce19c31827) (leaf 0x12581a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc33837) (leaf 0x133836))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xee19c2b847)) (.fork (leaf 0x1da2b45282d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xca18c22825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2644a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1131a7) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0x128820))) (.fork (.fork (leaf 0x109147) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da39452865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2e45b837)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x20220438841) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0x1d61bc35863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e27c4781f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0x104139) (leaf 0x1161ed)) (.fork (leaf 0x1aa2744c895) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1141b9)) (.fork (leaf 0x1021842f851) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5a034)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e29c4782f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(bitC h 27 1 3 (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15623c45883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1da1b43284d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822844e821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c631c61883)) (.fork (leaf 0xde1a433847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c4778d1)) (.fork (leaf 0x110197) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1141df)) (.fork (leaf 0x103175) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c31843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21c434867) (leaf 0x12789e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea39471865)) (.fork (leaf 0xf61cc3585b) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1101b1) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc4b837)) (.fork (leaf 0xfa1742d84d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x15224444809) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4c821) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045f8b9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16e27c4c897) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xce19431843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3ac7186b)) (.fork (leaf 0x11718f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e434859) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc56891) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc4c839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x10e18d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x202384688a1)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1942a845)) (.fork (leaf 0x1da2b45288d) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219431825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec3b873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x10d1a7) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21a432829) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x105147) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da394628a5)) (.fork (leaf 0x1021f43d83d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x17e2ec578ab)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc21742d81d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14624c41803) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ec35863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1101f7)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1121bf)) (.fork (leaf 0x1ca1d432825) (leaf 0x122894))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x10e1dd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x104151) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2f45d89b)) (.fork (leaf 0x10218428821) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x10d18f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0x10716f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x6d05a)) (.fork (leaf 0x1131a5) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11719b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021e43b869) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(bitC h 30 1 2 (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 44 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2d81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728a9)) (.fork (leaf 0x13a2444688b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc3384f) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c629451883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644b889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1c61cc33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13625449883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x15222414809)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da3a4728a5)) (.fork (leaf 0x10c17b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1922a444809) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43282d) (leaf 0x12a824))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422744c821) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19631461883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d432855) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619431823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224447889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021c436851) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d236464889)) (.fork (leaf 0xd219c32829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10d1e3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc48831) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0xbe15c2781f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e2444788b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce324638c3)) (.fork (leaf 0xde19c23827) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2b44682d) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1a432845) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a2744a893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec39863) (leaf 0x130830))) (.fork (.fork (leaf 0xe214426849) (leaf 0xde13c1780f)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3b86f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c64851)) (.fork (leaf 0xf61bc35863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219422825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x102139) (leaf 0x1121ed)) (.fork (leaf 0x16a2744c895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a452889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x10aa13) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x19e27c4788b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5702e)) (.fork (leaf 0x1ca2d452825) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc33847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1d6394718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13623c45883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba35469855)) (.fork (leaf 0xda1942682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14227448821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a631c61883)) (.fork (leaf 0xee1bc34867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x114a27)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x10d1df)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x132834))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec578ab) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61dc3a873) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da39471865)) (.fork (leaf 0xfe1ec3585b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x14227c4e89b)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xba16c2a81d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce38c53867)) (.fork (leaf 0x13224444809) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1141f7)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2644b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1d439865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x11318f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c69857)) (.fork (leaf 0x10c16f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x79072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a232462889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43a839) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2d857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a473869)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea35462855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda13425845) (leaf 0x2023f470881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xde19c31847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722844c889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21dc2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xda19426845)) (.fork (leaf 0x1da2f4568a5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac31823) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a625c49883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b235c64859)) (.fork (leaf 0xf61dc39833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21a432849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021f43d85d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1da3ac568ab)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc21742d84d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x18622c41803) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e234467851)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1ca1d432845) (leaf 0x122814))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2744a815) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xee15c1b817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1021842c821) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1181e9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3646b897)) (.fork (leaf 0x10616f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x1111a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10f19b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d639c718c3)) (.fork (leaf 0x106a0b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213425845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15629451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c23827) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023c4768b1)) (.fork (leaf 0x115197) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21dc39867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x12e25449883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x104a07) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1da394568a5)) (.fork (leaf 0x1722d452895) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19226444809) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1c22844e899) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ea1d439855) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xd619431843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d638c658ab)) (.fork (leaf 0x16224447889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021c437831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d234464889)) (.fork (leaf 0xd219c32849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822c457891) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722d454839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c54869)) (.fork (leaf 0x11518d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12c828))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x85)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12589a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e2744d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ce394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xa213c2684b)) (.fork (leaf 0x1da2f45682d) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2644a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc31833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15229c52889) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ca31452865)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1de39c678c7)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12622c41803) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda19422825) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1181ed)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1161b9)) (.fork (leaf 0x1021842e821) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x108133) (leaf 0x10e1e9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3646b857)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x10e1a5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc4782f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 27 1 4 (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742681d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19626c45883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c22844e821) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0xde1a433827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c4768e9)) (.fork (leaf 0x111197) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116a2b)) (.fork (leaf 0x108175) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a228448889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ca38c52865)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xba16c2681d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c53867)) (.fork (leaf 0x19224444809) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ae35469893)) (.fork (leaf 0xda1ac3284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x14227c48821) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023045f8a1)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45588b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xce19431823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1de3ac658ab)) (.fork (leaf 0x12223c46889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c63897)) (.fork (leaf 0x1021c437869) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x107145) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2744a88d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e434839) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc56831) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a473869)) (.fork (leaf 0x10f18d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023c470881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xee19c31827) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1d639c728e3)) (.fork (leaf 0xee1cc33857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xde19c27847)) (.fork (leaf 0x15a2944682d) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xea19431825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1341680d)) (.fork (leaf 0x1101a7) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21e434865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x107147) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da39462865)) (.fork (leaf 0x1021f43a83d) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x1ea3946a8c5)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2dc53897)) (.fork (leaf 0xba16c2a84d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3a473867)) (.fork (leaf 0x18624c41803) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61ac3182b) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1111f7)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1141bf)) (.fork (leaf 0x1ca19422825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e2644b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1151dd)) (.fork (leaf 0xf21d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x109151) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec5589b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3ac658ab)) (.fork (leaf 0x11018f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be35c69857)) (.fork (leaf 0x108a0f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x72064)) (.fork (leaf 0x1161a5) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19231c62889)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744d895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d639c71863)) (.fork (leaf 0x1021e43a869) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b81f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3382f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629c51883) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1c619c31823) (leaf 0x120810))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a625449883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61d439833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3a472865)) (.fork (leaf 0x1021f43d875) (leaf 0x114621440))) (.fork (.fork (leaf 0x109159) (leaf 0x17e2dc578a7)) (leaf 0x1ea2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a631461883)) (.fork (leaf 0xde1a433863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d432855) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d638c5586b)) (.fork (leaf 0x14224446889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021c434851) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x10f1e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b454831) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2b81f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239464869)) (.fork (leaf 0x19e27c4888f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x87)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1dc33857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xea1a432845) (leaf 0x121892))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10e1ed)) (.fork (leaf 0x1aa2744a893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x420740c815)) (.fork (leaf 0x1722a453889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61b435863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3785f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de3ac678cb)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x75e7ca81d71f2d0c3e77483d31dd50c3614c812a86173aec76843099e52075479543039f6e0c0a183c3fd16990c164128b4683b307647e0430383b23efa180caef110e2cba17ec2fd168d0bfe1ff8b4c83b33eec0ec8fbc85fb2bdc3b2881c85e7247c17942fb8ec62d4217ccaf316bd0bde3cc8a6a85eb05740de42f3923a06f210cc21916850bc61fe8b4c85cf23345a842e3899e2ee426842df968e2bdc40e42db83b2176a169c58716a50226044868d16950b465a181870a6607d2042c083010a2b545a542cd830e1322165cb430ec21f2a164c3d1079a06fa109c21316850b1647b8bfb11f50b0e4e889d303790afe2dc8582857b16f45838b46810b02143f942b7968e16e40508264856b04bc09881be85672d1c2dd80a504c90ac64598a2b14010abe489891703790ab65a082ab084206e4160834085572d0421082a9810603d2153cb410842022407a42a59fba3fb2100c2011c650a8e1008e30854308047174295840238b2148c2011c5504460888d46851f04446a2428d8222350a141c1111a8109d60888d3e8317062c69c4273831634da131c18b1a6909860c58d3284bb062c698418d831a346a12cc18d1a31095e0c68d1684ab063468a4253831a344a128c2311969093e1188cb2849b08c4658424b846232ba124c1411925082e1058c82848b082c640421b843631d211ac21b18e507ee632823503f6315a11ec23518a508e659f8770846f2cfc325422f96720b4a0b7cb3902dd083e20c8b4c841322d45a742079c8e233472442019c4e000471441f5841e2d0a0f9c1210046049a0f5c08300f907a64ea89d70379063668781cd1a21062e6968d2f031306243b38769168e06345a84189968606240c58b470ed62d420a2cd1d173a347a088cd3b03a634f2081c10319c9002e0058cf519ca05140058203046233d40888ca5196a331c0058cf719ba33420a2ccb9172a32ea088cce519362e2464e400b846e04441188cb7040632a41178c99041632240a281eb03e607d410081e900163fac7f48c188017002c61341e983d230d2100c207187d07d61008c4c83e707d462e41eb83d631b20a2c20918f5044611882030282082c10d8ccb199a32e465d8cb5194a329c64d8c95190631d408881fb03e6315462b8c51188a0514621411198ca044462f423799c2334211ac2351882071c621423583e63112118ccab039e32b2101c141045e325a0a0c231046a080c0fd81f318ce31a46308c5518ae31446228141188508d610d8c768463082c642422f845e086c1048c78845f082c643421b98de000c638420b98fa072463f420983d6080c63541eb83ea07ac62d41f5840207d46254201840e080461e4207840e08247f48fe7182d08260058c24840f07a4619420383d607ec62c41eb83ea07ac62441f5840207d461d42018402080c7f38fe51829080e0058c22840307a461841fb83d607cc62341eb83ea07ac61c41f583ea07ec7f28fe3182507ee0058c2083eb07a461741f383d630dc0f981f51fc23f7c60741f5801630720f9c1e9185507ae0f581f31fc63f8460841f38016307a0f5cc2d03d32cf4614400b9672306a004c00917a6002a0f3c00917a2002a0ecc009179e002a0ebc009179a002a0eac009178e002a003c009175e002a002c00516de001a0e9c00516da001a0e7c00516d6001a001c00516d2001a000c00116ce000a0e6c00116ca000a0e4c00116c6000a0e3c00116c2000a0e0cb3f16762d6a0dfcb3d16722d620decb3b167e2d5a0dccb39167a2d520dbcb29001506c658c800a834b2c5c00541a3962a002a0d0c9b10015067e4d6800a833b236c003419b91a6001a0ccc8d1000d065e4538002832b228c0014193913e000a0c8c789000d063e3c2800682ef1e0c00341758f02001a0b6c77f000d05ae3bd800682cf1ca400141658d62001a0afc6af000d057633a800282b719bc00141598cd6000a0abc65d000d055632d8006829f189c00141478c46000a0a2c6210005050630f8002827f001c30e8004827b001c30d80048277001c30c80048273001c30a8004823f001c3098004822b000c30880008227000c30780008203000c306800081e3000c305800081df000c304800081db000c303800081d717fc00440e98bf60022073c5f5001103962f9800881c7176400440dd8bae002206dc5d5001103662e9800881a3174400440bd8b9e002205dc55f001102e62ae8008816f156400440b588920022059c30d000902c61858004815f0c2400240ad860e0012055c305000902661818004812b0c04002409385fe0012048c2fd0009023e17d8004811b0adc000408b85660002040c2b1000101ee157800080f30aac0044077834a001203ac1a3000901ce0d0800480df067c002406d833a0012035c19b000901a60cc800480cf055c000406582aa0002031c0bd0009018605d800480bf02e4002405d816e001202dc0b500090166059800480af02c4002404f815e0012024c0ad000901160558004808701ec000403f80ee0002018c073000100b60378004805701b4002402980d20012013c0630009009603080048047017c0024021805a000200fc029000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080150005003e000801300050036000800f0005) (ReplayFast.packedGroup 6 0x111c735426384c60a0c1038e4c8507112472d4263888e39a2100c20104c6118c70b426388963892130c2a304c2118c70a42618896388a12ac2a104aa118c709425588963882125c2950496118c708424b8896387a122c245051a031c6928262848b10946a8423d847a0a0c13082551a4508f62128d4e846b092c20e842f048a08d411e844c88bf1d0c5a24409938e1ce425843f39e26083c78840f7904e20ac416882907e623040e0863f11ee0eec20440f5968200f407b80f5067e2dfc1cc43939dd23bac1c9845e8a47072433d86768a432d3421a83e880fb072406080a100f914765698b4e86db0b045a5820906da24ea28cc1c9014a01f228bc1c9010601f228acb4d13360314201400980122cba180c0090601144e1e18bb90789017602e80450781144602480610781143e1e38b87078114365a287fb17be1fe2285c58716a502fe0e780be8a0b1f345a145038b062d4a264c4c916a114064118b4689f7207c5a344f98fee2d1227bc7f5168913d64108b4689e71f445a143a7874e2d2a278c0011155139e5008b4e89c3288c5a844df94322d4226eca2116a1079e0f385f881f303e45a04405880a2d3226dc403169913662008b4c89af215c5a444d390aa2d22268c1cf0d71133e49d8b4a8473062411c42b980020ae2266c0a9167e1a8a0b0c1cd02c10ea61d48b4a87570eac5a543af875e2d2a227c1d5089d0eb61d68b4a898b074c3c544c3839201f2079c0f3168103f607e8b40898303d45a044bd81ee2d0207dc0fb168100be0e3802e842b08545a144bb89962d4225cc4d316a112de2688b50834f074c0d3421184222d0a038c00300e112d60c48b3f0ed912c60e6873084d309a45a3426b84d62d1a133c267168d09b61368b46895f280c5a744ad940a2d3a254ca07169d129e5638b5289470024597449d957e2d4a24dc859169112663f98b44892f27f45a74495958a2d4a249cac116a512460e4867684af214c5a4424d8012180a10dc4e109ce2d72063c257018e340c67d8cf9026e2d02066c0cd1699031e1268b4119a2335410d8cb9018e32ea19bcee9066e3baa247cb5315ee0e42246cb510b862d440c381448917034c06781b889132d0c0bd821d0431121e14c804d024112166be87d71afd120e4bb897d16bd120601581be889b1134631443b88763ec223fc43b1f5d09361268cee885f10bc647441d883a327a23ec03b005a0d0a23dc31b063e2a645314479968e029c14c826488ef2d143438475968a20ac3fb44739f162a547c643799d320de474d44719b9e20bc6e8446f9dd225c47754099868202641a14467800a06fa231ce0d0492382a230cddd1bbe373c6e88dc3175a36ea22fc97916bd117640e8b4687fb2d341fe8b8f0809116e5a080f5171a03ca22cc88110a5115e0c384d088ab0d245b9834488a72d1c2e1809f04c9114653b83c8842f085c5a143e988022ef41fe437d95320d9453142bf857e2d4a14fc5c304c9093e3ca879b037909265a4829f110a2d0a118cb430eca0d32101c3e912e22d2a0c6c7ab0f5a06f20c5c4cd16a1051629e837c82831e9c3cf81bc82232d143fd8bed0fed040e5a3875d1052207a07fc125170e04aa06ac3cf07962d72005c14508a204440c5820b1a56063412782490016050410182311a1633e46868cb919a203fc65c8cf9191603545a040ff9926329c0818cb919f203fc64d4103996a328c6598cc919ba040c67842498492330c6688cd8849f33441278cdd19e6002c6864451884a35520a2cd671aca11440a28d5688a3082c6938273051e09662128d5284170964228824d19e6082c1278cde88a334241268ced19ca341c67d8b9919f109361058cd919a1086e0fd8cbe841707ec1248cc483f7093422884530416086c22681fa88a710bc6484451883a3282226cc5f00aa3182225ce19000e386a224ce55000a395a223ce631cca0c7c5a644459e3e110478e443f9f0214a47c1443b969e3eb41ba8faa88733f340f38fce84a33f540048fd6849f09246648251083a080c6524249849e10e4217824888731074651442f99162d146468089168110966a48b490f5e352a103ce49040e2d441778e4684cb09945a3442382fa087410b441f968608840238212883b326c0548c9c88373a4c7538ea91d323a6c7468bc31d090b7e5a3876510f60b7a20ccb4b05820eba206c1c1039e06fa204c90916bd0fce47988fd0c7e0eec0e0890116bd0f4e47e88f7033218fc0e043bb91fe0eea1e4ca6b17fe29921dfc7f916890eee48281c0876f29dc53443b596962d1434387f287673d942728f6682d72d140b6816b0fe90e661c4837f037d0e5604f81be87273ba4775830f12fe2d2a1c8cb53157e300c563426f84de2d1a049c3bd01260f0a1bec2ed09910dee4e089c303790dde20b8b4c86eb2b845a2436f856a00e407b436d95a22d3a1b5c869168200f407b4369830a09921b2c8e111c606f202ac64900aa2d0a1adcb4b127a2fdc49f435593fe2d3a1a9cf65145e3d9a1a7c97b130207021a6c7cb16850d2e2698ba109990cf65a3817f04f6099a19dcfb30b923ed219ccb4910fa215a19bc97512e6070219acb9f04290cce4e689cb03790cc66c18d9686432d443b18320865325045a543278ebe207217ccae905f10c8e5a182191742084a190cb5115ee0b0c18bca1d17f6288218ac7611431)) (q (ReplayFast.packedGroup 6 0x25c31a46699eb23da2333cdcf10623742332cec91dba3bca331cb4509ee2fa427c41fb99a207ea330c0870b95197e6be87df1afd19767b28a411ecd0f8e6be82251afd08c677483e31dd505565a182310eca055232dc5c50b6e125232ccda51b59195e0948093056919566e788351ba10d3e774834f1dd513d627a816d08b9002654b80088ca70bac26446518a7e2d0a05fc09b017d193e47b8bf911f1193631f88f68b8f2bd42e38b508c97373c41d8dd089e70ad425e415582aa13ca324c0a9077918e641386388c7b18f45a84613968e20a43094153811213020a6ccfb19f205340a981be8c8312c40de463d85d60d2a0c7c18f077d18ee29d824c8c7320b45af46379dc23bda31ac07f098518ce71a82091c6d014602885ea849f093c5324631952608c2317cf4b1eba3db2316c8cb152223f2101c203037d18ae7c5853f1f1918a641581c08c4f2d3426c8bbf05fd124634084908c4b20ac34b84f48c4706440ba85008c4311e430f818909bd187e5a385c3030e11e20b2c49902ca0efa30ec90b120e2d7a2ffc2c50bfd17e62fc8b46859f032406581b8841308241678b4a8c372d1c04f826700bf017c02d80fa8c332a2c5388a6c84d709a45cf826a8c2f032406585ce8c2b17bc10b46138eba1402308c2ef12c20ef2307c21d0819183604c85cb03bd182e3d0879d0379182645788bb09e1181e21a80c5080d0c5e18b8b508c0b1e5c3c981bc88db27645a9846d139e2d42301c18302c118063d18a9914c517fe5a881870b86123447d88f705de14fc26445fd8e7e13da2fdc8630f3221722fcc695105617de1828bf109e908ae2dd85c90939089e113822b059117d65158a2d038117ce34785228be3092426b426f968e09b45c5826e866b2d0c19a82128bdf0a4c14d8b5c8bdb0b0415c45eb8066032c0d5802e8bd30bac15c406580ce019428145e790d22d0406482aa8bc72d4c2dd85030bbf090411f81b88bb7092412b45d990f2217c26b45d7843a088416445d5835e095a2e9c28b09ad17460c081608b9f11ac23481b88b9b076c5d281dc8b97087411081be86970d2c5a8437586ea2d3a2e0cb4702f609ec13444518f3211422dfc6c5092116f64e289c7037916ce46284f08b633bdc77c830f1dba3afc76445af96921e3c431849a8b571eec3d8849a81fb2d0407e8b81097916867a28f5a8b3f3d147ab42a19e723c54150459d9dde3c022cdc2911dbd16667628ede8b2f3b1476c45939d3e3aca2a7ce751d11112e73a8e8e888f112c22345499baa37a22a2cdd51bdd150e2928dbe8a8336a46df45399b523712212c4251b2d094e1298d748a6b356c6ba453184a635ba231cd5b1add112622485491de1112614885451db50a4614885431d8d0a4613185411d69098e12584631d41092e10384491d15081e103824b04c60a4471e4207840e39da125c531049614e470045318a5a14d46f5452d8a5614c46eb452b8a4a14b46e045258a4a14ac6d54525884a14946cc442584ea10946c2427584a609d46b841eb839207aa129c25d04a635721b7c017002a2d04062836e881b0e24481890d06fe1032221cb490f422204363885286431e744de81cd0ec21ce43984101820203bc190443f95461de221dcb210eed10e659086a487df2c84327438f88860fba1c6c443071d0b6622182d885af153c16b41718a9e05c2142c5eb071908f62f5828483f707ec674823d087e340212ec1fb04ba10e467541d783ae10ea2a9c1d70aa5152e2a585528b1f3d8c7b9458b9ec63dc22c4cf611ee1161e79f8f508b0b3cfc7a745839e1a10722bdcee71df915e67728efc8aef3b9c77d45759dca3bea2b8cebb1da515b674a8eaa8acf3a5c75545639d2a3ab22b0ce971d59157e14a8e80840337d4100455d9bee08022adcdcd1bc115666e58de08aaf37346f1428f9b4236da005c00b1b2109ce0058d8e83f709cc0fd8cc084e732f466b42519f8a094212ccfc51f91031e0638d78848b031c6bb400b818e002c6bd420b848a357a063c55704b20a3c13980c7041634a22abc2451ac515561228d6084a33f1c12841d99f72076221dcfa90875154e7d3843a88ff3e9423f454d9f4611fa0ebcf7f03ad152e7be81d6889b3dec22644459ef21132217cf77085d107678d841c85473c6415143099e2e0c242228f2286130c2479745499dae151676185439d62150674e84639d0e11261038e72852b391414a428d9c860a32141ce3f0505111e71d8262840f0a4422384491c72081c725444988923962223c4471ccd0806704820084c3381c13042559c060952225cdff04950a4629c8291089637f42318e0e8897112c70e45399bce14d66e985319b7a14b66d3852b9b2a14966c084259ada09d61298d5884bb33fc11e4253887e109413a825d1a4233f41294425884a353221fcce7087332f4669423598a208d2152cc4f04690946152825108723f4a128c2511fb50a96152843f08723f4221fc2511fb1075e0eb8f93087e3e220ebc1d71f3911362268f91087e3e1a226c1d71f3510be2178f8f087e3e12217c1d71f31107620e84451e4d10761848f3285470a8c2228f2485470c2479842a18542111479042a186123cb214ac2950542081c72942a18892398214ac4471cdd0a361468295040e394214ac4491cbd0a362238e6c85070a0c14682071c9d0a362248e5c8507) (ReplayFast.packedGroup 6 0x6f23aec223043e2d723adc9bf15950036007800d16a2173c2dc818503151d665368bf314c51d5e6ab85351b0e36241f18d6908c51d4e0bb81c08ea31cbc30acef31dea11bc76a8596889b1aa4394422d9ed21132114c229045a0b221bccea306f21b4a2adc87d04ad093e53b824e8aaf156c2ab8dcf1ba2371c6dd8bad1b71183e5a28ad302c907a636286c703d1161e06684d288bf1d0422f873f0c1e07822c2cb43079e0f2c2eb861487e70fcc2c3441d883a161a141c41d0b09095612a8282848b09146c546bb818e36322c3c6bb0b0d0c2635d8f4c852b0c247778f06851b0a3431982951d051d3e1468e7e8d7b0a3473e430986121af2151cf0b05451946550865085170a2c5a0407580ea2d423a2c1390e891ca608987288e7b04544ea8365041213c205fc01b017d1a2e3458b4e8e77044c39e46b3922a1cea2e3caf9168e2bd42e386b28e9b2d34218831309b518462e286108bb317645a445bf8d0216fa22bcb510b72115a158c2b1169d168e1ba85a28067013401942e988d20ba238dc90307322434217468f9eca3d9c1d9871a89972d4404880b1099519e634786790b7d08be104822e8a6b155429a41278136049a3a5cf0905451d26323834c8e8b1d145a741e78a4e079a3a3cb53122a2b5433947458bea1cfc27347438e7212c239ec0f112262324394473b95aa1c1a066c0cd16811cde0938b790251030e1f985848067030c0d580328e570e0c3958b5c8e6709d4212833107c635a2398cef30e5f1af4782830884d709ac5a3472d90fa2172344cb4f1e823d1c7af858f0a96076433e83030a9a1a24222472b9d320e1c74d472986f622c427843839d360e0c74c47279d322f0c74d459d8b3a0a82392c7ab139a298a391c1e516ee078a390c137168103e607c8b4082830504531471f815e06fa38ecb471b7211c46e18dd884bb2d04668825c8c5f111435d862e8847108c5a140bf856a02fa188c4c9012a12da174c2c106220ba2333c10d01f904ce099813504360ad2230cddf08c236e46e146558cce19540e0471b89d62d7238ccdcf0d5637421a2c34517620d0a014c029005603ca389c0a309851c4606080c3037111f604c847d037d1c3e77b870d9eda3c247ae82a30e171aec7a5470996a214cc26444ed89da28bc5a8412382422e340914497969e117c24b470795f22b2a381c2e70a1d05a60b484e687532d2c1d78b8107511bf643e845c8de31bc45a746fb814e0f0a044c08916811bde33d8003037d1bd656a8aca8dbf1b7c5a146f189ce2fac25446ef95ee2b2a376c00307ba06fa0eec03d03b90b7e05480a705bd1bae037818a88ab02ac05784548dd3232427846e795a62b2a372cb43042a2de410b46e38daa059201ccb410072108407d40b9816a02e45ae45af8b5e2d22370c0a704c91b7e02386dd853207d2179c9b905e516be43d85ae8db32d140b486d88db72d04434803709791b6624c8ad3169d1b5e0f981e08dab218c43481de85eb0b040dc41f388be2d3a0cbc6cf03e6024c0df414f829e065c17a42f395ea0bcc56546d39d0a3a94368ce710a9d1b3e097809d024d1b362608059097908ee6be8d7f046608ec0df46c3887a1b0605383bc80d7077403581de8bdb04cc09a8b5c8b070bac2f64517816606fa239c0a50a2d097633a825c885f074c0e0420b854a35ac5a18d5707c6082c6b98d8687e70fcc2c142a188e60fcc1504235846a10ba184c3f3061115561528554888f18cc2234207854a18cc02082071d1d0a0e3198282851b18cc146455f8c66157a122c2a504891afe152820a84a701041528252818f0a940634291808218cc15282911db1092e15286330082092a2a1c2a50082150a295c2a5008214aa131c041054a18cc1318eb28a63010415285308a5b0104152852d1bd110961528041084909d6152804104e90976152804104b907ee152804103f5149615280410a4a3712147c00b051d166e15286330082166a2a5c2350a95075e11a81d68aa708d42a9444d846a1132222c2350889161e23985868b0b11cc2c242a387e60a8a20ec3f31e1e107235ec4731e751aee2398f3c8d7306140b046b783721ad617583bc88b311645a446b396a21ac60c3826c8d5f11846d18dac8d5b29c453a8b5e8d5720fc41d81c085df2d14415811085cf0bbc17340f981f62dc407c46a99232246c0de46a7818a049a206ce99081a3a6a1efc647153a23ca1ebc3d707be2d72044c08916891a9618c831d03711a8e5a6841308011a865a38af70eca14021f4c3e9169919965a58ec1061e1992346cb470b86061c133468b937217d425646899eda3dbc1a98f551eb11a167b2867b1ecd100e5a6841308051a0e0ec854d060619f233fc18d14c519be51784ef16a118ae5a6831b082e0ffa139c4310779002e152827300160f8c6b4400b848a002a239cf3508da3cda152cd1d169e117c68f423588e62d447c6862b0cdd01061528041046919f67e58250828b05145a8467b948228fc0e0467795ee2724565453f8a7e14cc53643cd85ca0f34287467599f604dc67c46358c6a1372318c631168518963128b46806700cc017467396a62be424a467195e60022337ca99168517f65a288290bf919b65a288290e7e0efa0bbc49902ee13e2174c2e9057119ae01a802e8c6b066426f4075899212dc1728075037d16362dc858c812f))) (q (q (ReplayFast.packedGroup 6 0x1bb635285e889df3d0476a8ee10af6030c5a78ec90b623b743a58f41054a1c2c7b28f670cba1a2427786ed0e6121ce18f88728d233a8c40045238d22148a43bc31f0a5221ce40c8b4c90e31afc06387fd1b6608a46d7825d10df118c19848478b96211c3ae431f863e2d32436c0a3077921ae0c0847890d310d424583e890cb0cc46d748598b960862409c7ab10260632416cb511eea2d3c42c882d1f4121861988540872b0b241ca43dd9dd23bac11883dc90b33d4c5a88b4f1e820d4c42c47e58fca2d4a42ec47f06050f764c083dc869b0d34134485b8a821f3a3f6cdaf1b721c746e187ec90b33b547678852872b0f1c1e182e10729215e5688aca90ab37b412a4517878e1e1c28b48539dc215ec2d880c30e961624426c70b10973d747b684450aa516b62d680db078d0d261a48b77068d21262948a6c908f16b43c340cf819e028c090484585ce0ef21ffc3ff1699210e7b287ef1ecd21065a680c50c5511267658edd0c2a1124779483d850e077a41ac7630e8520c604e8736905b26dc416467795aa19da416cad10ddd20a60538122904f218c5a24509968214242838b4d086a0ff2412c76108b1208e0de869b8d3616fa410c9c915ea1bd240fc54f0b25207648186329033105c1a0481596a62b5424947f586ca1fd2409c3650e65181e74c861d1d35154620b8606871b15441c6838a901f02a42484741968a2b7c3a0849890171e7c3af87828b670d9445889c10b65202645885b28fab1f540df47d1933a128a116cf6d1eb208b42a946ed9dd23bac11886ed069d1a2e5a7813902761cfc34547b5969e22cc3e847339162231c2784199833218ca35dcad5168919f648c867689bf2d4426f81bc8c6723e45eb88fc8a9b240c0e040418b3a0104224c30f1d7d0cee2a68302860f0c1c5a6425d8f6a0972152c33b0cf90a866c987b50e65010675787b51b261aec150863300820a942248f008d130cec34445939d5e164a103cd930f6a1aec10345719d5e15c2185ceaf0615094e3da825285233abc3da8d930d760a42125c7b51b26092a2a1c7b51b26150a295c7b51b2614aa298c7b50a6114b63da8d930a5910963da8d93084907ee3da81fa8663364c19845259b261ed4292400b9b26002c6cf8db68b373abc6c987b50d76166a0ecc33b03b10c0e19d830290033abc75b47fd9b2636723fdcd931b351fe67578eb88fef0d9439444df86661d8c26f47f59332190c479464f80aa193a3f8cb51160226dc46584e08d070bfc5c984048c5320a4314402f806a00ba183c435060d098e6c98eaf0f6a092c2c987d704c5154e19d85530d051fbe27681cf0cf51d4619d8f410b323be43a5870b0ea21a2224bc1f309ce302424b47ed9bb636942a041dd8a5229dc0ee47eb95a62d12384c5c30e111fa66c987b50a620f8c19845059686191c54c85048a8b151412a434d83120d323f2c9c9091d1f8e2948a648fc32d4c56984928fbf14a4256426f80da09ba3eec0b300ee06fa2fdc87d0bf51f6e030802b0e3d1f665a3818704dd05e60bc816302c11f5e3938e8486770cec3eb8b511f662c147da433b86762d1a3ebcfb30b8a3ed2147cd931b3a0a3a114cdc908c1089e5a989c9094d0646113822901a9063e0c8818e8fab20bc13e8b4685e32d3418f80cd086a0bc23d4c7a9035e2d0a357cb471b76371c35747d3969a105c3e1462f9dee18ba3e8cb4f145612a23e7c549088d1f36034807704dd0f161e28b8b078d1f2e6e7827b1ba11f265a08087084203e23e3cb4d09b62f0426c47c3969a10dc3dfc0c509b509d63da8ce50cea09d23dec5bb08f11ede12e87b59972033465d477b9b5e370c3bd47b18d7a3a42317c74b0c5d1ebe06284d88f4f06e43d2c0a5077910be3d584b087bb0f744bd842e8f132d0409887888d83170c36047a187a20274289479d85ce23e23cdce9907323a6a3cbc0a707791e56753841b1d323a6c3be8e7912061c643c9c2551bb237b23c8ce990e363a6a039c073037d1e3e332872e8f1b0b241e683c3013a06fa1bcc44b06f11d4e02a835f11e511d623a875284ab1aec12a44478d76111a130c6bb04c1157635d855c84031aec100424b8d76092a131c6bb04c513ce5a0806b09e51aae1de83c1086603521d6cb4b037e0b2416383ac8cc3170c04f83c0885f10bc0df42dd85ba1aac414826e85bb0704355882b04dd0ae616e82b881a727245488a6c805f034c026802e875f0ebc1d582c70cc11e2e2c885950eb91e265a0803701f9050654c81408f0f0f1c02b83bc8f0b16dc2e284a68f07270c3a1467d9d923b8c2bd80c30b12152c0ec867d060615342228f6d1eba1c2c3a58ef70b6211bc76a46599bba118423886588f03270c22842fb8b7616dc17d8b4689db13b433781be8eff1aac5a2464b8c962d123bece99121a3a6a3bdcddb1b46150237bc66f0ded1de65a2868109311dde13b808909ed1bde27686f68e132d440c387088dd72d440bf86ea8cd308d47a386688eeb1d8c25844fd8ede13f45354773814e10d41de46bb9bf60a2c6fc40c78d76031c3b88d72818f031c6c547719afa35fc6b58ba91ad11dbe328876d95222d4238bc5bd0c811c5638a8717038115961ba8565094d1dae4df8b4e85532d040dc82cf055103ce04380f300c20eb23b4cb510b720b323b3cb41084200f422d47118e2207aa3b0c6c50d8e) (ReplayFast.packedGroup 6 0x17418c831d17422d1456f85b70ede072435285cf047e17442f181f3137e21241bc405d915206341bd88b10e5229b41738529067e062c15986a50b9e08fc2e8817902d201940f9805d031e183c1e9400d86320c743d18b430f5a1ea401e84170b6e0fa42ee80e313821ca43998a6d05ce14a41e387870f4e003419f80af01b6172c05a80b903bd038e18e87a316861ef43d587a9082e16dc0c68761039216fc35285cf015208fc0bc80930a26099413480e300c617c42f781bf02a20daa0d3c02716922d345a0825501ea0a3c0168417086a136a0c2c87908ea0c7c471846d06f617a40c2843509b50616066889b059e12441248185034d0ace052824107820acc13481ef01c6077c14485ee83170a2c1b586d509821b3403587db0b960f040588031001a1a9205cc28716b900b63d18b4317421ef429d852f0f5a1ea45a2803d082e2b7c2db876f0c2e032c06480b906321a941fd823f0ba205e42f1858d03e626fc5368529067e0de4454818d11621ca424b82e703160fdc5a28adf078e1e1c016839b0dee1b541da40b981921ef420b8b4515be22341a485290a4e29b41bd86810b7e02a405c4379968a16fc3bc80a910961b52147cb4d04aa2d045a487a3168603d45a28027007a2e843de853b0a5e1eac3d4841715be0c7c43983650692149c0e486810b7e02a405c843509b502e62db8617019617a40dc823f0ba2099413481f3052613dc13f80b8834f02a411f826481eb2d345a084170ede14443b7802716922d345a0825510ee105c2db87a301ea2d0c2978ba10a76029c06284350a461dcc14c87370126065c24385dd094a1b3c2f685cb04f2069c138816304821ada12acb4d1682105c3b785111ce2355c35f80c7051e1ff46d18db10aae36e46e38b45168e11c46ee855d0abe1dbc0138b49169a2d046f28df104c21af401e88771d0a3a442b08eff082e2b7c2db8ed50f461ea43d68b431ad6082c5d083e30ff636b438e8dc31bda1e5412a87f91cf215c407a8ce5018a10d433a852303f6136c393831f063a15044488549088e0de44008ecf1dc215ec2d8874b083a334413184490e5e0c2423f831f086a16dc3b78f7505161a247d089bf14da14a419f86d500d613cc172871e88ff11dc336847f168a2b7c7ba81c90d021a9424c81f302c215fc7d0868888ff22a40c6837b0e52182453682e70e06070429487870316000c059851700de11fa288c879018a0c7c21a84da88ff172c0f040f58f462d0c3d687ab0f522d1401e841715be144447089c10e521824536861905ce14a453a833f115600f420b8529067e22345a28adf05161b540ee806b03e600b422083f702a603d423f84f6915711dc33681c10c7e243447b8441133e26541e387870c7202bc1df88a18b961b5a43bc417018a1d323dec5b70ee60bac21a80a70f7a08fc120848b090e1ada3fbc7ad0fee063205ccb5d017210a42894813811203e2102c2051bb11f560688b5c8e2b2d0c6b583e304c500b601683c68e032d3434cc40f09b519360dc86a50cd511fe3268628816f02dc19f411d886a04741de414399f6050c67c430383ae08d40ec847f04b20c0c128461388522d722a3c1df0dae2282288c25d031a0e363b0855a86a304c4110807084bb1a642df422b8bf2184c0e0420588e236ea0bbc0eb15be2d3a07dc0050e2903ae0f281f306a9009e5a68435168a2d4412e8b471692204c4e4822b15aa2b2c5728aef16822d341028351007a21cc20b833f0ede298c3008b43071a1ea43928027103a03ac4548b4e80bb0e64288805d01f503ae05b8b4502261a040bb80ea871b1ea401e876f0516217c43386d500d618740f881ef086a20a431982e7005a0f121a8c81316a22d045a684170a52034c18f87be81d71dbc3b085bf0cf2135c05487010dfe0704001890d11ea0b9c1de83c101d610a4057838d0a8d081620b831306920d443b94027968e0a640538b451052009c0f8820503c21b5c133850d012601b43ea481d9182207213dc27b0fa9204e5a88b4f136e2d345a0803d16922d4c12e8b470ede11d43d188131686072443b86a5047e06043de48a9936e204c23a4877882e1efe21a87be909707bc132482d85320482233c5891095048e0538299024509f66e78dd10e3209f413d846684bb09745a0803d16a21dbc5a789b708e91ebe01f84c08a4710d43d7447594d621dc43c425d9ce2355c35f80c7051e1ff46d18db10aae09743ab87fb1b5a08a42ae855f1bca37c413086bd11523a14748856116922d1423887a30e4e14e46ec87951bda1fe412a85711cf23a345a28b51169e26dc56f88130d0217f477f882d10023a8c74c8e9b0efa15344818475109e148a454cb41169a105c189835d069120f610f883c914f033421a83e8846f015411b48a586ca21e2451ce99120e3a6a450c28b0931153674c8e9b0efa15321bcce7106f1227e17383bc90df2d0c6b583e30a551c9e6ab8b431ad60f8c43746d390021c9c369489d9d1a1a4244dc0cd04ad2266066825687c310d443643d987b20f845ae489781aa144a0cec0d5078d06660ce8198912310d444848959be20982449cf6509da3d9a448c5b7096621b42e7488f86121a22446c03d1031222e21a84da910b06341bd8a6a8d6b16dc35a81b88e3f143c016c787005a1c7a441cd870ff521e65338c0914c51cc6294876b14d5)) (q (ReplayFast.packedGroup 6 0x2d343d1863102aa2d4c35d85e504ae05740a38b410666298c27e831f111905565a889c9168e2d4457b8b430eca0bf4350815502be1372305cb47088e182c35d8b4d16922d0c43d85e50f462d0401e825702ba194423a8b4e8d772d3429080c516811a5618d85508c17111c5a9891b16862d2448c860b168e194434a8b4d168621ec44c8b41082e10d43e346958e622d0401e887310f22d3a339c0cd0a4118d620b874c8c47033c0dc4447969a111c5a987571681111e5a684470eae2d02223c6bb088e19cc5a34509886a03143e344dd89ba18d431181c0888f142400643059b72111c5a342518d2a0c120ecc1d904a11d5e20b8125066104a604e812887bf232c4cc83de8eab0b9c46587728ea310d437d47458e9e3a42120c24100f919063058640800f001c5af46fb8b761bea39ecb470b7608fc43545fd8a72081222dc66d0bfa0a2c044845a874b02d43ea439f88ee0e7a060c0c107491ba645886e88e771b5c24c47358b761e92399c71d10a9178e4e085e28b2b2d1474c8e9b0efa0cbc22f86290daa143209bc13706d507c62ca81f0816f147c05b472983f6118a38fce910e333a9c36747098142130a2cfc0c505fd15ce01e8417098115a65a08b4d082e0494198446793861cd43aa842e88c31a44032877d0a9e1c643e74447968a368c238885a824b141c09243f39e923d647b7844503ae0764128885d046a3dac7a0859e874b028c094439f8cda070216dc6fd10a507c65a0839f074a16442f680f883df0b9c1a5416984820ada092cb4f168200340b48b490e3e1e8c5a18b4d018a105c5d08b45088e3dd4006816916922d1438f87a90f462d0c29e8e85169a16cc3948e711bca355c66887b70a6a0f8c44187271b5e2d0433a8d6b0d363394292820510aa39e474686bf018e36cc6e48461112a1af400585570abe3a442b087950ae207243408adf08de11c434e870909223e8477f884f1b4617f41778499022214ac2a6882f0f9e1a442a786fd0b2615dc7658ee31dee1d2c1f981250a5214fc7a089b713c21c2c7aa8466824b07cc01785cf018a105c2ee852f174200f4074888d067e1b5c1fa86a5043a07bc0f88161024a15cc2b485ed0fb604cc16d4447968e0a642f78b470b7216cc34087a906c6111c132884f101d119e7b384668e532d040628417063e17ba38fcb4f16822d3406284170ede21e418f85ee88eb21e423a88e306f5111e1b1831d15be16cc0e486a50b9e111c24c45b38f5616cc0c642b7968e0a6415b47119d923b8c3a8470995a22be43ad455d9eca1bdc7b342e985d20aac0dc43af86121a22079cb4b08420eba008cb4101e62d2a007c00f00221c42226c0f1022a1132146c55d05190806100828c8abf15742af42598402157a0ecc1d904b115c63fc85708dfb1fe476746cf8ff23b32122c2450ff9031e06387fc84c337cc13046999b121fea2e4c5c516a22c142e48b468d2721a45a646838f7a2d1a1c6c38d1691189e1c68b488c2f20945a4434986922d322f7c88b1699148e2918b4c8bd326ec39945e3922620222e8c70916a104ee09d87448b1b03c4394411382261cf205fc019017d0f4e1e98b4c8a9326f441a45458d062d3224bc497169d13f629484fc85c70b8c5a8416f83e605ba224c4490cc9138603187dc89bf1c2c344444783e61ae2038c037026208840238070834f069c22343038f460c0a243c5ed0d4d03ee67d8cf901f605321a4c4130c4d0af65a3869f0df905a65a88169136e2d3a105c2b5024907b614584d282d305a440a8b4482d32d3c5a0803d0ede00345a88b49057a0d245a6841702d2082c4278b45090e29b4294833f10321ea446588a915be186453a81c90d0213e424c86a513da117c36b87f109c218b40f781ed168e2c0c57d8aeb132608fc5af883904d9121e20b80cd063e222a017c31d005d0de624385de857b00345a48b4d168200f43b781690692137c2a28a6d0a52206420b833f14c61ea415e8b4e86c708fc12086a4857b1dbc5368529168e2d145a6841716a2232c1b1869b0d0212441bc82bd01520a2c36a80c505321b340f8871b024211043164545863e2d3420b80c51115137e3b7800d16922d0401e8b45169e15145a888cb0e76137c07688a88a8b2d4446588e311c2137e5a88b0109be14b634e8490857b2d1c0e482bd047e1a9215ecb4715be072424886a50152060414c82650fe60af44f684e08a2306ac23fc1a903710fde296844687a70c4c3e9436394c61cec0c6402f835600ba1a4c36306ba0ddc1a443b59bca21521cdc265009e09b21bcc69309210cc62918b4c82d32d445a48b430f4605a45a0876f007a21cc43c8b4e860721ec12b42b39bb21512147c69916990816102877a84ab232c3fa420b8ede298c0b4831f0681078e1988538834f368c296418b9ea62d441a985891e8221320c2c70b1e8e3d747ac8f6d1ed2111418141698a5213f40a8c9b7169d03d65a38b010d3e22243b2845c81c7078c5b881e081b7082c3fd40b98eae1fea057c49b17ce134a032cea5100100365a28065001a2d3a032cb53102a26fc5a7405d86d6126a016c2490935009e15a8812801b2d3401385b7168a1dbc5a08417007a095407a818501ea09545a2802716922d345a0803d10ee105c56f85b70ede1e8c3d487ad168614bc5d0853b0f7a0a3c01681a7063a0034220842907ea) (q (ReplayFast.packedGroup 6 0x1f761e883aa8f87104c3e147d5810609023e9cb470c7217da3decee30af6030c2c4854b03b20cec2228f6d1eba1c2c3a5877b861e3bda242c883090a02e218ac9cd15260c523bcc2e711960f02320c5e516990b461688217004a01d2102c20510a906162c481848933022424c45bd9686172c0df817d0dc9143e0c3829904e103f65a0806b01f9135602a88f281fb0ad407e448f968208742e582b508f3021c07c44558bae03ca205c21d02f6085a094c12f02510fc62e586d485a72d4410e82210b960b943bc400f8146003a0e5c2490ba506f60de85bd0e7219020cbcb4910be21d426b418f842a062419a8b4710fa11720b2cb47014e0a6423c8196820305940c781c081cf0b4c5a9406185161d9a024c06100920f0a072c555168635ac6b9856280ff36b43578dc90cb101663bd8919123606345a7805916a22a4443c88e30201016648a8b4d169e26fc601878500b210d43bd8919123606341e484510a5201fc0be821d0dca0df44058b4480ff01fc00b82e507c2143c28b848f03061a9422a8b4080ff246448d818d169a300c03f8915169a10d404e851300c21cdc0628b4080ff06fc2e5803b03be151c14580891682161c20b82b501f101665a789bf0ef6246448d818d169a21f444c807f16a2016417283c908a214a4072852903961f4a02ccb4f00fe2d444df8c030f0a1dec0738b4f00fe2d4402c8183169a26fc60187851232246c0c6887d11321dec1e484510a52102c1f883f50f79102e5a68915078e102c1f086a4881711545a040e7937e246448d818d122a0f24228852901ce246448d818d169a21f444c83f107ea1ef2073c78701cb172c3e9407f9232246c0c6838d0a922d1202ccb4f137e1dec48c891b031a300c3c284d5122a2d345a789bf18061e1448c891b031a21f444c877b0792114429487d3043a088402c8221043a21f444c80e501ce1ef41c683f5039a2d042b985170d4a0b9403f85ca80b3102c219851705b60b941458b4100b2172a205cb4d169e1dec4df8451123624640c683c90a521f4c1108223043a1f5448a8c030f0a21f444c87dd0852102c28b82e50b960f5c1e18049008a03e23eecb4d169e1dec4df8451123624640c683c90a521f4c3ea887d1132086c2e582db051601645a044d589aa26fc3bd8919123606341e484510a521f4c5a6877b137e246448d818d079221f444c81ca89ab123c17283c908a214a42e587d2891f12ec26a857d091d072e16d828b168207740e584170d9901662b9805909791f561e484510a52087c3e9c2db05162d0401e81de8f7b0b6c14587a48ef72d3421a877a8f4b2d0401e86cd0c191dee5a68b41018a105c3e3476b8a2e1dac3c247798a2e0d2a102c7b70aaa35cc4418daf0a4a08145a245d18d2213ba232cb5105d611942e846c185d61b023bacf6d0aa711142a943d99686085c18885ca806f088401b80ea800f25e41ec897f000d17ce2f981c08ecb04bc41847579b760fda3a3c0a110591c0e67286750a6101a603b806904cd11e65a3817b08f10ea616483a885ff0bfc5a64397872e1c0c38fc3c30e0f110447946ed9196266447946e9968a2b4c27b42d38b720b4a14fcb47030e0a7a161c2c30ee91b464dc8b508d7702942fe42ff859e0bfa358c9bb0dd119565a98ad507110486056812089cb13ac2728b5c8243023c25d402d805a0482203c2cf082e101a0dac2af104506ce0da81b28ca3218c24d4631968e0a642fe456387c6220a029c0530532158a227c875093504d609a844e89bf3b2c7a084491dba1cbc77c874b0506137a2fecb470b72061c1324595968e16e43584563887a20a20c2ced5089216c439782a3030906ce0d981b88a6f26fc383450790c60b6a24acda31b5a17f45a24389892a30342494127825e049a1c1c0c50532029c21a819685b7134c5f3849a82a33a142b685631d323a6c3be8e9112061af432a81479bb20982006cb4d001a2d0418f8377018a17ba006c76f028e003429b853d16a203a45a6800d062622345a040e98a520544536400d968a3d0473886310d761dbc5a48507001a2d3c5a68de5028e0f8c6ab86bf10f21e8c6b58d7311062d1c6dc80c71b66371c32c88950d7a002c2ab82591d0a3a442b087b70e4e36bc6e187950ae21dec42a8e791d1a19443d587ad055e3b542ee81af1dfe111c7d08f7501d20c142a780650dfa3b842bd85b101861d2c38586890e5e11242c98e991d360e0c3be838906fe240c42182db1eaa12fc4db8a6d0a522d0401e888d0b2a0fd442346a18dda06e2328c6310d761dbc5a48507001a2d3c43c84471f422d441a98b471ea639c435d8b490a0e00346f2814707c6355c35f87a31ad635cc4418db9018e36cc6e38659112a1af4005855704b23a1474885611dfe3dd43db87270ef621547a082db8f461eac3d68727055e0c1476a82da8c631dbc5a4800d16a61aec283891b1232063443c8b4e801b1aec5a3800d1689182e35e871e82032d4448d86a9020222140c6876313da1c5a25ec03d082e12f22fbc5f7168d111e48d8919031a111a080c1010d5113765a98af7044d09d65a08cd104e9111e55e8a6286673a9c2b842fd8f9e11c45a240418522010216dce7b08363a342b882fd05b505565a2854302a90bf63688064801b141c09287470019055623887ce828f2d0c3058b51153e111c5a38b4910f6) (ReplayFast.packedGroup 6 0x231c207860f0efa272454887590f521d245a180d30a522d04416803d001e1a9405582c70226172c2238ab501c61cec36b85f9108e058c044864a815700f42078b4f04061fac05583a70b96188228ec62f02ba1bbc5a2851c8c97000c1d6462181121cea30ac0cd1051183e18f88288b9319044538b4c86f3166430a4115822a19040668b4d06360c1a186c4130a450596023830c822b05945a1811516962a444e48b470b76022c0668b4d086a1d54310857f0d462d020b2c9c9019a183c5a04115952227245a385bb01162d343aa86210afe2d1417884470de9022e5a080cd01161904315408b95ea2bdc5a38115181a172406681650afe029c5a6860f060e10d43b98b4301160de20b2c11515ea303457b85c9019a2d3430781651685183e5a68749063e105c2f744f1863e0ddc2f7411597ce1b145578c0d152204543b0818d059613c406686410c5513c61e48a630a520c7c1bb80af0516066c2588a0d169e1e04424803d0412173424b419b851607cc3d98800822b033408a86410c5504565a68417181a192c4708abb118e13c454886330336044c08a86c5155e2bbc57280d30c0215942948b43109e1ea401e833f169e24344838b450a52117c356860f077e20dc0e0464b969a033431a4165886a05921d4c3a916950fde76a866481f71f3c1fb864b01f5152e7608b4b0b32152a2fccb450dae1b8a0abc15711e51346343882b12de1342213cb4710fa17e204ec6d30d21012604e80490e6d079e213828903cd0f9e4db83b687cb0f9c1f2875c8f3f18741a2477f8f3e1162390ccfb19f21c823a6c74d082e2d023b6c0cd04ad1da621a80c50ec908ce16481bf04660f1a38ec31f09b51bc609f877e8a671dbc299887882db05b425a46dd8fe207d233ec2d9045d0d1e385834680b73d4c2c4805a86d32d1c2dc8368825b011c0964567937e0f22194c29906510afe2ef82be84df09bc5a342318de22d0a101cad10cf902561188202809f2d0c5a884570ed2025402745618ac2159c3eb8e9088c71edc23145058bba17845ae44c1856a04cc172834a895f2d0c0c386dc8157007400b83a91695023e04780ab078d0bfe5a686a5082e0bfa1dac4af169d0ca638e83b4841f0ca410784c0804b009403a821684670b943b641db8b9a076c119850486b30d641a1485396920c0c4058a990f461b14452484d82661cda36dc7a5035206ac156434d84d60d32284c5091699126636d849901f1212e5a4887d09ad20d66e38ddc815b02b411744e9953213a23f1c18d0ac90bde53b82f6894f17242dd84a68de305ec10e88348b2b07cc2e6449d85821a82027cb47030e00942ca85fd009e01ca01dc03b0442077a132cb47030e17f413285c9093912a624b86f1095214a42e64167969e270c0b384e682af055c47e44f5968e21f434f84f48b8f2d0c2e48af50b8e099402783d886e311b427f87e285a30dc416848498a5200f41a044af89522fb425745498f5615223e8c26504da013c2e547cb95f6221c54787d0864b0c945a9456586ca1df21cac431072902362e485648043023401081b881f71f2c07d47498f462a4c53144e98e922d0a137c17b04dd138e10484a8875f1d2c397841d075d04ce09984e309d217b23eecb4b010e1f7235dc6bb168d00d622a81de803f06ac00f8034837708440dd81f48ca7194c5a8484784122d3c2fa89b909cd05fe0bf84b690733a34230c69108c23a6a409cda30a721dd63db8726868f3d742c5877485a30b1c1a3405b9eba016a0d9cb4316a2061c2998465013e06cc1684035806a204c23e81de859b2a4454c8b5116860bac166415f8a02057c22e48359686085c5be821890632d243cc887d0ca1209e5a4882705b50c964df8324905b2d0409787c8866f0cdc001820290532d3421a870080e701cc0be81be904b16dc1e6432595a60c92411c41308f103fe02380fe86eb0dd42b584a68983133c04484c090132024206477d93922a4453140ed81e203b4317c9c9152219fa230c69108c2240c74c454b861e3bca19dc57b0186162475f8b4b054a152c34881d90efa0cec1a7862e90432be441045e391c2178a410c915137e215a18bc189030e117217dc5c90b6e0bec18b42cb9686191c54e82ca86032a6c180447996820ad423c81be8603267c180481996a61aa440a4813806a01aa122c2451afa031c35f8d57174e35fa2e2cb510b8a2c22364c0cd0d91167e2cf8b4c884b21f42ea42c381de0b0a102c4250409203e4348b4c84ab03b412a47c38f862d32205c40b1685141e2838b48897b12f45a040e98a3603a22b9c573168114b648b852c86070c0c5a447318a361cc235cc9151041124e235823f0d710c965a984a7180a124a028c32500a10b6e16d8b488d37245c34d420384063ba2242c48501c9184e309819c9013007400c823a900300f42e647fd849221f413247fb8116023426442cd8ede2a445a885c305990f1616483c4871326fc3f042b98b9216e43688aca8463074c19b4073842e0094039422d87122d4a031c2bb0571016e5a78f410459011602d804504cd015e031805704cd080e7758231040508b67a3822c862b0c545a847f995a6129a07ecb41007a03f2116cb511ea60d4c116455b96920634066855a8feb0dd41df4255952209523f9c06300ae09c2012c217004a07d213cc2b504f217b23f8cba50421))))) (q (q (q (ReplayFast.packedGroup 6 0x2742a781850b26181c419854c803f2d3421a82d30d7e031c6d98daf0452379444a86bd1d22002c2ab855f0ac200bc7aa8b511ad60f8c7ba8ce51dfe3b5408a8015002e050c02380ad0f36033c10886c10c7a12747538b471b721fb47a0801f1d7e15c4367885510fe21d47708e79072615ec77b8e8d01861d2c348870b1d923d7476e858f1de61cbc1f9859d0b2e164c2a78155199e03141054115969a00bc5a88435022a05f40fc81bf019e023c3504115969a10d408a802f16a2194c25b80dd101e06e42ee80a3109a2d02090c915169a10d41698029169e2d446018323008e048448c891b031a2d445a68533086a037438e84171681048621185bd05ca1dac1a54113968605041be831f039a044c09082eb0916136c20b8b40824310d43b983bd168e02a443d832682272d4418a82df108904260c683c90b761e145a38b510fc60bec16189ed169d04165a881cd030606a423583650a660f6206ec0c5168102b621a841f008e06a40d5862280f30f4c5a04029922a2d241248919123600a40c6825701162d442db849b051603345a08b4d001210d455e80790afa17842ee8417097a17bc38e8109020a04cc23d84470cae2d0c3b7817d05c501e65a482491232246c0c68257019a1482027c1f705c500a612486410052095c066852080532d2448d89190319002648d89191692063400487610052092412b403f8996048419f402980121aa40e3891b06ca2d2448c818d02262d44221838d16862d1c014803f0bbe11941668446807f044c5a880090d52071c5a48919123606341c68443168600a45a383650b6e1aec2fe81b3088e1dbc166847f009d00a62c086bb0b9d00265a48919123606340898b51039a0024014857d08d2160401f8b491232246c0c680090492095a01fc77f04ae2d0c43e86bb05fe2d02018c4330c7500a65a489191236063455e80290a52146c1e4402980122d2448c891b031a00a422c8b4280532d3421a802900122d2448c891b031a0fa42ad8b470bb607345a682cb07fa2d02014c0091692246448d818d122a044c55e8c030c82095c3bf83c9049221f45a1802900122d343bf8b4302262d445a489191236063412b887d168e061c2bf82490bfa1f64057828b0b6e0fe421483b909920d2c29780dd0a0a01e425e402980520ddc5a040298afe2d3405781cd0a02136c5a3857f16a21f6414585b716820b3c01e819b0c7a0bac1a185ad01761f343b5838100521ddc28240099692246448d818d02262d442db814f157a2d340668be716821474018857f0afa19041e4852900122d0c2748647153218043af831f06ee1c745a3803d097a1b341a18099005606fc0ed806d0dd60ee41a6401f8956192418b40099692246448d818d157a00c432083c90a522d34057857d1682147406681cd02262d442db814f007a173420b84bd03361b342178189001201bc0318085063a06ac00f866a80132af45a48b411232246c0c680310c820f242948b4d015e2d3c0cd842f031214740668573011200f420b84bd17ce07b40db857d02262d442db8abb180618f41a582e305ca1dbc299852f08ea0c7c38e820907460d0c220842902ce08bc015800905aa2d1427b828510be06c401f40638632018c2408342810b17340378b41082e2d3c15485ab02de1dbc0b9847505b202b201fc61d071500c65a48919123606345a0851d029e355c35f80c700161edc05c8db30aae2f9c06681cd122a044c5a885b71eaa2af477f8b4d1daa300c178824f16861c9c6d7822907fe3dd41e484470a521dbc54b8a8b060e2d3c7a0831314ea00f418c8e711d0a0bfc18e8bbd0abe2d146d1849500ba1e0c39c853904c2062435e85611d2215cc15486cd0b9a054c01f8031010a3afc27b816b10be0c2c6f283930aea21543ca80c31cf21b3c7468ee11dee1d2c3858f5d0b1e16ac2508f651eda11140eb81d910ba08d47b48f591e8e1cbc7798edd1d921a44451840d0c721702250c4a100de0f040b780b30fb615922d5c2e3062201bc0df816f005615960b9867d067d147614582da874f0c741d34307819a0c1a1ffcb41019a18aa127c2f116820334315860082272d2448d81130d521eb42b2864116822d3418d843507f907b65a6876d0e99044e5a28b491232246c0c6808b029e2aec08981ed169a03145a041ed839a022c5a68b4103da105c01e8a91049e1cc42ed85cd04ae12f4366887d05960ffc1a180990afe00ac13781be85970d8c280424f968622041654113968e21f4396876302260b0a0a7c14f169216d448d89190c0a093c55e851d0b7615fc32083c90b561ee4124842f0312204437045b590c62d1228ec67309a5093e5a08abd168e053c48c891b169218141278641169a0314315424f96920f242d587b90f7610bc3ff850c829f2d345a080c50a422d3421a891912362d243028b41157a19040a787bb14ca105c38e414f8c82246448d8b490c0a2af4269814f049e2d3a280c31f06361a943be86bb16a10936295824c88233a14746809c874f104c18c803d05510bf65a68313051d093617e8756840718d45a64115853a16d42f0824c82271f9c28040ab969a177420884d881172d340558b4b0b922a444e4808b019a2d0420b8113063e17ba089c4470dea2d12055c5c91392033430781150a3a03345a6843507d215ac2bf85c90c1e18543be884f022a) (ReplayFast.packedGroup 6 0xb3c12f8b49017217842ee83f51bca3bfc18b807d16a2061c5a285b9012e072420b8b4f08a200f40f58b4b000e07ac5a58b4f01720fd45a486a503920c7c0048085031a16cc22682e70e6902165a28b4906260c6c05c8b4f08a200f4050831f06c61a9418e8319059e097c2f085dd07ea379477f831700fa2d440c385b9012e072420b8533079202bc28e84570a5202141b540078a16001c2f1818d0a660f2422b8529014a1ff428e808500b9001e5a5831f169e18645a880970e6a0294172851301a2168c2d385a90b4a0b5c1c7823d045e001c5a880a50a26034428c8089169e114404b85b905a62d1456f81c9063e06343d488b102ee02d43d48529149a20f417f833f070e0e9205ac53f076a03ac22b86f70cde0a1c177820d04d5001e29988790792115c54b852914ea0cfc05a80bb000e0fb2106c83f050105de14586d50a5205da0f5c3630d4a0c64167847281430c7c5a48313063602e41b186a506320b3c12f85e10bba0fd46f28eff062e01f420b80a516a20c7c3008187098607ac0448b4b041a2d445a78b450b72042c287863106d60282106c20d169e072425985330e6a178c0c6420d853207e206ccebf16963d5415240a1905e044203ecb45015a368c5a885b91eaa07247ba8e8519ca1d1c3ea867500fa0284287863102262d2c75f80890e6e213441780c701c2037c668807905f601fc44a80d90c020834236845681b335ac06c846d0afa2d3c7d0845115be355c27b83e3040a09340f982110e8a39ec2e6830b1d1a10441b88253031a178c27740d996a218c42dc850f08ae14bc2f6827901b2024c0738821169d0c5e18d8b49063e2d0c54c87a310f22d3a0fcc6dd168505ae6d181f9168904de5a28477026e05aa0fcc79303f211c46dd8860862b1b5439d429b968607d419a829b07ca172a183c28b0b290c162818b4f08da0eda12fcb4906360c7c12f8b43169e26dc300425f86362d3c4db8a910d4a0d8c18c82cf012e072418f83050bc217741fa8a630eb229b45a4818d0a5200f43d48b4508e616ec05285191696022456f85e307860b2c2a3425b84b6097c10c430586321a4a17fc31f0e6a0b9c31988f900aa18043a38b4285ef179417b42fb87c6220a170c431002e0b841e242df88620c4c38042d987c6218216ac221043a0e52165c5cb07aa0f6c3ae42c39d920a8215fcb4b15be133a039c5df00e50ae65a385df0c6106465a181910dc904d611f83688163086c058813485433d047608b4b0e32207c2bb854b01863b8c3bd872f0e96223a039c2990dbe16dc5a18187014e1bec13880930fe601ca142c70b0d1109966e1814684c30c7c1bb854480672d0c5a3891b02e62d44019823f0c3d00ce5a88b43005e2d1c0e481b904ca246c0b981c9168e2d4456982b9137e1d6c5a0803304c215a2132c4350d8109865a1802f082e03145a3818705321a940dc859f09b60aec2bf82650736046442c42558db2124a019cb5103922d0c5a38b4d005e173c0c3829900660d8c12a403396822d1c5a881c916860a640c380330b9e2d341ec8417018a04bc02280f88087010c3d741b38366220c34c87710e51048600581f70aae0374090425989322d1212acaf90b8d094e75486ce849f3aa437e424b9d5215c2122cea70df90196125806484231d3c2b0420b8e9e3a4a100c6bd0ac107ee6ed826083f3376c42a40c7818e36c20fbc0c71b65002e063800a83db0a842a041db854236ba0e3c7b70a6906de3db8554836707ec29a407380e62d0a0bfc2bf16a501a65a38b5100d205fa0d8c651169105f63fc8b5282e70e245a9416b8d2e13420b3c0ef04a9042648986b081cb04e437840b9882e148a056ce71017101ee6f287b70aaa031c67280790cea121405680e504022254084807b054216bc6ab411599ca19d429240e5815a045203dcd6b1686339433a87e8805337946b58245168e36e401487b70402039403d414f81b635ac12281090f6e1c9a0a1cd6b048a036c0568de5040222543ba8108817f10d4091405780ae02fa0a0ce710171045610081151129048644a820080f701ec44a41159b661aba05cc0b9018e15543db411383f61552084cdb31b5e08a2082c9bf08a102e66f280b904b103765a38db908e220d205cc00b0aae368c6d840ad801636cc2ab407b9b66371c32c407999ca19d412940299b722d1c00585590aae11c46d28db0803f129c2e186d0801300243208b4d0d2a2d02004cb49122a2d3421a8abb157a300c48d8919031a042408989191236300c55e8109169a10d40048141063e037426d84171681002648c891b169a0024317831f003e03145a0401f969a10d426d84171681002648a8b4d001210d400f80dd0091007e48c891b031a2d3c5a88029020a007c2be84690d25007e48d8029123206345a78105029e355c35f80c7001233940fd80b91b661c9c6d782290016155c55e83c91ce2157c48a8de5112a1af42b08b4d005e29c453a8f5516a201e47428f75086a2aec77f8ed51806048400f8ba10a6607fc3418365019e119c35081b90d6a082403d82c10d8218f405483c71d7e36e43f68f410616215473c841b1d1a1b3c770857b018602b40018015069e1e6c77b86910e963b243858edd1eba3bcc2c7872f07e616742cb8593060a153a056c89309da138427381671b9e1ce422e84fb1b4a21fc43a85410f9e)) (q (ReplayFast.packedGroup 6 0x2d3c77f843500aa3dd45a08cd10cea02fc0628417040604545a38db90e3a0eec0a884710a8621e418b830b056611ac27740cf99ca044c6ab81b303ee0f8c3d18d6b0e5221941148b51009e2d3421a87ad0f561aa45a587a11d8206bc77f800b0aae01547ba8ed51682334433a80bf018a104c08a8b471b721c741dd84710a860a34159821106162d3c7a08ad3137e1e141e685cb064609246f283690416025c5b885d31b46116c0ae82070d921b2c1f78439087608dc11c811f0272057c2ae869115763e7c06c4097937e1e242de853f0a5203f2027c04f139201545a684351682048c5a38af70dce2d3a027c04f020a2d3a027c47716a201545a08b4f137e1f842be8161012e06bc0d48b4d086a17842ee841709b60c7c35285330146033c426804e812f2d040b08097086a2d320b0c0c51699025e5a08b4f137e1f8423b857f012e2d2c0078b51104a15f402a8129169a104c0b0828b004e1a9420141618f1206fc0bc8464804f2d040c1816102f2009c36c409788ee2d3c4df87e10afa2d44569865b1682015409482d30afe187c373849d08ee2d3c4df87e10afa2d44569865b1682015409482d319ca044c6ab81b303ee19d466881db0452002c2ab827507c6048c6dc8dc307760a342bf861f1e821e8c6b583230652379410881551cf6082c07f8b4d0bba122c27889bf0fc201545a88ad30cb62d0409482d30f460c8c14b829d04921b9c7ba8619032e105c0ea82e5012e0d2a0eac84f0f5a1e8c5a0805502522b4c32d802f082e136c18c84950d920634365858d07de0b9c11b886d000612640dc41979dfe2d4430f8ae915e62d047aa8ed50ba6065c26b886705f2181c1c981d5048a15d43478ee10186162477b874b0e163d747b6844503ae076442e82351ed23d647a3872f1de63b747648ebf104a1e2420181bf02f20e9a24ec3c90a5200f436b86d50a1a200c24d449982f206fa24ac1c90d0206e436c860289170f4c20840e59ba203946e7413f803a006c3cd4139823e04e42a6413d827a04fc2a64015802600543cd402d886a031401e86a5014600b2242c24900b9120648c891b0d5206343a1447f9ce20e8a0e7c1cf108d11e66f28732837b1f1432281bc88ef2d345a080c50a4111ce5a98af7060d0da61b48e7a87cb0f94079446b9cf20e22128c251168d0fae5a5875d0f16172c04383eb07550f6e163847884a3210c342822107b60942234ccd1168219d438a436d841200f400489bf05b6147412b85d9079212a4433888714e219ec343848306d90946415825088cb2d041d385eb0b0606e208bcb41007a20943b380870b960c8c08b8666805b179c016432d95be3a64232832d08b5119e145847688cb103400c8e990f220cbc343882b05dd11765a08b4d082e0cc222cc8e711d221e2223c86503b614c46ab85af1ad510de1608848850b3b8c3bd82a30e5e15ec14240fb99a2118c5a0886101f50d0607481ad06820d0c04c8209086d110e0b180e286b303a41ac443d81da0ff221bc13b103a07040e785cb0bf1107e05c8b4c876f16dc35d83b6883723bc4788a6c87ff118c43243fd8a920bca1fbc9bf0d650a16141828487db08843f743e196a627241a380ed10310f6e02a81890f8a08521eac1e302d5089602a87c1044a0cd21e3cee11d1a0cea16bcdbb05ad08f64cb823c877b0f8c432436986d21f3a1c4c8e911e20e221ddc1fb08e2051a0fdc86503f5016e76a8b51169e0d4c6d18f411d8205ac4308e79016620e477083f70b62016a1dcc53303f10ede5a381b90a2206043e88218876b07cc3fa432791ce0c9a18bc8e911e20c5a1d2c43705f90e2674d8388860b0c7c1b1830483f736ec6e1836903f50e467388390874739e4059439b877618b21c8c38f1072197c430438f9ce23a3441c86911012218216bc86505ad0e363828ce485ff06bc16d42f395a60bca0dac5e303690b2e17f83230b6e0b2c1e3438b969a10d42c3860f0f8e1df21bcc3790fc90e26742889c835b06bc0d6877c80b71d2c397870b00b505fe235817e86f3002433b40b3841602ca1b8cb530d52195216fc58905bd0da66d18860869f39c467281b3016639e439081db0e650d361698322868f2a44392432791de0c5e74d8e850c150c1e5a989b902f90bfe25f84c703f104be4cb89930fa504ae18f8a9114c5026e04d812f02550bbe5a28adf0222198c18384f682cb005c00a82b5018a0592131c46d09fe14a41e441ed83da1f3c738881f1012098a176c39100122b2a16fc70f0aa50b5e6e1816a81b33d5412280d91dc20c3c2bb8ef701861d2c1a342c99e820ade2cc81771df20a8c1418346850337945a183e301b62194409816a825b0b2415a812c84f32d440dc85cf02c207fe0ff82e284a70f8401785ce847b2a3c57d84a2845f13045a8420d8e42098a0f5c87d0455071e00485e882ef0de42a5415f82be133422e40ff866602c412540eb85be2d32068c2ed0b8610f43cb40bb8a961cba05acf550f7a0362059c71904a602c63eb8e8c815f1dbc54c8b430532061c02381f8814304c407f4097816602c2042c1c711061a643b8846280fb2d243d18458800f0c6c189831906c60c7c35282cf04be2d445a480b90bc217741fa8de51dfe0c5c0c3807d000e02145a789c31382189c15b408583921eb41bd8b4e800f028418f836306260c6c352831d0632) (ReplayFast.packedGroup 6 0xf12031c78f0d1100ee5a68037005a0014027863f0b86061c3d681af0f562d0401e89c915aa0dc435482ed142e283c5a784a908ee082445988b10afe15a40c68225007619e405481c104d21cfc41d84c4809f170c0c387a3035e2d0420b89c900aa2bdc1bc8b4b169e11dc23983750bba1f7406784bf0a5e11540a84005968e0de45a58af710fa109c5a08bd70c7e0c04548822b000a013c28e85d3018a1eac37986c5011603ac2fb836509ba2b3c07b404f95220de45a58af7168200f44e4804f035606bc0d4812b018a1cc4156404f93922d0401e8417169e2b4c23b85f506ea1f742e5872303be07cc3ef4037805a00dc3cc850680771aa42df40379eaa2d445a68b41005a01547ba8d5707c602145a78ad3137e11dc3c2803b006e2d2c1878ed51d8206dc6ab808503ee0f8c3d18d6b08c621941148b41009e379444a814305020844185857516e20a24143828b169a104c0d78b4f137e2d44569878508ee3d047aa802d00aa18fc03180831dfe01ac06180750a7614bc25980d51ce206741e0866102be0fd412d85cb03a2026203ac30f1daa39c40ae406b9dfe0c3c3d181af1eaa2d4476a847f1dc23bdc141874b0e163d742c7811f1eca3d9c1d984eb025214ec06b4063968e1be4425403b8a3a0f24294803d0b9a39c40f984170282191c31f84591ad6053c74d8463028a061c01d81ab03520bfc6f28895040201ac0fe853d0a663a1418f88e110e63bfc3d880990666048c5a58ebf05da1c6407e82d700ea2d445a789bf0792105c01e852915a61e142bf857d076e114c137863d00c60db4066836a80eb39e47cf8e8d0ba101ae5a88187053206ea01dcb41082e2d4401d8533063e03143d2403b83be00ec0358b51030e2d0420b85cd0376092444d86cd0f4a06fc03a8319063a0fd417280670f4d0516016863f16822d3420b851d0b9a07cc5698b47018a15cc366808909ee18a400285cb03be1be421241239682105c16082a881fb206c258862681af12943094083830e0a24143828b1696104c2b585e10fba033c29780d507561064044808301ae0954326404f96a2013c5a68b4f137e2b4c3c2805501fa1e8c0d784af09661dca07ecf41169e03f477f803716960c3c76a8ec11682050473883e3036e355c04281f70f4635ac23188650452048c0fd8201061615d40618dbb1b8600b45a6863f009e104c7aa8da310c20dbc13e8843056605120afceff16a206dc6ab808503ee0f8c3d18d6b08c6219411487851eaa3b540fd8201061615d4061815d09661dca0aec7a3035e0cd41108843050205120a8c32304b60a4c35541458b120e8c31b811e82471eac5a789bf15a603f477f817d02e63e7c738804f091a00b402a8b4d16a218fc5eb8b41007a050401b8b4b1d821e8c0d784771e823dd443e867115d220340a2848d1d0a06dc6ab808503ee0f8c6b5846310ca08a40d78ed502b6368c27c84f703c6217c43381f30776054414086070e461ec41858e7904423a344218122828b06341b28195032612a4094876f0a7e18cc0cc852914ea27b427b8101054e217c1fd879e82532d440c3833507da0b8a091c69101b103f6016805516a200dc5a587a3035e045a067cb4b066a0a6c079404f806e2d2c1878ed51d82355c04287a31ad6118c1f181b703ee21941148db91b860eec0058557051a11e4108830b0aea00b45a8863f168e21f40d78b4f08ee3d047aa8f751ce20e8c7708ef70506013c2be8f9f1dfe1d2c3858f5d0b1e154c7b68f65093e0942027c03716960c3c76a8ec11aae02143d18d6b08c60f8c0db81f710ca08a46dc8dc30776002c2ab828d169a11e4108830b0aea3d0473883a31dc23bdc1418e79005a015431f81af0f562d3c4df8f551eea013c5a5830f1daa3b040428d6b08c60f8c0db81f710ca08a46dc8dc30776002c2ab828d08f2084418585751ce20e8c7708ef7050639e45a88ad30f0a3d540e48465030605147428e8d1dfe1d2c3858f5d0b1e033c7cf83af0aa6199407e8f6c809f0d9477f874b0e163d742c780cf1f3e0ebc2a986651eda0e24421804f14d9047e7ba8f9f0aa63bfc38640fd8d22005442140cf9696045c5a840378f5a1eac5a789bf16a211dc40c857f006e187a055c6c50b7e1bfc2e9404f8a5200ea01bcb4f08ee1eb43d589bf103215f43548ad3035e2d443c28b41005a09740c680370c7e0d941458609073d00de5a788b1137e00f4254804f007614a401b404f8c7e0d943f781ef089900b602a802d009e2d043cc8863169a02fc5a383791696104c1c5404f805a01545a08b4d086a02fc0628b4706f22d2c209871d0efa2d0405f8b4706f22d2c1878ed51d8233940898d57036607dc1f1827510ca08a42388db91b86051c0058557051a19d466889c9018a10d4209871d0e9235ac2a182b304220c2c2ba8af702523dd40d784011dfe2d3c7a0830706a6030c04585e1015637941b48155091602cc3328ee10e5e1dec7a3874b0e16162c7af8f6d088a075c0ec885d046a3da47ac8f53104a025c0e582ca805b00b43cc8b4f14ee26fc1e4402d969a10d45a88055019e013c3d08b4f15a626fc3c283cd0b962d044df8435018a100c016860f08f6060c0d485330dc9013e06783e31aae2d347aa8b51009e2d2c75f80091232246c7cf8b4f1ce206f46b5814f19ca06cc39488650226002c0fb85570abe))) (q (q (ReplayFast.packedGroup 6 0x2b4c7aa84711b723dd4027828b0cda368c77f88610e961f3c3858e7b08223d74332858f0e5e3d1c1f98f590b3a3dbc2cb844503ae076442e82351ed23d947b3866f081a39c440f404f968200f45a78b47001a2d3400e8b4b009e10940d581af035203342b383a70a520ab2027c01d16962d1c0068b4f10a62d445698785169a2d04062860f105a0f3404b401d801a00743cc85068083246c12e401d968e2d44006801d169e00de21281e9035e0f242948ad505da2d3406686c70d8a0bfc145887d168200f420b805d0336054c37488070e86120438b83650b1a10d40838610803b00345a38b4f10a62d045a680c5086a2b545a789bf05da2d443c28b47082e00dc004825d003a011c1738787008100765a0803d169a105c062851d0ace0dbc294801d09e5011e3d587f6808310d45a882e70c220474129811b069900ee73d8e8d013900de4df88151232246c38e804f07d100365a78b41169a03140068b4b0c1e0c3c7608cd1036e01e467282fb03ee03746f28895086a1d9420b81410cea3d545a88e85168e11c46dc8f751daa041456989bf1aae18041f1803d04ea35ac0aa8da308b60a0473d841104221d1423f80ff0cca3b842ba877b0546107401b81af002e07b444985970b120a541848f5d1eda11140eb81d910ba19a47a04037820a2d0420b80c515a626fc3c283cd091e00bc01e860f0c0210d43b28097050e0a2401b804706a204c412c86d7065e1c0201bc3cd086a16f401a853b0a5e14fc0ce88970a520bac05180e302c606e2006cb4f001a2b5466881b7168201e467282fb03ee03746f28895169a031421a8765082e050433a8f551d0a2d1c2388db91eea3b5408289bf1aae0bb41f1803d035e076c5748af3006e159c3998a7514e239c410887450726181c73c83331d1a15d4348824f1dc216c400b88931dfe136c3a5847b083a35ac2c48da308b607b4148804108920a547a483091ebe0fca00bcb41014204c4242400d969e2b5466881b7168201e467282fb03ee03746f28895169a031421a8417028219d45a88e851b722d1c76a8105137e355c3c283e303b61ccc10887451dfe0fa426d831f0c0235ac0aa8e7b082203fc746824f1dc215e42d8874b083a3d0402c857d0afe003400b801c801b0c645a080c5086a1d947aa8b511eea00340178b41082e031421a804706de04c4060828b004e06e2006c8930b7a0614006832b0075016640a89191236013e02c818d0a6500ee7388e99103d007621a8b51003a023c172800d0a2e094c25c403790be113a01ac4350f1900b644e80d8800b00b400287990a0d004617081be800b00446f281b71aae02140fb8da300fe22540a083e3005a14743d18d6b08c636b4409816b042200d4760830b1daa2d2c187857505160bfc5a68037000a01547ba8b4f1e822b4c1a9801f1ce239e41d18ee11dee0a0c01d8b41002237940db8d57010a07dc6d1807f112a05041f1802d0a3a1e8c6b584631b5a204c0b58211006a3b041858ed516960c3c2ba8f41006e2d3c73883a31dc23bdc1418e7908ee0d4c5a6828b05fe001420b80551eea022c2b580830ba6212c2f887dd1ea60e346dd84890f36162407d844b0d221994151870b1eba3db422281d703b2217411a8f691eb23d1c77f872e80773e7c2398dbb1dfe21843a5870b0b161a2408f872f1ea619940c388391d0a14f416a8214806b00b45a080110a3a1eb43d5803713921aa440c80ab031a0d940e38b4e80232d0401e8b4d006e272402a8011025617ac01a8b4b009e06a4091803a809f00dc5a689c9002204ac0168b41082e2d3c569803d139218fc54883c90e6221240ee860d03e6073a01dc03d15221df43988872806b2d3401b8011005a00d40d482ff10ce217c4e48ad505da2bbc5a08055025617ac01e86430c7e2a441e4877d0e6221cc0cd820902462d3c158813b095229c40e08a0d0d0e120c24082be806b00dc5a689c9002204ac5a0841715221cc406287a4802306bc01d8b4f08ee00dc1a98f4116960c3c76080111ea606dc6ab808503ee0f8c3d18d6b08c6219411481411daa39c40278b4f1ce22a441a98f4116960c3c76081b71aae02140fb83e31ad6118c4328229168227247ba8ed50ad6379444a8201061615d401a852901d2106c47383271dfe3a1474d8ee101863bdc2c4874b0e163d747b6844503ae076442e82351ed23d647a3872f0cca1a4474682811cf1013e23981fb1dfe080418585750186162408f8ef71dc20a041d14035969600f401a403b8f561eb401b8371169a11dc2ee85e1168200b4002808b13922b5425386a906f206bc01e84170c7e00ec0278b410e7a097a027c1df04462d0441e860d0f4a027c1eb83f9078500ee5488ad5139214a4074868b0f6a17cc1b240118f4606bc01680371392015401d8b4b169e0044507811702f900465a681af00762d3c23b8ad3169600b401b8005168200f420b89c909520824008804f007a12a4104841707f60fe442484ad03e61c8c110821d00d6172a027c03b16960c3c76a8ec1168205041f181b71aae02140fb87a31ad6118c4328229169a00dc0168005009e07ec02a8e7104020c2c2ba8f411b760a041d18ee11dee0a0c73c8de508ee3dd46d1886100c62d0401e8b4b055606bc20b856b0afa0dbc23283a902c6124a031cf9f1dfe080c3a58e850e1620e4031406b85ca) (ReplayFast.packedGroup 6 0x1b92011c429043612ea010c001105a00845a6800d16a2170c01184b30ee5008e5a0803d035e1e8c0008b4d081e00345a885c3030e00fc5a881870b961b92010cb4f137e00045a880210a52008c307853e80470084293851f0a522d3c4df8ad3168206bc3d18001169a103c0068b510b86061c25b85850046027c3e480870a2605240a5843316ba139405e84e30761008e0068b51030e1e8c0d785c305320092010cb4f137e2b4c5a0803d035e1eac0008b4d081e00240068b510b86061c010831f11c2293c43980990db61d84104828b0be20ce41aa861b114100865a789bf15a600045a68b51001a0014010876f0046027c1e886610a260b9c3834023969e2d44002800d00022d3456989bf00421dbc5a0803d035e103c2e1802b0f46036c6b58d5708c60f8c35f81f710ca08a40008da303c60eec7428b4f16a200140068b4d15a626fc0108e710f622d040a082010ede002477f8f41007a06bc20785c31eea3b5410482c70b96078436a86d70bf20a0424b855d0f2239e437b819906663a341a581010d220b9c001815701b206fc2208f9f02c6008a015c33f005608740f085f90dd61c6c3ce402b968200f42078b510b860e642ff88f908820b9c16983c50dae00ac12c4023800e136a010cb41007a06bc41e8b4f0f46103c5a885c3030e132425b831105ce008404f83d10f921b34289814b0512110421984e50bfe23cc52684e3095a117c19f4021968200f42e581e1066a0c540378089037e008c01c4009801204145a7400999ca044c6ab81b303ee0f8c00680a700020c3c5a885c31eea3b545a08cd104ea19d4432822900123b041e68b4d08260c3421a80c507061c7428980490d820f3c0108b41018a0a643d181af081614ec29784870512025c5a74021804211b42be86011f3e35ac6f2807b022a22540b58da304220934185847f1cf610442ba8ee10cca3bdc77f83ae8043029c14c8b510b862d3c4df85330c0200f421180690a221f542f3817d102e126a004cb41001a029c14c800116a2170c56a80831232246c4928b4d031a10d41c18513073a018427c849b100a0cf2000c001020a2d3a000cb4b15aa2d3c4df82ed001a2d0403a8b4d0002002448c891b031a14742b38529007a105c0108b41169e2d2c000891b123206342b3803d00ea14742948b4d082e2b544df82ed001a0334363815309020bbc40d8031086a1c72018c1a50c02298c0b68a970081008601080a5013e00c418f836510e618342048209084a1754254807d110e068c0ba8041096900c620b803d0a5214745a885c3030e14cc01f85cb03be0bfc0d48511006e1a94018402196822d3c2b3803d0a3a14a42e68417137e2d442ed802106ca0734204881b053e1a34021806d02de05c412382428043176c5a08417007a14a428e8b510b86061c299803f004210940d581a9053e010c35281b900662122010cb510a662d0401e85290b9a077c02380670b961b3406482cf004200c2023c60116822d442e1818707b203143664041887e2c4c2e240338102194a018c0811091000600680a700022d2c03a8b4d169e05cc0068b4115aa2d442e180330a3a0b6c2b3885f0a5200f40cd84170082105c2e186c50b7e05642ed8135053e1a34003857f0ade0bbc1a1809903ce09dc13f827b07020e140188b5c8083010406686c706d6054c1778047063e0bc41a180990afe00ac13d826a808f2d2c4df82ed034a159c3008a63152e17143568b13087e05b438b858d11620b9c1078979078101060068b4d16822d3c0b9800100662d442ed8135053e001c2bf8550806f2d442e181870a6601ac188851107e100ce5a780331696011c1738b4d001a2d442e1877280672d2c0008b4f035e1e8c0198b4c80032d2c03a8b4f02e62d4401b800116962d3c006807500822d345a885c3008e0b9c3b94001801a2d344298ad5137e0bb440d804110fa061c12b87430ec20d9401780010a6610d403940759aae1afc668808503ee2d045a789bf1e820f8c75f8b4b001a2d442e18f551d0a3dd476a8ce50532029c33a81db0452023c0048b4d1dfe3e7c21a80c502ca0e0c03a812703a639c43008893028235ac6f28205112a084423f8e7906160f1a047cb4b01072d3c0b9800d014e0a645a08ad5137e0bb45a885c3030e2d3405f8435018a0e0c360804d0c221a9c10e85df0a1e01dc036827903921c4c023805880eb0ddc38e406b80020b3433f4063814e170c15c82eb0ee5016607080df0b9a079413181fe801b2d345a0800d018a080a006cb47001a01645a08b4d152227243ac837916960314307405980b22d1c0068473169d0176668808508c621943998b41168e11c46dc8ce50cea0da40aa841080b3355c35f808503ee03746f2889502420f8c5a3800d06f22d2c1878ec115ee3a142388db91eea3b5404583031ad6118c4328733042211fc1858ee10aea3bdc5a78f4106a60a0c7388e791dfe1d2c6d1870b10c2162c3e788390cca1cbc7a38f5f1eda11140eb81d910ba08d47b485a10b3a165c234881f19ca04f409c81ea803b21843e7803a801b003400e87990a0d013e5a0803d08422d44306831f074e0cfc29981830995007600e89bf169d007600e8b4b061e3b5476081b71aae02140fb80dd1bca225409083e3168e00345a788531ad6118c432873304220c2c2ba8f411d0a11fc7708ef70506)) (q (ReplayFast.packedGroup 6 0x5c1878ed51aae1afc668808503ee037444a8b41015a36b439982111d0a1d140058b4f1ce239e407f85751d1a093c7708005136e0f8c0008fa11eea18046b58eff1ce206cc39488650e6639e45a384711b723a1476a838f004100ae20b80088043083426f4017802e2d3a00fc3470f4618044e58616802f2d045a68417002e0c7c00440179bca002c00b8427136e3afc6ab86bf010a04840fb80dd112a39c4100830b16962b7c77f8b41169a105c1f18b471b7200047d08f751daa18046b5846310ca1ccc23f8e791dc215e400ecd6b08c62d0401e84711d0a3b546d188610f9e20e426f881f08b6153200bc00b1d7e355c35f8cd1010a04840fb80dd112a39c4100830b1d0a1ec44db8eff16820f8c0008b4708e236e47d08f751daa33941a7867503b63b8439985790c0239e46b58da31d1a083403284de80172d3c5a3800b169a00040068b4b1d823bfc0db8de50f322d4c5a88f5508e236e47428fa11eea2d0466880c5015a06c441885af0ed2092403c8d6b014220942b18703112608ec0fb83bd1e8203743998895042211fc18587bd1b460074764400d969a1e644318b5316a216dc5a080c5082e00f400b85e10bba06c422885af049211b42f7831f0a662d045a887410112054c07c81c50019005e5a08b4d082e0cc2006c423045d002e5a7800d16822d3420b800b018a00045a98b510b6e001441688250a6621e454c8d6b002e20b45a0803d082e14741b782ab0012007c2de4017802e00d444981d3061e3b547428b41000237946dc8d5719a202146d18dad0e660f8c5a3847108c60da474686bf03ee03746e181470e8a21843e7803b049e3b8477b80ad042203fc2ba86751eaa3e847ba8ce500421124151841d0b12154c7b68f5d0e163d0200fc3190a2100365a080ad169a105c0058d570d7e02140fb80dd000236e47ba8de5112a368c6d68dc300120c7c43c8a991ad6118c006400b969e000400f8da31aae1afc04281f701ba2d1c2388db907c61e8c6b5846310ca370c0a3800b0ab20a3423c8211061e3e847ba8ed5005a3bfc0008b47169a007c56f8f411d0a355c35f808503ee03742388db907c61e8c6b5846310ca370c0a384790e8a002c2ac828d04222d0401e84131f423dd476a80c5105a00246f28023065a0da4015402d9d8211fc1858ee10aea379477b8d571ad6118c1f188611d0a3b543e7803b0cca3bfc1d7402b866600b2011c8930aba119c1b740219d0a07b200fcd570d7e02140fb80dd1b722d1c238800b0ab20f8c3d18d6b08c621946e18147051a00047ba800c80230f7416f400d9dfe3afc5a58b4107c62d447aa8b4708e236e47d08de50f26368c108847f10c20c2c3e784ef1cf6122a001c55d056d0006018800d0002000c4e4802100562d345a0801f002210c4019800d0002000c4e480210f4606bc01182990019008e01184a715a62d3a019c77d0792147418f85290806223401e80c9058214440ef4031820a2d3a011c231169a0e5402580a70045004620982d50442087404687dd002100ae000800d00a62d02011c27305aa0d9c10940219696007e001800d00022d044e48ad5094e1b0c1b083770011000e000800d01a22d42000c00300022d044e48a910eb20c7c1bb8008800700045a08003035a0c7c1bb800880072d040108005000500263df8b4c800b2d34062860e800700045a78ad30042003400f8a91000a008c5a08b4f00422d34001800115222d3c07480ed0e4a2b4c0108b41007a003400f800507c21aa404581c70c5e1a0424883150152175c01540039d82355c35f808503ee0f8c00089c90e9235ac231886504522a44074872501a60c3c01e81411ce22b4c7a08e85001a001476a80031f3e137411682271b7607ec77f8dc304021ec41858575018600c410e80e3062a37940ad805b0fc6283c00440319f3e3b043a4830f1ce23d047428f751daa1e6c38c8ee11dee1d2c38586890e5e19943488e8d050239e2011c09f07a200aa004c193092d000e5a78ad3003e27240048a9101d2108401e808b000605ec10e80e30daa01b40b185f10672097c13688490afe10d41608406800703a4210803d000608842e582c7067e0dfc04880230589000e04580e908422d3c569803d0daa1b5c18a85f90be20efc04483ad00060d04423825f06c60cfc0c0881d05b9002654880e9007a0e0c14c80a702f6087400480e30bf201b438d826704e20d141b184dc80571de438f40219682008418f8377004b2d3406285ee804300044e48b4f15a62d2c1768ae515de2d0401e800d003e2a4400280d30e4a03b41f0861901d229d4354808b038e18bc3408315043a2d341c185d916be265416281a1033e0d6a004c2c511f2110444f4001801200043cc8506800300240008b4d004200ac00680248057103c5a0803d0a3a0314366402596a2170c28e8025174a172c5a782c70ace14a402740259682147401e840f030e0094066889b019603242ed8881005606a409186a500622d3a012c0250ace2d3a018c8490acd00ae0ef82170ede1cc2012cb41007a0aac207852903be06ac0d481230d4a2122011c441078900865a68b41018a00045a880210a52008c5a789bf0c1e14fa011c82d0002183c0068001169a2d3c01085270a5226fc5a885c3030e29b40128221043a087c2e5823305ca10cc0114025801a2d440c387a3035e) (q (ReplayFast.packedGroup 6 0x379467281131b7202b473884711d0a26fc7d08ec116960f8c7ba8cd100f2368c44180c700fe36b444a873304021ec423f8e790616183c01a8d6b009e1c0c1c8805880970d5c1a14049807a1ea40d4851d05d100ce1f5878b07c9003e0078b4d169603141d240279f421afc0d981f70e52219411488950f622d2c7608363000e039c0bc8591029a1cac12686910585003e01e800f169a00040218325009217842ee8b4b08262d4406287d5005e173c01987a308f60f2414788490a5210b401c82c707d606a411f81790daa0ad407c8027009500ce5a68001064a2d445a58413001e0314019804680970e8407340478c3e0d8c2f74033969a00bc01e800100860c9402485dd0bc2003c5a58b5100661dbc023801b15a614dc48f891d031a14cc23a8365039a00e200dcb4b00020c943ea8b51169a00bc2e780c50b72104c05385ef06c6001c2878179105e08bc1b5801a808f00f43d481a90a6613f401c887280672d340178b51030e000402183250b722d2c02387a9035200cc1e4404796a2061c00083250b722d345a58413018a1f5425786e5009a173c188848e801f010c0008b4700962b4c29b891f123a0634007880b06f9003e5a68001064a01242ee85e1168e012c5698537123e24740c6857f0ad62d2c209802516962d4418f83190a66003c35285110306011c0c880f280972d340218451007a39c46f28d570d7e2d1c02581f701ba22540908db91696104c062804f0f4621ec1e4847b093614a414586da809f3e84760820106163a143d8804308e2355c6f2800107c63dd46b58463050211fc73c8e8d009e01667a08eff1d820f8c76480b51eca3d9c32e866f066e103415087cf1b462182027c4611b462182024cb4d1696104c024843509b1012e6ab8084809303145a640478352060c3724043969a210400085e50649010608c84da807f2d1c0c3816880771b9410c876f09a900e63ea82f4806710843ea81b90ff610da015cb471b7211c413240219ad61c540d38dcf1ba2039440f883f0a99007e7428ce508c21c84295401b96a60d8c08880890e12173c35280e7076a124a000c00116822d3418d802a80331c0c16c400180020f4c5a04017969a10542ee840480270914058824e802303bc07887ad0c4d002e00d801900262d0406288228003004400f800116822a445a58799000a0f9c5a74001801600045a98017003e00443cc886316820b6c5a88b4b0f32029c00284d3019a2d3c228853308da115c5a685e10bba10d4426401780022d4c00f8b4b00221e6400585bb002e2a445a6840f060a151200bc00b16a2000400b401f80022d4c008879900162d3c22889b716a200340c38b4d104e1a0a00bcb53169a10d401786c102fe203a008c00116a62d345a7800b0b762d040108a91082e00f40088b4b0066007c01b8299014e001421a8751018a0c34049801701d20f2c1e78489081620f42828055021602dc1cb80f8806700f454885bb017e0e0c14c80a7000a1d5421a8751061a015410e887901d223e41e785e10bba06bc071848702c60e1c12f834480232d045a68b4f0042105c0008b53001616ec019801f1ad6004475f80370532029c21a8751018a024c1ce812d01f2042c2444037968200f420b89b7035e06ac0d483c90256212428e8122803f007c03e83210d8a0d92008cb41169e00840568e711bca355c1f18b4d006600b444a8201061600045a9800b1dfe0d4c7d08f7508c600ac01b831f1ea600d41408f411d0a3b5473c847f1d1a3b8415285790d22030c0084037830e16ec21a8773005e00ac36084bf00c6097c42981a900e500ce548800116a6002c2dd8383043a00ac18f825f01d206a4221402196822d34010800116a6002c0198b50806b1e8c54c8878806716ec14c80a7086a1d4406287d5104a00bc36086b7025a14442e785df02f100c60d781ab0a22299c2e782cc80233d045a780150272210c008402180022d4c00585bb169a10d45a886c10ea20a645a78b4b15be3afc5a08021030e3d546ab86bf010a07dc7a08de51d0a3e847ba8ed5005e105c056803d00c6177c6d188530fe601fc22d8d6b004622542318281042211fc1858ee11ce239e47468eff067500b635f808503ee1abc11488531ad60ffa010cb51030e16ec05f83830532029c21a804d043a1b0435385df0a1e01dc03682790482037c0708059035e079200bc4350ea20314096400b8016005c3cc800116a62d345488b4f136e0f9c17b8261168100763b0884a802f005c6f2830f1aae1afc1f18db9168e00047d08ed5015a02140fb80dd112a368c00e8dad1d821ccc23f82111dc20c2c2bc8ef7169e3d041418e711cf2008442980011f4236e46ab83e3002e0c3c6d1801d1daa379435f808503ee037444a8dad0e663b0423f8ee11dee02b4108830b0af23d041418e711cf23a147ba8d6b08c6218441c866505461c2c3448eff0e5d00867388f411bca3a147ba8ed504ea218441c866505461c2c3448eff0e5d00766f28d570d7e02140fb80dd112a02b400b8b4d081e0c3c1f1800100162d1c6dc8e851f423b546d18dad0e6608443a28b4f15be39c473c80ff0aea00842138eff1d0a3a345a78da31bca3dd476a88531ad600742318ee110c220e412740219aae02146d18dad0e662d3c7388e7915be2d0401e8017169a103c5a38db91d0a339413a845b071e) (ReplayFast.packedGroup 6 0xb4516822d240008b430006001418f8035169d00165a684170011000e5a684170a1100065a78001063e0ddc0124001969a03141018cd10086000c4db8a9114da29dc6ab8085007a02b45a6841701d239c400088cb1d0a001c35c8fa1021211bc56f8325000a37941f18f751dfe00343a4834710f235ac0d787ad031a118c0da82af0d0221c418a8895018a0a6410e82010f620a0473c8e8d01fe003c10e8299018a00f420b800b091e11f4163825f067e04940c0837f0c9e07d2007cebf08fe15dc0078299018a19d46728d571d0a37941f183f51e82049c6d180c30f36093400f881f0e21003e28a834308fa1d4c04d400d81722d32003c043000626dc3a48b4d001a0c4c01e800700020c945a58413000a2a4401b801101d2101400b83430bc20d7c1ae8373001e0cd2008ca9106b1003e0198b4a801b2d340028b4b000e000c00083df0086232c548863301d21bb402a8037007a104c0628299001612241cc807107b60cfa003c00500a63bfc000800300860c945a5845d15221c9443c87ad05e63e844db8b4d05ee355c13a874905023b041f18cd1036e01e444181f70cea33940ed82291b46078c1dd8e711cf202cc105807b040237946b5824d0896092c742886f10723b24771857b1e821dec1418f750e96001c5a6800100860c945a5845d0bba000c4db8a9105ee17847a08d5704ea1d2400282811d820f8c66881b700f2220c0fb867519ca076c1148da303c60eec7388e7901663a146f2886f10723b24771877b0e961c2c105807b040235ac126844b049615ec14180e9007a21e40d7883d005e232c3ea8299018a104c7ba843d1f421a240c5872f0b9e061c2a5881f027e005409c848f012a00ec0138514800f1c2c6dd8689004202ea002c00d07a600140218003000e0002006c31f06ee0092003c9b7152229b453a800d02122d1c5808879031a14b434e8851020608f431287d3025e0e6a002c00100860f8c0018b4b1d820014003800f063e1f0a007c1b701ea35ac6b9888303ee03745a38b0109ea109c2a6854908e236e47ba8e8502ce23841fe8e711dfe00747a08fa1015a3794431856d112a355c6d1830b0f62118c6d688610e3211e43e78e790822207c76481770509001e5a680c51d8206dc1f180010006001407a8d6b1ae6220c0fb80dd169a010c1928b4b001e379444a8029168e20c46ab846310ca1ccc108830b00220ff47d085e10bba1a7c43e85f7000e014458082bd082611c46dc83531eea3bfc738803d06260bf473c83a31e820b442158da307d621843e7844b013a3b243de8f530a7a285402480e90096063a007cb4d018a000c0008043168e1a7c43e85f70692001a006c9b714e22a2453640078f9626dc548899914da29d407b4005800e00145a54007969a2d2c06283a519a206dc1f18079110607dc06e8ce51d82010c0018b4708e236e44db80011eea2a4421e8e7114da3e840568a771b46355c6d6802b08f208041d1830b0c0237946b5846900ba3d0476581770b323b8c2bd8ef905060a8c38586891dfe1cba001c3d316a2003c00080430bc60c945a6802d00061a6c01880c5031a105c003831f09b6043c28e84bc800f00d40034003969a105c001831f0049000e668800100860c945a6802d00f637940db83e300f2220c0fb800d0d5e22547428b510b72061c0628299082e00f40118da3008a39c410087b1005e00fc2e78dbb0cea339400785e308de2b7c7ba80351ad61c0c00c82d71cf203fc41c80130aee001c0d787990f561eb40c683d91aae0abc3408125004208247a08003137e15fc00d86310a5202a418a84910b96213c15d849480073d547d080391d7e3b2477184cf12de000a003cb510b72061c0628299082e00f4011802f16a200fc2e78417053203140c385b90a6621e40fc831107b202bc0df81a900d2001c020404581722d32011c04500be015a006cb4d082e003418f8024801b39c41f1802d169a00040218325001e0fdc6d18cd1036e01e4441867519ca111c6f280351ad61c0c1ea8e7903ee08a444a8e850f6200f456f841708b6031409b854d1d1a1a44009804700723afc7648ee308de01ec2b683330aee3e847aa8f75086a1d9400680231aae093440f82c8807317842ee802f018a2d443ea85cf009a14bc29981f10f321eac3d680e7055e08fc01c8124809b00bc5a887d50b9e002c14c80c5030e16e41ec8457035204cc0038039097a070c446404781722d32016cb51001e00042f18b47005a1a6c018c043031a2d3443e889b0a3a12f420b810b021a043c008862710a6136c1bd8739085e0c7c0c483b8805b2d340218417005a00d418f8024805b36e45a3847119a206dc1f18079110607dc41a8d6b0e06219401580ad169a00040218de50e66084474287451ce239e407f803d082e031433a8ce5001e11bc56f8da3026e116c00c838f0a9a1f3c009881f0aee3b2c7718eff000211bc77b8de5168e0fdc7d084711b723a147ba83af001a3bcc6ab859a80372d441e4853f035e07e41ec804d0b9d003e5a680c5169a2d2c1d28b4d16962d440078b4700020c942098046801f00040218325169a00b400789bf16962d4420f85e10bba1f54604860f0062006a016c04300b2003c4e189c10ec217ec6ab8db9015a39c44df83e31bca214c0168895009d01660008043001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080004009000000400001000000000000010008420000410200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080004009000000400001000000000000010008420000410200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080004009000000400001000000000000010008420000410200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 58, 77, 82, 87, 100, 156, 178, 204, 207, 218, 235, 250] 0x400080004009000000400001000000000000010008420000410200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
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
    exact (j14.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j8.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j12.mp hpred)
