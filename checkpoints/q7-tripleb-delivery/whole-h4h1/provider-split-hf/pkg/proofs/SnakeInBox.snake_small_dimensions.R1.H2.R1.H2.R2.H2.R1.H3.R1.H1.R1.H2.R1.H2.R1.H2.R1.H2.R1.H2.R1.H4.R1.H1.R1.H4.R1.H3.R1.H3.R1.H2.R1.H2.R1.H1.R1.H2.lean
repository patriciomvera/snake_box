import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e638c69873)) (.fork (leaf 0x14622c41803) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1288a0)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de39c678c7)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x117e2826c)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x130830)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xcad8e240)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x13f8ce)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19e27c4780f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c8a8)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbbd702de)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x13b846)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x20238440861)) (.fork (leaf 0x17a2744a81d) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10ce12266)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xd9dac248)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x14167b284)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13a2444688b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12a824)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb2d5e2ba)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11fe38270)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x15a29416825)) (.fork (leaf 0x1762744d893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x106605262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e4da)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x4f01e)) (.fork (leaf 0x1a62cc49883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfb5ef3dc)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc357f2fc)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12f65727a)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xdfdb824c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x146685286)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15226444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe7dc838e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac728e3)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11be3026e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722644a889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0xced96242)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x13866927e)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x110a1f)) (.fork (leaf 0x16228448889) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xf75e725a)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbfd782ee)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x13c8c8)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4d897) (leaf 0x15587a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1348b8)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdcdb224a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1438d6)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12b826)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xb6d66234)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x13a844)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xda19426845)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x109e0c264)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4346)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13de744e6)) (leaf 0x1de3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2644b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xc758723e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13365f4bc)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1c22844f891) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x114e22442)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0xde1442784b) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x148e8a512)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x18628c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe6dc6250)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac678cb)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1378be)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19222424809)) (.fork (leaf 0x1422644b889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1025fd3f8)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x121892)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x13766727e)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1a224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf55e3258)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xbdd742e6)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12964b276)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239434865)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x154878))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10de14266)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x14267d284)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xeddd4254)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb4d62234)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x121e3c272)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1622bc1882f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1328b4)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0xd45a1246)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x13be704de)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfcdf225c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13165b27a)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822844f89d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x113e2043e)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe0dba24c)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x102a03) (leaf 0x147e88288)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 32 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 43 3 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13623445883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe9dcc252)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb0d5a2b2)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11de34270)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13e2744d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xd0d9a244)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x139e6c280)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x5)) (.fork (leaf 0x1a625449883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf95eb25a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11e80c)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12d653278)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x110e1a268)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12681c)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x145683286)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 35 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e23c4580f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf15db256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb8d6a236)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x125643484)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xba16c2684b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x152874))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x10ae0e264)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xd7da8248)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x13f6774ec)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xff5f73ec)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x120810)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x10a16f) (leaf 0x1346614c0)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822844e891) (leaf 0x2bf))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1368bc)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe3dc024e)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x149e8c516)) (leaf 0x2023c4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 40 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(prev h 43 7 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14624c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe65c5250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1a233c668cb)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x118e2a26c)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1322240c809)) (.fork (leaf 0x16e27c4b817) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x101dfc260)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xcbd9031e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x136e6627e)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14224447889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf45e1258)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xbcd722e2)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x128649276)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xea1cc32863)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10d613266)) (leaf 0x3a43c86d0d61a630849052))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x12589a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x141e7c284)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 15 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 26 5 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2744688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xecdd2254)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x11a804)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1398c2)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x620bc1682b)) (.fork (leaf 0x1762744d81b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x107607262)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b66f4dc)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x5d03a)) (.fork (leaf 0x13a2644a893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfbdf03de)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xc4581300)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13065927a)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x14227c4e899) (leaf 0x1578fe))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xba1342280d) (leaf 0xe05b924c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x144858)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 5 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1922a444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1298a2)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac738e3)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x138840)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0xea1541a815)) (.fork (leaf 0x1722844c889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x103e003fe)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x122814)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x140850)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x340580a012223846010) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf85e925a)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc0d7a2f2)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12c651278)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1be27c4d897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x110619268)) (leaf 0x1ea3746a895))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x144e82286)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e27c4788b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf05d9256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xb7d68236)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x124e42274)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2844e895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10a60d264)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x124818)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13ee76282)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2644b893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xfedf63ea)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc7d8830e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x133e604be)) (leaf 0x1ee3bc738c7)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1c22844e899) (leaf 0x2bb))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x115623444)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xde13c25847) (leaf 0xe2dbe37a)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x14968b514)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 14 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe75c738c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11ae2e26e)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xda1341680d)) (.fork (leaf 0x1b22644b889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x102dfe3fa)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xcdd94242)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x137e6827e)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16224446889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12d82a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11d88a)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12a64d276)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e440879)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10e615428)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x142e7e284)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2444788b) (leaf 0x148860))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xee5d53a8)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb5d64234)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x122e3e272)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x20230440841)) (.fork (leaf 0x13a26c4a88d) (leaf 0x151872))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10960b264)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xd55a3246)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13d673282)) (leaf 0x1da3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x79072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12f82e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xc658523e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x132e5e27c)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x14227c4e821) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x114621440)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12781e)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x10c17b) (leaf 0x148689510)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 17 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(bitC h 60 0 5 (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19626c45883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xeadce252)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb1d5c2b6)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11ee36270)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x7a0d416825)) (.fork (leaf 0x17627c4e89b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x105e04262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13a66d4d8)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x7)) (.fork (leaf 0x1a625c49883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfadee25c)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc2d7e23c)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13d84a)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11161b268)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0xdf5b724c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x145e84286)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf25dd256)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb9d6c236)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x126645274)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2744a88d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x133836)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd8daa248)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1428d4)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x12620c09803)) (.fork (leaf 0x16e27c4b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xffdf83ee)) (leaf 0x1be33c658c7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xc9d8c240)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x134e624c2)) (leaf 0x1de39c53867)))) (.fork (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da394668c5)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11762726c)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe45c124e)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14b68f28a)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 3 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e634c59873)) (.fork (leaf 0x18622c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe5dc4250)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee39c6b8c7)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11862926c)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x12222408809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1308b0)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xcb58f240)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13666527e)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x12223c46889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf3de0258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xbc5712e0)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b8c6)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd219c32863)) (.fork (leaf 0x17a2744681d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10ce12422)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12581a)) (leaf 0x17a2ec598ab)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x14167b4f4)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2444688b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12a8a4)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb355f2bc)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x139842)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0xea1941a825)) (.fork (leaf 0x1762744d88b) (leaf 0x150870))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x106e06262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f280)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x5702e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfbdf025c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xc3d802fe)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12fe5827a)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c4f897)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15787e))) (.fork (.fork (leaf 0x103163) (leaf 0x13583a)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x19a1442680d) (leaf 0xdfdb836e)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x146685508)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19226444809) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x129822)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11c63126e)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22644a889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x10c145) (leaf 0xcf597242)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x1386694d0)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a228448889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf7de825a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc05792f0)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12be50278)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10fe18268)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xdcdb2362)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x144681286)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 5 (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12b8a6)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11b806)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13a8c4)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xea1942a845)) (.fork (leaf 0x1422744a88d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x109e0c416)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xd65a5348)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x13e675282)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2644b893) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xfedf625e)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xc758730c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x133e6027c)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822844e899) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11562326a)) (leaf 0x1be35c63857))) (.fork (.fork (.fork (leaf 0xde14427847) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b288)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe6dc638a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11a62d26e)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722644b889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x102dfe260)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xcd593242)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023e4748b9)) (.fork (leaf 0x14224446889) (leaf 0x14a864))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf5de4258)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11d80a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x129e4c276)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c440871)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10de14426)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x14267d4f8)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19a2744680d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee5d5254)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb5563234)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x104169) (leaf 0x12263d272)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xea1cc1a833)) (.fork (leaf 0x1422744d895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10215d) (leaf 0x108e0a264)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xd4da2246)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x141852)) (leaf 0x1da3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x72064)) (.fork (leaf 0x1aa2744c895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13e84c)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de39c578a7)) (.fork (leaf 0x1c22844f89d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11462126a)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x104a07) (leaf 0x148689288)) (leaf 0x1de3ac678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19623c45883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xea5cd252)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb155b2b4)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11e635270)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1422741081d)) (.fork (leaf 0x13e2744d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x105603262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xd159b244)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d280)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x85)) (.fork (leaf 0x13625c49883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12e8ac)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11e88c)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x10a16d) (leaf 0x12de54278)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0xdedb624c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x145683504)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf1ddc256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb956b236)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x125e44274)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2844e81d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10ae0e41a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd85a9248)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x142854)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xffdf825e)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x120890)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x134e6227c)) (leaf 0x1de39c63867)))) (.fork (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba354668c5)) (.fork (leaf 0x1c22844e891) (leaf 0x63e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x116e2626c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe3dc037e)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x1458da)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18624c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe65c5388)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3ac668cb)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x13783e)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15222414809)) (.fork (leaf 0x13225c4a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1025fd260)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x121812)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x136e664ca)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16224447889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf4de2258)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xbd5732e4)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x128e4a276)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xee1cc33863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10d613424)) (leaf 0x10f1d3))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xdb5af24a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x141e7c4f6)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 26 5 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2744888d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xed5d3254)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb4561234)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12163b272)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1622b41882d)) (.fork (leaf 0x17627c4d893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10760740c)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x123896)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13be70280)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x6704e)) (.fork (leaf 0x1aa2644a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xc4d82302)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x130e5a27a)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x14227c4e89b)) (.fork (leaf 0x14227c4e891) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd219431825) (leaf 0x113e2026a)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1448d8)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 6 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x11e23445883) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe95cb252)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc738e3)) (leaf 0x3483905a0ac15029442024)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1388c0)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b22e44c889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x131832)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x122894)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1408d0)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023fc60881)) (.fork (leaf 0x16625449883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf8dea25a)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc157b2f4)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12ce52278)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3345688d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x110619430)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xda13425845) (leaf 0xdd5b3364)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x144e82502)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 82 [84, 86, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 35 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf0dda256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb8569236)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x125643274)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2844e88d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10a60d418)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x124898)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x13f677282)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e27c4c897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xff5f725e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13466127c)) (leaf 0x1ee3bc73867)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1422744c821) (leaf 0x2bd))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13683c)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xde17c2784b) (leaf 0xe35bf24e)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x1021fc3d83f) (leaf 0x149e8c288)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 63 [64, 61, 31] (by decide)),(inc h 43 7 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19224444809) (leaf 0x14685c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe7dc8250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c728e3)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11b62f26e)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xde13c1780f)) (.fork (leaf 0x1422644a889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1035ff260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xce595242)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x137e684ce)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x10ea1b)) (.fork (leaf 0x1a224446889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12d8aa)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbf57723a)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13c848)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023f44087d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x134838)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0xdc5b1360)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x142e7e4fa)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19e2444788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215422815) (leaf 0xeedd63aa)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb6565234)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12363f272)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xba15426845)) (.fork (leaf 0x17a2744d895) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10960b414)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xd5da4246)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13de74282)) (leaf 0x1de3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12f8ae)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xc6d8623e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13365f27c)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822844f891) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x114e2226a)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12789e)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x148e8a288)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeb5cf252)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb255d2b8)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11f637270)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xda19416825)) (.fork (leaf 0x13e2744d81b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105e04406)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xd1d9c336)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ae6e280)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x87)) (.fork (leaf 0x1a626c49883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef25c)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc357f23c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x13d8ca)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11161b434)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0xdf5b736c)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x145e84506)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e27c4780f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12c828)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xba56d236)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x126e46274)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ba2f44e895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10c611266)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd95ab248)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x140e7a284)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x14620c11803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1005f93f0)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xca58d240)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13f84e)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3946a8c5)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11762744c)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x128820)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14be9028a)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc7463844938cd22414333449199920d3c665448989122182247c58d0b160c5a246c52b0b3511be361846e8917218425884b909b9122626b88e709b1121e41a887888e716242c3831680f315243df4019803201e2237c6c1062d043e087886288c31a7434f887888bf219c34889050d1d0c1e183886888bb160c22dc8390b35080e101886688b3160c4364457873e21b20dfc6450c1219a20dcc1bf03720c52229c83b0b3511462948316889f099c131831e82130424431444d8d26240434b444b8d421a6c19144478dee111a224c29f05090c1e18386e1088f1bec19144458d6e1aec18b44438d2a219a183c8690dba0c1c370442d8412083c18f442399d633ea1c6c38d165d10761c68b2c88370e345954419871a2ca220bc38d164d0db61b68a4a882b0db4524441386da291a208c36d1489103e1b68a4286eb0dd451e440d86ea28ea205c375147110261ba8a36880f0dd451a437b86f6287a202c37b1439100e1bd8a1a88030dec50c43ff86f6285a1fdc00b141d0fe61c789be87ef0e3c4de43f5871e26ea1f8c38f13710fbe0d7899c870f0e1c4c643eb870e262a1c5c38b12fd0eb61c5897c86f325bc1d6837912c10f661d6895c87af217c316418f90b2063a03ac85d00e9011e42e804687ab18a43bf43d3852e0a121e8c1a303f50f3e27784f110f10f1e30887910eb10f1630887910c850e565a08b43034b18ac0d28866871b2c8c0008b2487031ab4358887886ff26544cb807188de01c4434437b94260ca450a4375946214b4519436f94422284511436d947e0cc4520435b894a21920d8ca0113fe226c4ec400b801627b44fe400b878a06c41c789c106fa26cc1c689a3070e264c1b7836d06ea0dec1bf835b001633e467b89228017002c498435b86b624fa1bfc37f12910dee1bd895686eb0dd44b3436d86da25da1b7c381130906c61c7837d035e0e1c1c589d513ae27144df89af1362269c4cf898d12fe0e541bc836f12be25844ad894f036225321cac96f072a25aa1e2c38f06fa06bc4f489eb13b20ed44e889bf136226744ca8893132d0ed64ec89c3113227121d6c3ad12960c944a643ad86de253a1cac4d310c10e3e4da832b136d0df60d7838d134106be1c7839506fa0de41b7897112e625ac4af896112b6253c0d7894c872b0e2c4c0438f870e263a1c6c38d07160e044c1438d870e26421c5c979000625ea1c3c987064e26221c0c36d06fa25d21b6c37506da25921bac37b06ea25521bdc37f06f6251a1bfc37f070233dc67a89208703002c497437f86b624f21bec36d06f2258a1b6c37506da254a1bac37b06ea25121bdc37b06fa33d4679891e86fb002c496437b86b624ea1bcc36d06de25421b6c37506da250a1bac37506f233cc678891c86f3002c495437586b624e21b7c36d12820dbc1ba8cef19da24621bac00b124d0dbe1ad893486db0db41b78cf119de246a1b7c00b12510db649b835b90ba24ca005c8591249002600488d100150d6600488cf00150d3e00488cd00150d0600488cb00150cee00488c10015001e00488ad001500160028889000d0cc60028887000d0cae0028885000d000e0028883000d0006000888100050ca6000887f00050c9e000887d00050c96000887b00050c8e42f885b10e90c7e42e885910e50c5e42d885f10e10c5642c885d10dd0c463fb800a861f1904003430b8c7e001a184c63d000d0c1e31d8006860b18e400343038c6a001a180c633000d0bf6301800285f7180400142f98bfe000a17bc5fd00050bd62fd800285e717e400142ed8a7a001a173c53b000d0b9629c800685c714dc00342e18a6a001a164c533000d0b0e2988006858314bc00342bf8a06000a15ec4ff00050aee24b8006851f1254003427f8926001a13dc491000d09e6247800684ef123400342718916001a135c489000d096e2438006848b1184001423788be000a119c45d0005089622c80028447115c00141f988a6001a0fbc451000d07d6227800683e3113400341e98896001a0efc449000d07662238006836f111400341b58886001a0d9c41b000506c620c8002835f105c00141ad800e105400241ab800e104c00241a9800e104400241a7800e103c002418b800e10340024185800e102c002417d8006102400041738006101c000417180061014000416f8006100c000416d80061004000416b80060ffc000416987f600220a1c3f70011049e1fa8008824b0fc400440fd87de002207dc3d7001103e61ea800881d30f4400440e786fe0022071c37b0011035615f800881a70af400440d183660012067c1af000903360d68004819706ac00240c982e60002063c171000102b60b78000811f05b4000408d81aa0012045c0d3000902260688004810f0334002408581960012041c0c900090206063800480ff02b4000407d811e0012039c08d00090196044800480c7021c002405f8106001202ec0810009016e03f800480b3017c000405580ba0002029c05b000101460298004809f013c002404d809a0012025c04b000900b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x28a420543d98abe29521d6c3ad082210242008a26875b157c529437f87e213f41bf83eb075a0f6434842b985722182233c61f0c5d118e193846708c50d661ac885280c30c9c03380608597000431b40af86520b2c05980ae89330c9c24c862c89eb0ca428d44f38f1a1e3c27a84f2895f12bc43045558942155226ac2b90505129619384a489a7135443040098012134a0b1c3fb02c50f1600283c48ee3280427689fe80b7019402d825887e7132446f84ce86370a741ac834907be0fca06bc3310636030c08880b901ad03c6077889d01e11dbe1cf886c87370e6c43643a3874621b22fac0070be915a62b48862847308e44344605800218121a7c34f1099190e00286428d1f1a3c433476d86b20fca2e5c5cb10c9171e2e388648dc71b8c43446df8dbe21a203ac48500e905d6000817488ab000c22a444d889a219a34cc69910cd1d8e19480ae847708ec434423d847a21a2120c24110d108fe11f88688a7f0cc429f4761864e0182017c325005d042e08588628eb70cc406b40578006015a284c3290a1107f60fe88668e9f0d644294205840a219a3a6c1fb10cd1d2e405886c8e93002442a4747900a21b22e6c5cd10c91ca6406886c8e4f2024436471f900e21b21cec39d10d9137626e88608e1f0c9c23144e189c2218226bc4d710c1137e26f88608b9f173c43244db89b621822e4c5c910c9100e2e2886487fb00241fe43f58fae0ee43ab438b88060fd450481b113fe280450584ed13de27cc4ee838b13860d6c4e243f593da0fd20e8c8650b8e23c42e541c98392074418a470b90da20e42c186028dff175423684ca8adb2a042b68a8285a30b4418a46fd8fc61bde3df89070f6d1a46348896c87eb0fd44fb46418c8232fa372c64119790dfe1bf899889fb13f44d446e18fb21efa36ec13d1146050205dcc990fca326a046c0bb011a04fa36dcb9504222e5a31cc3270c7116be56785af15a11ac65f286fd17cd1ab656785b515a11aa62b9812f0646001418f469796120fec5834695972a1a8c5cb46938506225c14645ed8bd217121b4c3690fe2219a220c44110c113be3e6863289a321a414b8240821b043443144ab8fd616cc3db42af8df21bd443c429185220abc14644538906114a20fc36701ba0d0a1fdc8650bda21821fbc48309ad0fbe277886c876b218c2958564871f02fc0ac80ec86fb07a40fc866684030804433437b8ab6157418b4375864a107a1b7c25517a10db632387cb0ce10986132826110ed06be5ca8221172d002e1b7869306da0dd41c38a2f06f60fdc1f7800b035e0df41c78a0f14220ed41fd89c5140212ac4cb43fb933a26c41fd89c51402269c268886087f726fc4d689bd13a627944f689f887df0fbc4e683fb036227821fbc3fb03620fdc4f289fb00162842349c55f14b10dbe5358a690d260dbc52d4693870e28ac2068415080b157c52b4387880a1a4c1fa89fb070e0fdc4f34693941a0fd44f689f687eb0e1c4f189e1076a0e2e1bc89c8870f0de41f789ce86f30fd43498695070e0e2c34883788d2b0dfc4cd469389fa26aa348c69110c225a4220896a8d23219c348886112d610fc4b4469190c625ac02289688cfb2c540038b168ccb2d3c0028b508cc72d743318b5d039e2d7a331c8670c962d7a330c861183e0ae46104657991e1f4c648464199760ee465c463f99b60d6466e43f999c6002467243f787de274c1fc84fd06fa26ba1f7c3f70c7e0dfc1f7463f89fa26b22afca4d10ca157c527463d8a56178c2d14153959e054c56844fd934a12144d344f793fe280427e84f7064518ee5c78ba3174a2e545cb8b89117e2dfa31cc06900c115e643688190af2202a31bc19d039205d231ac70f0e1621e2319c7bf12121ee2317c79f0f1118b635f846908c518ae24c849b062d18763e587bc89b3218423b84d9051e168230bc75911fe1d6a303c6db10d1180e43688051216202a300c7b911e61f021d0c3a110d917fe43688370e7a20122fec7350e6e0c5a1dcc81b077221b22fdc86109b609ac2fcc4e7064517de06e85db816e044407945b38ca2194c18b431986320c6c18f45ad85be0b7418a45a790ce081415c88608b1f1aac35a832289f721a437088ff0dc509ae43084db04d6135a27cc6dd10d113d627c84fb10f113ce3c9878f0f1a1e4419184f309ea21e22c5cc6f0f2a31c22c3c7070e120c8a2bdc7cb0c9a1ee22b3c13b112204fa2b2c56510c5155623484c68a7721942eb853a8a9f16dc2d888788a9715a446c85668a8f21942f285830b9514f62eb85c68a7721942a0849d0bd2172229cc3c3047114de3a0873f062d14d6326866883ff07fc4334533950e2a7222dc52308b512be25a84af09aa14c646d84e08a5f21942a085ce8a4f1b9443444f1858e13c2243c82b090d14963c189010f0d147622887828a37144428445198a4e1dfa1a0cca30682329228bcbe504d22f9a286c5d710c9121624288608a172edc5e64507985a0cec61745058fd61f0a281ccc50a0512462488cce8a0712446664495892a21a2280c78f0f1a21e215cc7270572219a27fc831104e21e2278c3b1074513be1d188ab07350c2627784dc86070c24187866686030c04181866689df236426f44d5895e12d426e44d3906217ac42a44b18562219a252c49908c5125e1db83a0891b210c2464495847a22cc11f431d98de)) (q (ReplayFast.packedGroup 6 0xb942d2494390c6147c2d182e50ad125061388322927f02f409c493d959e16f4568458797ca161c5f342c18b420b042cd493b8fa21ee213fc52704fe13e249cc6090c0924de0e681c7062924ce4998316926b2cc430c8b329267000418a49319076120c22982c10b4124be29587e3076a07660ec8568925b219c15c844d0866218248fc8550f7a215c603885b0836247a495c61506d924a65e4892797ba2fca492c043112d248e14d828492431f8c1da491f90be311c48c891d98ae246e6338c78923321cc3f884910fee101428184148b5716ac191490d851222ec142490995622b12176c44b064618441b642e38eae0b8c3ae42c385da0b0c2d1490589c2238c26d49018f9618540fac66903ea19c247fc42709ce133247dc86109ca11e426e48f5876e0e72479c347083d23c621487d70cd111fe23f870e91cf0244049831486d30da41b3868e8fb71f6c3e287c091bb1f6c3e387c091b303bc44f80f491af21a40c382630481234620188ef0b95233e09981310e75233643187ef0769232e2128374918705742e5454d8aa2153418b48c1816203143b14545816203643b1428f84e20a3c26e44f58a8a13d245cc46b09ca132a45bc3230896187c34c48b38e5e1cc418b48b18c161812456c5490ba1228e23b85ab023f169447685a08237046c08f844e91431e443c9832288e311c4231489b822a226601c80f085a315243e687c2859f0b3c16848978066024c06d802e834306840ba44f189e221b205cc0b901e5125624a888701e5224e43683b70b0a0e82448c86d076e04cc1d0488b90da0ecc098839c911305fc0ba488782220454227488581be100a441c2db05b20c52440c355017a03ac45280ec90ff03d443ec111022a0c7a43dc06f047121d60ae854689df1524277485182b202c40764807894e1c3a152c2a50e2621a239dc1d303aa0c52311c7390e760c5a17dc6230c090bd617a82fb0efd0bf617e82f70efd1ef65f98bf50a2e2f645dd8bc48f57054409b44fd98e613f23d4cc4f18c91e7e6278c608833310460a84188f3b2fac5ff479b97822f6a3cccbc117a91e5e5cd8bae872b0e545c2477396de2e1233ecb6f1715198e33e86628d532b54573469795aa2bb2316c62d15811a465568ac08ccb2ab4563455f8abe2a721ffc3ff14f1198652f8a788caf0ffc539464194be29ca31fc6410c7e1ef462146418cc2314231fc63f08321eac60b463f8c6e1ea460046378c6e1e7c5f64637882e1e745eb4417882e1e6c5e1441788121e645d8440987d61a5c5ce43eb872a19945c34395872a0fac204841716710e561ca8b7087d718dc1f5879715fd18de318877315d118c6317869115ad18be3168657158518b6316863f155d18b62af8637153d157e207855f1511103e1ff840f14e90ffe20383ff14c10fa62b781290d510dde43285510bd212a42e2416790a218c20b2c16702c901260b3804883230ddc0c842ab87d20aaa1bcc379100d0eb61bc89f3075a18bc503440786f2101c31689f486830d0432047f58fea19023fcc3410ff121ce3fa87f890e331b463f486f98d631fa435cc6d18f9217e6358c7c90bb312462e485b9892316a42bcc0b083921565f18bf890a72f845fc484f97c62fda426cbe117ed212e5db8bce90932ee45e6483597222e9a419cb93174d20ae5c88ba8903f2e4c5d4481d88262dea1c6caf30719206e57a838c90272b34570480d954a2ae2405caa71575002e0058a949013002c549480793e6101a1bcc80706f2272a403c9c713bd0fe666983f8882b33441fc440d99a6335a202ccd119ad0e1e1c38a7c87b30e1c53d400b870e002c53f438b87b2298a1c3c807080a1054206838b070e28b2403c3d914cd20161ec8a6487f333541fc4491998e1242320ccb70c811fe665a86408dcb32cc37247f799621b921a0cc8d06811fd664583408a37322428d47f1990e146a27ecc8509f91f9664184fc8cc31ef461f441d983a107220dcc1b0835141e60c85070cc2309a283c50718691ef63d587bd1826198461147bd8a0e30c23d5cbfd0f532fa43cfcbd30f3b2efc3cdcbad0f332e6434bcb830ccb0e545b64413967e104a208cb3d0821102e59d840a8cc72cdc2044395882e198c3328b35072a2d12332c66516a5198e3318b60871b2c141c64401960610021f8cb0107e119f657e83ea882f1e5c20b867d15f61a5c585467d8cfa2c623cbcae50ee72b4c348cabf0caf2aac31fca9b0c6f2a142afca71081f0ffc52e4407940a0eb21ffc62f0abe103c2038a2514060ffa2afc55f14a118be4f8862d938e276a1bfc95b06fd108e4ac837e87f3108c1fc863f19c10fe61fc8ce88847108c316863f19bd18b61fc8ce686830d046508657192d0d061a08caa8a37146c64f86571929146e1a08ca889fb13f464e8657192513f61a08ca6883b10743308c2a883b141c61c441b88361984614441b8a0e30da20cc4190cc2309220cc5071865104e2098419072a2d3220cc66516b5104e3318b688823104420983951695104e3328b588823198c5b3440b881610441ca8b48882319945ab440b8cc62d92204c40908160e545a3440b8cca2d52204c66316c50e361c684090d2e2c4a204c67d1641100620e84010d2e2c42200c67d163d0fc620d83f10d2e2c3a1f8c67d16390fae20c83eb0d2e2c321f5c67d16350f661ec84130716) (q (ReplayFast.packedGroup 6 0xdcc43141fb8a4a219c3c387830fe606940fd419f802a067a167c17311d107260e48315059e22224fbc17313ed21ee43483c310f527461dc89d09357062c4d549a78c8a269a496c2b103760a2a113c08f044e097a0c0c17b03021f2c33848d1856224b2460c0d91181155e327855690b32344432418d8c3221640c64661900a1982504c2b103460972503c6150f9619a2502c83b0e4d280e43685ad07392806213866e93ff205c43649fd817a04da4fdcc07083527e621e8564833f220c0cf4557886a155a4fbc16f0d6e189c47449f58c4224bc19149f383b2252c19142d585a60b5418a442188420dd242bc61511e1157e42b885a843f086c10f8876887f103c2af853312a229b2022c045087e218a0c7c619031d0b4639587e105a126d65f78507936a300c28349f193d6100a3d1c7a318e1048e540812315050196032807d0279234e26588d3099927ae2c0857f062d260e4cd8860841b312c6298c6910e221cc24889830a061fdc10687f093d3179443049e790461d3a4f2c86502ba255e2e488f70b8d087e5ca821f172d23a62fe860d0c09086e5cb8b95043622fe34a88668d472e5445f8b96843f1a8c10f88668f3b1e7420c46558caa2e5a446c80514de29dc4ab88628bbb21942ee85d30b95192e07a888d01e51736432840311d217321eac7e107a9073e0e7864b10cd278e068831e93c304e4031813e93bf2af42d78ac515b124763f887e99366247231dc63b132d1f761db83a4855f1f743f482ae93bb2b7c55e8ac493b722843c348b590ce080445a81fe86130c244304889833a22224ebc95b127a0c8a096c0b101ed04ae095812d10ed27064d98c5681c303844e048af915e08f24eac46b06451d5605f875493a7160c41d880e93a321a4151806f0479273e2f2859a91d71e244758782939b175423684c693830d344e049cb8b0620e440749c98e1222844e3c00304de0c7a4e0c03b01d926fe3138604937b02c44ddc1590271087610e88768617219c34a8b9e83eb19c40fa830b0645261e41c8746930b1c64146412f95022a0c094812f063d17e627285f891c303b404280ee89bf218426d88e109bd021e09c80870279110621e84da808b01142208866912321b44c288910b59261643683b70745247e1db82388187218c06181110215237e1988322917b264445e899c8e1b1c3438b88788dbf21a446f86de817702ec4c28987174a2ed45cf891e8717108c537886314b625441c58a771515246605d89188feb02ec3fa463f930a261c211837f126a18fc6304857930a215a20cc987130a106227ec0bb09f91f9605d87e48a0f2614283480588462012331c9350cc5102e49a840a8c63108c1bf863115d9104649a8410903b24d440e43d988460f624dcc42307150ffe1bf842307fd0e1e2118386882f0dfc49a8423082e2f521f5c423126a0dfc1f5439586fe108c49a83948c5b108c1bf862c8c5f108c1bf862e88130dfc211893508122eba32bc37f0846195a4dbc37f084618c4573455f88460dfc2af440f88460dfc207440788460dfc20341b188460dfc0d8480d80162032405c00b101521ce05d8872868302ec1a047f981761fe228dc0bb0a351fc605d87f090bb261c42e485b930e216a20dc985083510764c28c0d083926d64c38c449367261c62349b18942128c18b49af8e2e1d3a1bbc86506ee17a42a98317094e100a027c0ed009e03ca2f6c5ed10c9155e24d8557119526b63e287c910f126ae43081a7086217ea4d4c1a304ad0bd619188a10c3e1e120d9c57f0b02218c2f1852b05ea0c5c2a681b30769269e3128938934b1af435f8316934700ec0ac888093432b3c0a88ad0838307040e28314933f21b42c1883b0e8d267614d82889337280427689fe893f270c24f89c492ab21a45de851712a923be450872d0a491716432858310ca151c2f288ef0b8908362c58c788417082c1068876933310b40cd820492bf0f0c4af49979702219c5d18ba5132b1b6c5c4899396d62dca4c8c29b0515263e5cf8ba10db62dac3b9498d89221fdc281898286f317942c083789317070c14f828493130ac412b48098f961f02005c4231012002c4a88a6c80170f64005498798761d0c61e4423944202fc511437f86fe10ac211498598221c64607498399b20fe24c0c361068525fe2b68a5a92fb00cc1a3897b817a03b2278c7090c0d136643683cd09e102e608880b888a3218423b84d90b3610dc2284259890a120c12c4305860a1e1a4bcc1a30562097a490c92110c525de41d8847074506de26e81b709ad25d627484eb10f125ce43084e508ee138246fc8df0a4d25c64308323086617ea4b7c86109ca11dc26e403f806200fc01748b78562219c15c844b125a22da4b6c3630685129623e84a492d718a43c543598f9e0d620cfc19f02e925a6430848309110c16182877e92cf072c4b2c2b10d25247e5d98bcb17ba247a4b1c44b064618443384961842e0c7a4afc06f127d25766318c7492b72b3c2dc8ad092b315b4537864092af25445454955978a0eb65ec8bee86f311f42cd41b186f206c41d6495396e62e224a8ca8102322a0a4a7cbe504ea2f9a4a6c31f10fa00dc46c494b90c614843c382e70ad125266298c62928f16f4191492f925e218a4a2c4050829076643183b50a5607622d2ca810ae62a0a28fcaa915610b96431851f0ad2) (ReplayFast.packedGroup 6 0x1f0c00284cd14c2143c2fc886081cf0cb419c80e706ba03cc43185d703a1022e0ae85c680b707ec05e8333065a0bfc46487330fd22a7435c833706720cd41b9887101e6022c027831b12da202c07480f9064204dc18f805b034a20e43c4487190c6178c516480b86ca141455347e98b0607ea31bcbab10161fa221fc80b10e1108e4058bab1289106653d89c3087d0dfe5d589c314f626cc20c893506fe108c31b8bfe841b202c10640bb9756202c05d49199016246231fcbab138629ec4d9863e8f2f2eac3cb4631938629ec318484b9756212a285cbab0a150ffe4e183fe882f2eac4e18a7b1366105a1f5c9c314f60faa1cac9c314f60e52316c9c314f618b2317c9c314f618ba32bc9c30cad26de4e18a7b136d103e4e1840e8363270c0d8453394f614ca406ca7b1019002e53d800b154a2aea248c80b0921140e4058502955b2eac5d94aa394f62a8a550ca7b15412aae5d58bb4954f237c43b82ad05192a7e31282ce953b07ec54dc73d102e272a282c155022603ca233c5530f961ccc3238504864b0dec3e141fb90da07ec199832d066e0cd41b9885d017a0ecc1f7888b02660bfc39583cd108a23243c387890a5614a429181a505ee218c4d8817506ce0c54433832508ce0c5c1198a5790c217942fc89818a6213722d5c5370a521dfa1d3c8670e4210dc34741fb86660cb419b833506e616ac0fd898110cd0e8e43683a707920e8a4c0c86d10ba02f452b83b307de222c09982ff0e560f3442288c90a4a1e2429481a502ea0c54192831708d2129443041fb86720cd41998337065a260420f88630aa60dcc2f183b5008a0ac439581fa953314843c989028b570ccc196833706720cd41b98a9910ce107c4c088630aa61cfc15885e3076a01140fd45a98b5216aa0fdc52b10da02f41d983ef05fe21143ca81fa816702cc3b14a998e7e269a47dc861093a1c8447d8970881329ec5d589c307d61e5c4ee8408931b202c3fc898c952f17942014a9595b62aa43484a938f9a15243dc4a918fa603ba547c81700de21a2544c14910ed1a5e34b83f087fb1cf438542f18f961ccc3dc405180e601444f142b7856e0ff2177c2ef05e208e2543c733101127765bf86a31701202e6608845198519be53d8aa31015133e56589dc823b21b439e874a8237046c08e82608997132c46a84ce86fb127443041f986fa07e4483866e950b05440a6831e94ff12744304a7d879a211450945598ab2037c4314a7b952e2a642c2c58510c9295e52b885c8d572e543558b96918b21b4462839a94f3270463346fd8aa61bf253ac7910eb929ce354866294e31e643ce4a6b889e090a534c3b3027d299e433836703961d32532c719051927164e1886113da266c2074407880e270e4e1835b1389298e4748b8c94c31934327831694bf1f2c3ae48c5918a0e8252ec52b0fc60c1252cc2cd10b9295e2c28864828f10b40a3820a839301a40e44a5587ca2892203c4070362266c4f74a538fa6199a481c78512061e1a50ac0bf017a1d5a143c295050d237e1498a148e0f09bc38388de8b630fc456c8aea8a7f16c429f4a5192aa141a527c52b0f150fc64d983f08cc726cc33144019366100240dc9b310350e364d9838c87d726cc1f5439593660e52204c9b30811237e46f831e832f065c0ba4a4d854621a2525c73d0fc21f02438cc5f0826319c43889190b1631e2424c05504ad017e12f805f04ad1fa65b98b8f0c76207c5da8849179221345ee855f17e6217c4fd87e9123118ee5c7863a94931ac45e8451f95ba27742d7851e948f0f0c09c48e58772206409c42e585ca23944a146a7972a1a9c5cb490f875e1db23c0c77f121e1e024a2c9b318be199456c8aeb07e22dcc5c48b9f17662f145ec8bef0a0e104c63388710d221aa433187730f2e1e643ce8c5518c631ec3f883410922251428186e50fca291663a858a92c32e545cb81af12c10c1e183886894870014191430793aa0c1a520c8a10c421e22231c47508c528fe5ca858f172d14262948508947b0dcc19687be94770dac43349b395f2057457b438793660e1c4548a76870f0e1c54748a995022a0c53788a914d90dce1b98a398fc2219a51bc4a31195248e1f28922946b178c4324a338bc61732518c1f7064528be1dc8817047928b64328a2b8aa61732254c4a709520c5a514c117022621da513c4690e1d28961588a109447296c3308a8b151a25445368640942306ec508483f907e1d22510c845079a1dfa094c0b7025203ca507c863087a283a50fc477056222dc50ec64710cd286e2f2849d09b922b62f2849d115917461bd85e5093a17422cccbef17e21ac45e887988b2f16642cb4045808a2182509c52b0fc61dfa2cbc8610a46165c5094a1990c2178427484e0942f01bc09c4439887210dc3a64a15853a21da509c5f909c1284614b828c941f218c2f783b492d311ac27284cc912b31d428d412190c21c844b4411d823a04842274241959e0534568423f90d208fc44a8240941b0ee409c48f98bca100a42ec86d07660e72409c813157a2b2213cc4c904f2131a42dc19d0562095a394c86d0e3e23e4394449f90c227b424f81b0883b107442e440b883a216a1f8c3f108150f661ec8a8e93670e1c548485d93662172209c9b318b11046208893508262df2505c41116f123a62088b768837302420d43738fc6)))) (q (q (ReplayFast.packedGroup 6 0x251624284e092872e7c5568bc4842f2e5410b8b9689f3205c27c49418c2a297a49ac35710ed246e43381990412080a111ca81150604bc195822291a72acc46949198b0a243e43288f58bc628aa471c9c1195e21c246dc3f115662bac469cabd13be2b1454a48cb97a22f2c44648c995d60fc2456c19d04ad22564ec886113da266c316488d97ba21543de855f13f6217c4e0887198ce31e4418c7f11319209e5ee850710aa1ef44fd841d087d202e09983930fef0c543f4c19d02e91f3e395880887530f241d483a08f8f017c216477f82b6243a3b1c3c900bd1d7e42f89c1123624623a4c4270cd5166639587e1101109fe30a881704fd0dd6637879518e102865e38bd90b3202845f7415782ae03ba165c4a9062e10dc1ba42a785960c520afc15f054e243a391c64f091d0e561ca84090f2e1b3636d8b6a8d970a8443b46c78ee61e5a362c609137d18fe02289208c7b210c43189f514250a1e1568286805f011401744a588e61292240c8610e42120c26e442f8c7e140c27e86e486d3160c456433987aa10ba196c58106590cde4768368809f013c19b833910ca1af435f88610bca0dec2e6442f86d20c6a19cc04f10ca205c39989ca866f160c432404f809e219424e8860809f013c432432d8902289a027c42f009e154c2f185cc809f0cd419983ef009e18f4196833706720dcc431896d0e5621141ea8369050627a4337c2b90635173e0ae85ce8c7b0cd419b8867009e0ac414144fb888e11ac27d44d5893a2182217c4d510c6013c19a886d10ca154c2c2833306e60e6c2178335066e0ac4141442f90ce1cac47b8a7d085e0ed217dc60d05f518ee28d898c89ab1354432849d10c1135619a83330b0a013c432832d066e0ce44b6872b06ce219c1b9839b11ee21141b483d510c2135418d46058e22185433441678e4a1c74280404f90ca059c02785e31459013e0b3804f102e1cac1b9886306ce219c3028839009d181640786bf0d7a0dec2b94597929e0c7c2cacbe504de2f9a2b9c7cb0c8e1f0a186c1310775013e432804f10c60cd419983ef061a1cac0b383730aa621142958a3503b2250c31e83051282166a238cb8110ce2dd45c4898e877f1c8c3a4404f82ce0d6c0278a3510ca154c201404f90c2219402785e502ce17321b4c1a70356164a18dc96f12e1013e4308a6f093e2234550886512a20f643378aa3156e204c19a833306b60fbc55e8ac90a3e206c24f89ed06e61cac186836710ce21141ea87b5066e15242f28a5b0c8214cc5598ac5009e1a4c50f8421116d013e027835b02ce0cd419983ef06d20dcc395830d06ce219c42283d50a920cb42f288c30bee11a43da83bf17f6296c55e8bd113361eb44a88c5f195e162c625833913b218b456d8af10802104423886d30d961b4436683d7142a17e418d4471977611c22b7c32b10f911c65bf8ae30b962bac2ea83f11552282c4db8b8d0cc6207c5ba850b0c762e244268aab0616157c5e48aad10be2f745e287bd17b227ec5f789c10a0e319c6298c7918c622544c6446997ca2f9c4a789c70b0d0f560c581a90b250efe39583bf06f60e9e23484a486d31ed41b38867061a1cac1b989f7108e18a41ea8721074e03e43c482bf06d2111418b81df08e222820b3c16710c913e630a84f887af184c53a43bf8c1a189430241678b06059a17ec691025e14ca111c56f0ae60c8a0b3c58506660cd40b383b90739059e43282fd10c6154c19a8333077e1cac2c2839b02ce211447b8a13085e23320b3c2fd10c60cd41998223077e1cac2c2839b048a21145098a5d034a1bbc17b83d702ce1b1c362442f8c4a10ba17ec865066a0ccc1b38223077e219c2c2839b108a1cac1b98595048a219c2bf85b305fa10cc43045958b26218447b835b08ee10860d581a90bf2138446d896e85fb069c2bf824506b610842cb82fc877f16141cd83cd10d90dfe5678a8515a1088e43283350b0a0ccc1cd837f08d6088c1df872b10c60dcc2a985948d3317e44d584310b57238c270459590c6211447b8a5d13e50efe2c28333066a0efa217c43b13d5088e19a833306fe11ac111835b065a0cdc19c837312da0d9c43388650e5616141cd857f108a16cc2c9859502de10ba2caca9f13d510be217842186f6108418b459391421e24292861f0a1f148c19143bf90da0f341cd43bb81621d8a1bfc58506660cd43888615064213e219dc5230a490c8647a886c8637234c266842b01d907ee1ca879683a316ac18b404f809e219207cc8670886236c34c40e9886e232a073c79d06fe028628b8bba811b16542c9877e8117317c6318a4480b71fdc281404f809e1274430404f809e17540fd857d15361afc35e837b0b8d013e0fd8373153a1afc35e837b0fd2013c3e885d703a2218c39e8367143a1f0a027c1fb153a1af435f837b0fd2022c05e832d067203cc02783bf07660eec02d83730e7a0d941b38a290c06219c19d8831104e191c3e187cf0f8e02342e3405b9466218a027c04f03f62a7435e86bf06f61fa404580bd01ce0cb419c80ed08561c441998337066a016c30a87cb0cd2124c530886706520ac41658283004e016418a408d8ba621e2027c1fb153a1af435f837b0fd2022c05e832d067203b4027890b06660dcc04683b30e7a1c2a046c42b0e220bfc04689e102721ccc30a87cb11920c7c03880a10ebe) (q (ReplayFast.packedGroup 6 0x183215fc473057e114a3f9c04f13f1115e43682c7079a115a316c4a10c5a1fca17acbdd014221543de82f48fe716bc539460f8222192a122c8630fe6183c47a8245009e21942bf85530e56187247ac86311ea2192161c8630a5607642cd82c30b452bfe0e387e895fb219c5bf86950d8d0b0e13882c292f724f41f4c9a107d11e1e14f892c8c1f013c4fc43078c1e0c1a36fc86717021b6c55d461d94c21872307c60f0dbd0c160ac897a85871e1c18282c306452bee5c4894285ff0d1c05e83c305fd10364eb800306fd0fe620683f895f31c840db427f907209fc2c94af188fa135a318c18b0c61106e5f7841a95d3028420d44f792b613da556c8630bd22ab2569ca0b1719211e01b80f0906f2b4c51f42a78b5a0a9a2a8c8630bc6154421a83b48b4b28fc23485a485fb20dc42384968447312c5e88bdd10aa157c574822313f6256c120846917e5088e6258c5f1702088c5748b8913f62dd45f98a73129e165417e48279702219c5ba866317122dac36d8a448c1b29f405088268b5318344df45918aee16a42c84aeb87de21142958780913b27ec20e889c882b0ee440b839c880b14ac18243d5907206b42f283d506350cde2028414835b0cdc0d649298abe1ef457545a5957a312c51e8ab10a3e2b1440e85a5106a100428588e9109a2e342af8ba312522ba2573c3b915e9231e19088c7092d2b86463839c85f71cd417d4aab83621902551cb8d13e72e8c53d45a591a627cc56c8533000a1692550c3cd07352a5e430843d0bde04823f2c33513f10c7662a8c6318f61fc41a0840d07f2270c3f28c7518ee0c74625879e951b2dac331488d94fa2232544cbdf17e5210642083be8cc719f452287c70d2a2e043b944a195522af43314147828e0514105432d89420cb240dcacf15a2054c54443e987d22a02324c2b1050512961ad8585152d10862108860893705cc0b584a486d3175c1b440e98c92126c0744411903610421c6c38d0821207640d881c89230e3440e440d89221032202c4910809212e555884a94fb2aac5e54a7b95562f221ecc3d915450e1e1c38aa288032bc42004a3d951a2a82298c53110c1286e57088648eff29ec432473194fa219221dc55d087513e627c886887530ea4436439f873e21b2383c70710c909fe13f886885f71adc17d46e594362182167c16f059d0d5e372886482c30f740b041f986ae1dfa0f4c1e903f114a63e98a3c89eb15fc398852909e9011e0228046814302844aa49218a6e2b9a21dc8630876178c490489d978a2f7c5f9879b11391fde49b87f695ef14a44e74af58266019c09c45fb908617ea579c0bf15d9243614d890c93cf27a42e549cf8906273a0cac3b3073905d60ca817490a3036442848fb90c2179447d47158e2a279a4dbc0db01b20c52331c9b70cc52bbe2ec85d30a0120c663c8caf1061190e22388a10c860c8a34cc0bf027118c643081a70d310fc631883f095db1f2c30a875693670e543cb82411365240e1d9863d85aa0e720dbc8610906210c4b784dd036e228448187890a4618842fc45fb929618f22d5c8610bf216ac2fd493f876624fa575c9fb15d3317c625858b0ebd2b9e53086c5062d17ce2f983be95cb14cc3324aad886a1592281c7f10a05190e31086138c26190a494caab125227ea511c3ad08350e2e1c58aa09197288c55047c797422ab22fec7cb0ab6157453085fc8dcb12742f287068c570a5c14544cd8bf218ac26646ab83461f1a238c43109c1088e4cb8aab10ce2f4446580bb155a1aac10b822308e1140e1a087e509221b94206850307f1177e2ef85ca875724dc4b2416186a60eac15081610ed92b8625488f895bf045402b49398ab60dec530893895af14dc37b44b18c8e073c2584ad5908a20e44624ad386622582265c97509951aa63548662959b236407a80bf0ead2b1e43e80ea9587276452d886113da266c20c48718f22187c3c442f593f6141c20e841310be21c20d6c1ad034e06ac17a41578226055a560c41318cd2afe24e88608447198c11186a980fe1aa226fc43309bd28d64318a6f12a218ba351ca5b10c629bc4a88a3486172ab4351830a95772e245224ab993d22a92557c647039e25944334aa586b6100a51dc3730e661bdc40485530c8e28ea2fec5fd0f812a7e32789ea953b21b41e683ee953700dc07a489995de1002095c12b1132165a258c4b105052a56637879518e11c1e2bb85d50b9509d613a87068a630c6c2fc85308eff0f7414e877e95170dec53ec9eb0bca1732534c0bd14d129ee2f189eb0b9928ee51d886294bb2a2c55049118f7624443db45a58b4a275a0d0c1c103410e7e1db839e87d30fa4541419f833e0c52522cb9f15590f3e1e788a0946b19042994a33839e2592515c13102660c52405c13110151d8e43e87631451289e01e803b0cd104ae5f28be70b2e09cc136812a8b33191c2cc49f78b06173244ec9fb17de27da09dc13b113a04f250fc7d30c2d28762998ab293f321941b9872b0f961f3c3df864d0c9e0dec4f583a710c127de283843e93eb17a44fc407f8a661a42015c07f05aa24dc01582828957178c2a985cd0afe160429b84aa93e7234c56c8533134204ba4efcbe517ce253c38343fd87fa21b2210c4770841271e3f289c38dca140a4d9c9a112c1263e0f68b6a931b26b43df497196ea2e22383c7090e0d) (ReplayFast.packedGroup 6 0x86e35088d083e7191c0f5c7cb0e560c92093c745134d03fe39389170e3d013e436872d0e1500ae432804f005621b448588f481db2dfc433883510562e545cb86a7171a1a9447489d7006b2b64200402b848a07cc1b58c5f06be00ac1f28c8115c60f7402780ff17f6296c4dc8387001607ac5548ab510262af4564812710ca254410d85530ab6157453789a5088a29dc6578bd114ba147c44c841101da2af452d89b9070e07ac5548ab5159209144a8886500560f9410d855314de29dc52e851f0016204c57188990822013c2ad855d088a2f444d28caf01fe0be41bd81f306d6317c4478c8117f6073c3238b81006a2dac4748b8d103e088c4f681b084471a8c46988c9132e212c2c58223112e276443089ed08e6266c413877314fa26cc17a422387660c9c06f81cf10160b543b78aff108a0c54186852d06f22182076cc4b0b1603b452d89b9070e2ad4564895114de29dc52e851f0016204c44c841105620dac62f835f111e2fec0e7849f0db61a8c34888d31192282c41986471702246c5c68ba3109622344138a73159e26840a9881b06fe051c43e803900ae02ac23940ed96d6191c4748b81171a207c07686a313da06c2076cb810d22234c4648b73132e2e2442580ed111904962dc8a43150903b60928662806b091401580ff03d6013c0f982b10436037c43282f906f6191c05e83b3111e073c1aa891b1346226c32f865d0aaa057407685db006a0c7c40589e0843700ac1f2804f01fe0be41b988650c9e06844f58171143621820f9c0ff0c8e219a0f5c35710c106861bd8ad682db068418a412594e6291410d881a81ff0dcc01583350f9d02ee3c488ed0f09013e3f2802b90ca00ac05d804f0fe61aec35b837b0c9e14dc29440e390862bda027c0bb009e00ac3e9837310ca1f044fc873f0d760dec3dd40db91d22a8a05dc04f005624a4432824517a227e40b681f301760dcc4328929009e27e40b6824512a200ac5e8836b06e207cc1aa86f709620be45718b6b14b626e41c38aaf13b2101c3308a5d156e2af4564851f17f60d6c32789eb0c8e2e046578353113e073c640886115861794469840111d22e3438385cb11922aa40ae8b73132e0ba43f483a310ba222c099831501b6009c07a80ff145229bc1488bbb07d502ee4a88a5b039e0dcc3e9836b0e5625944ec84070cc2297455e89b9070e2adc564851f0016204c158828d0e32049453f8bfb0b16312c62f837101c6320443089ed158627144cd88d30802104405d85e50aee175423686ff1146209427383d7044502ee55481eb16d61bdc323861511d232bc5c08b8d103e02ec55e869114b6101c3308a5d11a62fec34b8241103616941488bba81772dcc31b899717122eec42586d10da602ec52f88ff0caa25a445042238a2a0c8a0f9c04f00561f4c1b987c10e5505b6433864702d907463c982e10c2d05b6027837300561f4c3e0872a80570dcc43287f300561adc02786bb06f6091437886ef0e5607cc1b581d102da18720f9c04f06e61cac58388668057219453f802b15521c1c2f2886080572af4122837310ca24a40278c810fe628cc2c8836b06be0dc45848b0b0f9e0a4c5b5858b14fe0be432789eb15c62fec6578223157a09144a88a5b14662764203866114ba2ac4562837310ca24a40278c810fe616441b5835f06e22c2458587cf05262dac4dc8387156e2b2428f8bd10e562e0430a87cb039e29fc25882f90c9e27ac571889911d2002c409881d171a207c5fd82b1051a1c4465786d10da6145c148822b0532285440d85cf15b21a8c464869116e6265c539884b0cc61dcc4268a7d17ba22545f989fb083a10fc28380a10f2e2e5410b865503e6131c3b1825d02ba03cc02a80db01b200ac3fb42239776254452d89d9080e198452e89b9070e2adc564851f113223a40058813103a2e045c6881f0a160dac5e88ac3138a234c4648b73132e29ec1f58a6f0b9e02f41114637971a207c2858b73171202ec4408637172a2e5c19886b50b0d0fae53d89d9080e198452e89b9070e2adc564851f113223a40058813103a2e3440f850b17ba21545c48861133627b423983eb0cc61dcc4ad82410f7a26cc234889c8b4b296c203866114ba2af446989b9070e002c55b881315921a4434b83f112b624f42d28a6e91032e3440f850b16e618dc5c4894f12c202ea149cbfb0562073c1468a7f0e222e044a88a5b13b2101c3308a5d13720e1c55b8ac90a3e002c40981f9144a1b6c32f82931776273440d8aa915622b1456c8401082220d42858ae31192282c5c68ba314f6254452d89d9080e198452e8ab1158a2b6457188c903da32bc4308ac30bca1a4446f8a731102209c44a4b0b809e24a43f983730dee2192584c04f0e560dcc5834591809e1cac1b98b0710cd14560c585150b212c1e3e586470f812c0e39581ac91bf05740aa85cb11be16141d444c9884e139c26445cf820e03fc2f185530b9e03ca519c04f06e62c0c51987ce960b12743834b03809e166443346f78d7e1af41bd86f695f72f645ba8afa9603120c2d04af990c2179418d406580ca0c7a494c86510da1fcc48588f590da160c41c811c912b312c5e88bdd10aa24a237bc8010ded007e00e801b003e2532306cba3109516be57c886088e7276443089ed112a266c20bca730b5e1282073c41701cd0fae20483eb0f8e))) (q (ReplayFast.packedGroup 6 0x28820b6c17b02d90c6e3c8879306351136219844c8f07179424182c08a43148c3c9872b0f0505de4318521155905d60bb817487af219c216836b07ae228a47ec7d30f9a176a0a0c13d02820ee457948f9839e1f3a370c9ad0dc123de434806f076e1e8a479ca6100b120f64338b8112c220d238dc86109d61c6c26e46318bd218c22f5c90510c10efe41e85eb0fbe0efa1f8c95107e123b63f18a988eaf219c0dd875691d7032401683148da721a422786d291bf154c3f187b681d31574074447f8d8611fa084c863022a0422268c18909a123660bf8afe91ab0ac44c2466f856219bc43348d385620a32468c425140d065e0bc8196918f154c14988628ebb18640c4875c9183109c21583230ade2b32458c3730fc222d229ec8650a9214f2457c8fd0cd5229e1a6811101e10e8e53783d907462adc2678ab30b8a1a8a3c6c2630f1a113a05ac0b5002e28ac1d989e0914b2184390822a911f178c4f842718b4609c42cd46c58e7e1b12087c3a30a86232a086c863021a223c08748718fc221c2246c46f13a50b96431848d08f6210c29582e503b20c8c45086210f1514ee43686bd0a751136350844c8c93072c324438387720e0c3a547698ed2317a451c999063d227e22588a10a461e2a44ec5070a2e2fba2bcc86d0e6615e217dc65105f522564368ae10741208e296859a8fdb15642a988d9110e218a3c0c845079a1e0213cc3f304f228c23a7c71110461f542ec874e80131fb4004488d90da0b5c1f28a9c8187011421e80c280131c9400447898f1219c2445c15912bd17fe436846f0bfd06560ca886c87b30f6454083871372296c4538a82855321a438982a8812b0d6c04a422d845e08b2183c8690e220c1a255c4ab10c917462c185d085970dec16541af835e219a1f5c3eb10c91e16481886c8e5f0d6c4f3471782d61e121fbc3f710d118de09986368cbb1cbc32e46af83961aba316c72f0c590d6638b835884130824433422b84562182149c1bd0525088e1118866892f125c4364881918e21b242bc49710d90c76550886c81170c7404546c58d6e1b1233fc1cf0cfd0f6e15c83da90ab255c4324841839a2492092c5bd0249049e35e81268be317c4420432d8d760cb2122c2451195211e03686d290570094010812e808f011c085482790d2060c131823e8ae71f842b941f38fc207ca02cc7330c010136102804d0e99014e02980590275209645083230c4223aa23ac46508e920662c283b90ffa0e723d1c7a310d1171e2e3886c9017208441188788fef0dcc3df4757885a1a6210bc21710d91a664338203111e081207fc0ff10d908b630c822d0d321d5a3f9c8650bd2123c516463b98ea32b431d47e98e76248a3f2c2cd11e51156434806f04720bfe39986fe858b1a8422a4187858a0c7c18c818705fd0f8e30c8a14856b0f8c15a828c8f7706ac0d387e3148115f62be88190e951eae434818910f51e8e0bd82388f3f21941bd858306b623e2084c04102111e5e4fb88648edb0f7c3b6478d950a02dc09b42ed8896191c3a482ec8f13235433647858c9e0dec51b476b8646163c3a4476190d20edc11c4741960a2192075c159017a0c1445280ea8ddf1bbc3dd43f780da099c11e43f587ee21b21e1c3c307e90fde1fb8913133d188e311886c8cff069433f874c8e3f10b40a3806d02751c1e2a4893a8dff0ee41db874a8b4f219c15c85a7111e080a300c7cb0c0114663a087e30a3118b630589be89ef18b427b8a7289fb1e7c27e46f797e2141a031c06d00c604ea378c847063d140e0ac8a1682ab055409f408b98be3154631808b18f6140a377c9150f7106e60bd81b90fd11b4e43488af0475018e434807d115e018a1d1c80510c629bc53b83a28a3f2ac4565851e80c701f4031823a8d6b073c141405580aa0a0a165c5b305951ace158805f8346017a357c1cf05e10b1e43683b3058e0e72353c5e512611a963b58c5e8d2f045401b8acc8d1f1a84500459180ce16422aac7110aa9197e5b58afc88eb11d4387465d8c4a22c231bc0690ec118762ea83c300da05744fe45cf90da160c4c345c78b061d1a2d4c8e705360a12299c8670c8e1f8429945a582b225f21acc5d9102a0d62299c8670c521c8434743f1880e201453b8a5d0c8214cc4698aa9157a0fc22cfc58510b114ee43688170a750d7e357835e8b2302f44dd42139036084c0a4453b8c461c7a26ac5490bae13544ab4529888a2482066c1ff019a1d3228ac19b06250f6e0d286870e99087603587aa84330a7c473892c842f123c38f42098412085a0afc50b1099054e1ed815e828f0824107814682932b3c568815306fe052410c821c8297239c14241478296051a10bc199040906be5228827042e06bc1bf8a7289b71cbc2d444c78a7629ba24fc71110ad11b64f589ce814703043ad409f8146027a174c4db04d60ba204fc09f026d107e388842909250fae2eb83ea87ef21b42c18a0487d726c42e343d7808207fa0c8c8e70515063618f842d0082081a0a7c1910319052e0a7814b063d0f3e09888c08747254452e435f8d6621e21a9c4f5062d0d26345868701750cd62ce88f70b3d0c963d18c6e80c304cc03042f593d6286a055c0ab00ad0ba63c6878f079d0ade1e582b685c3011426b4293869a107a0afc34902bd09163308a5d12b228f2115c5e507ed088e020820f1169) (q (ReplayFast.packedGroup 6 0x12742e985de920f101c4968a5a8adb29b42b648bb93e6200c100c9dd171107f610088bb03f9240e50e897f0cc123a634186790ce122a60e78706880f101c52e8a3d11521902055c87d01560c7a46dca6f1555232643080a7093a13b435b48c194e604bc03f48bd95ca15d43b9487b853621ea447c86113da266c32b488992a22972315c2b1037618aa425c95100fd082643381bb041120ce40b84b1139514be2eb852e903f0f344d4439f90da0f341cf470391322732380c34f0e061c041914575957a01fa29fc7930aea14fa403c865070a160c20148058aa6100a0d8c1b114ba28f44548aaa8adb173c53b8a3d125a296c55542c98cc2287452d856d059118be406862e89ff1cb427f43ff8b9e0ffa401cba514f51ffe5d28a7c8ffb2e9442547ed974629f23e3ca0b103d1ece5058b8e8f5723a440f47a391d22e3a200cadb08011dce56d88c887b30f6455a400b87b2002a1c3c38715691db61c38ab68ccb0e1c005441988321992348c4190d21198620c8ab2880f101c33046dd880e20120d8c1b10cc1184e0d382750c2505b64198868802b00540b641418dba05020dcc01503711d0644788648e2f154c24c457d8afa21b236fc81712351b1639e89ca8d7b2964436453b82e614ea2b9c72b0ae516462c8886c815f036405744638d76118a35bc98110c10e9e35f83a68d4711f42c08806816b003c05a465d8c9a1b1232cc16f0e2d1956322865c89b71adc26d462f9026236c1c645cf83622012277c73309dd164639e85ce89fb17943a044cd87b22aa40058ab5102512c62588860896b28a407744b190ca1af435f837b070a200c2f28402818b1f843e740af818a02ba20bc62f082d12662f1879688cb1ff42e6444980de0edc211c13113790e8e53087068733070c2244391802a00345158590870b1274430427b87ca259a12dc25b04f616821abc4fd13850c2e4d9886286030ac445e42e797a22552164c95110c50a8e36f830b148908a616482e70c2d089652287c713ba1dca09ac86905461eaa087c869139228aa018ca4d0f45009e4308ae310ca279c253817102e616141bb886313e2276420383a3113229bc1ec800b0eda043c55b8813082214f44658a0b103e191c4cb884b0d462acc06f87b519021ecc5c08907064e2fec1cb839107320e140e78abd08fa17941ab854709322aa40ae8869177a04c453d81350ff61ffc3618225058216845e882b10962289428b88d517ba0a345b5884d17e623fc4fd841d006206ac26686550cb2009c13188c08063145c55480df15c6219451f8903004e22243f6822900621e3209ac64710ca279c253858502e205cc1bb886313e214f44658ae313b2101c1d18899132e11f424c8bbd14f60d5c09888690a8e05742f28a6f07b2002c3b6810f156e204c2088a0b103e212c3518ab301be1ed464087af0f662e04483832717f60e5c1c88385093601c423284bf097a04d42a388630be212d443285e50dca1c6c27089290de602ec577413597a212c4512851717ba21345f989fb083a20e45b5851715522af443185850b360b042d0852d147e009c443878d00060104191810b06020c0c1b580ba806300c418a402785622f444bc825f084606740cc8315004e04d24f8c397039e25924f3c9e710ca19341bd49e78eda21824ebc36b07a11db643285850bca17322c4c86d0d860fd229cc86d0766115a1d3c589074d0f0643480690a71056e1e0815b05321db21a1c1c307ca0d0a4e7c35b08051b862e986e1079d2616227831f130a097a4cbcb81132d27365c08867103e20d436688e8932f282c5c6899693930a8c47b4245848a296c2eb886487a3219c15883d0848b09144f681b0937f20ec58049bb8e6618ca496c86314da15b44d748db8a3e226229ac7cb0c1614d2316c64d0c5922e64fa8862908f0ee41db88f49067113c423831e8aab2f945f3894f0b2e2724001892c885302fc1e343718852175c24f855514c10ade1b882b68f8711f452b43cf8ba6176443c414f8aa61f8c3e1402d8e22185445c84c905c60c8a014c02d005101ee0a7807a85b70b6c1e7414b8536052a40fc81f106627745c644418882218243fc3e510fd232e4f681b11196236c48c86a28a530cb429448ad915a0c524d9c7ef141d21fe15c887e8c83101c320495b89061c84271474992b624f4225c44b0e92258a457c1190ad51a3e34786a1084e22ba4d0c1a5017521fe39d8692826b2b3c4d0813510fd032e06580cf04bd26be53b8a5c895321842548af1062d269e14f814a93332b8c44c48db95c6236a4c3c47d10c124c64338023004a24c24c2c199147125f60e589698e7a1bf24afc8650bca172a475cac915b9212643381a3079a2124475495990ce2dfc34a8aba92af07845b548eb85b6220c475802980521d320dec867040607f41b981bc927700ac3a648f9839623e2104c2b1041124c61588756925b253c2ca89df10fa00e432580ef017e287a494c045039e068c158836b0d0a1d32492c5d9135d0fc6537886314b60fc2490c1cb11a91d2e2c1874a92370ee4547823889ff13fc43c8811101d245e3f18a4e922b00ac434490b92de241645080ba80f31f3403c42e985d221820dec1cf037a24423eec3cd0fb91d5605f875512261d62472c72d0c220f1c53a80bf11c9240e39588a10646184452f48a3908a14b41bc417b8fc2) (ReplayFast.packedGroup 6 0x101c4d784c714b523fe43382b10505132626488ff02ba28c2519c6c3093528c6038893e944b27ac0714a218b06179420185ff8aba17fa50fc9ed170211cc20441af97021dcc4a981ae843f2f642be894282ab22fc10f814502a911ee2eb854910a9103e53086ee86bf0d7c2c785bb08f6047a1d0caa90741048e55481b11562103c20c88bd0b62048c40d4a1d90da18dc3c243a195ca285a12ac2550741094e12983a08417082c34c443b90ca10ec4314983870e199236bc045019903ce0ae85d701e507be10781ee84c30514130441796d62dcc20b43c1852e0f0223cc61900e21b5c11d430988f20c2220bc417151918ee62987a9138218ea20bc983082d10264ec8aa90d8e008c2be837f0811275e4f987a1004615f41bf85b0911f276444741ef807207ba447c86113da2872204c98308110b0e4ec888e836706cc16148c18a2e275c43445959552253c2ca89d71181264e306891b0db6264a4ebc67d048211a227dc4fb06451d7e62f89d68ca71fac329877e895708043af443b887612aa50bc57508011f5e0fd879885470a8c5e243e9942e0fa2279c52b09e61492183c447060d0fa653683e910c5107e30a87d7083d16ce2c085b2919b218443188650bd2219c21e8553119918ee63c863a8f871f0c43047cd924e27ec20e87990f3a2f644da87cc943b266c20447cd98aa27042c587cc87d311cc1f48a72942f24f45394a0f98aa2702435c58b18f11f36209886a8a871f342a187be83f72dfc0fd88669417145c4da43d383860f4a045c86f011525ee55e8ac50b6225ec45e49078dba241a503c93705620a2a502c47d0d6d18ee4de863a9403195c18f42a3854623ba4fec05b07f127e64de8c53107e27044e545f58afa277c3af45e18bc217d24fbcc810fe118f663c851a87630ec431e49e78a36279a4facc4b1291279e38789e693af29e42c589d6923b2b4c5b983251712157c522885f0f4a24724e4c83f136a2722418c9fb15821074437883093af217c4eb49c995822722435c87310d526be4a889ae93e31b841fc49e78dc20cda471c85317b2157c49888e293bb2f640c2894287ff25441ff48e390be27ec471475f909a249c2af875e93af20fc4e4cc7913920cda48ec83f13f6247419b49cb98f20fe44e4c7f10dc1247648e86e093872dfc4338695106921ae1fc8c790fe2016a209c41310d527062098c68937b2704435493197be2fd2429cbdd10a5204e5ee8bf48ccb1994409400b8016204a406c80d102521ce65688728ff332b43fc405b995a016a41fccaf10e51c3e65787f88dc332bc02d454d80e21c3a0b3c16710c114de39586e08a1314dc28440178a9a219200ac017002913462688868889b113443345e78bce20fa220c44110c1195632a886889f313e443446579262219a29fc65710c1144e289853e8bbf177c43247178e2e219220cc6610831056e1a5815a8a7705bc29d496192c2141a330c4070cc11a6e2f2849d0d350ffe1ff8a5c93671f8c2a987be92b31cac3e287d90f812446285884e83df0d540f748ef96d623ba34dc43309ce256a165c62505950f1630f869b078915362a685ec81b72dac4338b7f0d2a036a477cb7312b11aa655e86a8905b14ac47744fd89fa218229fc5230a7d1fb641689ac8f4b2f443d2429d853a0f7414647bd8e6a15ea3d2c7bd04022f72192cbd110a621345ee8517177620ca100c7ed04021ffa174c3250f4a21e20b3c16705d11fae2a987eb1221141e5bf886715a6141a498c199126126a62f284a893230ac44c8499f926e065c18a499795222b32151cb7517120a8a0fdc69503f5037e06f85cc8cfb2b442dc8ace8047009401188be830b06140c58a3e8afb006c00e88be8a0f1a544f944d990da20e42be443f96d62a3433e87fe85cf197c3cc40a18142141a106c869177a145c53841df995e21a41738507082610fc26c820c836b077c0da86668ebf27ec657875e8d1b00043cf436386c60b5c1a146858d0a1a343e0466d83be19b21a1c0dd068526064eb88668ac301142968561021522261128bc485a729dc44441b9802e0b4c0dc47e583960f943f245ff8ab617fa4bfc64705e125b652287fe92c32b4c3d0483396e620ca48fca1d15c923662f288609153072c454489f85a6236243dc93712c920ce3d988ba8afb21b4396857c90070edc0b644418bd21102027c72d1066013a32bc56d0cad1dc630184b1101d195e536886313da27644cd86570ee10eb62838bd107591e864f9899510051d1655488bc83df06240f746a18d622f445ec465580de247a324c55b0f71015e08a804100ad142618b837b0a11110e1f28648863721ec43442f98a461e843c542f396ea19f207cc8670c4a195417982f906361f843e580f90d42110a07cc8670fc2195417c88390e8a18944308865113e03e2221c66d0885227e4308477035606a41c28a5681f3219c44f80f88cdb06d4336449984e223ba18dc655096221a424c886707ca070c14b828d0572070c43280dd0635195632a8866863721842f283850e8a18941f2831b069a1f8405d82d712d9126643288630aa61262481c8e7131513e638884f88a5f14bc432477190c227b43b88902913703741a6889a8f4b31bc3d28c7086870d341a140a197a2028202fc3cd00bd2556436846f07e922fe4b088be925b21b4360899e9237183410087fc8bbf))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac34787250ce62412091caa910c2266c434837114b627b44ec869108321dcc36e83870a7e133c2008b6b16e61ecc5dd8983103a1eac285832517a2179439587cb0b16317c43183e90fc6154c2958a8d17f60c2c49785690f4a2f145c089fb17b2107442f812319021af462582290b0e22e2091cbbb106621a462f81851392312c2c38ad51295042e014886910ca010c43040cd8fca312a021c10b0c9e14a2014caa90a7e21842808c5f10ca06cc4a88029039623e464085990fc629bc0218517157a212c5fd8ae317a22dac5c089d90dba2aa41c384cf05860e845318983103a1eac572858b0199042e3e5842480872aa4432850110c206cc01488f90fc629bc55e884b039e072c5fd8599190207344a88497076e14fc28b8255049e010c19083b705d60ec450e806904fa090a021cc4b15c62dac5c089d90dba2aa41c384cf05860e845318983103a1eac572874516e6264c24f402990ca140443081b312a2125c5b589d90dba2aa44c183870a7e133c40e849d0e561f2c2c58c5f008632042cc8b8117f60a440148bd10562145c1e5828d157a2b8c14c8ac511321eac531810b1702276436e8aa9070e14fc267889914c6260c40e87ab158a145c5e8895110c2266c4f6858b18be05742eb8a5b138a048c34884ab1326312c48e893f046a2ef2085c95f0b0215fc53087c10fc629bc161884b019b1d140d78b7313261e94100891d13922ef45ec8371178e296c50f402996d62194021859917022aa429f89d90dba0e1c267850110c206cc4a8872b0dfa29bc16183a114c6260c40e87ab15ca2fec6408321092e0edc3e58c5f0562145c129824f05062af4571884b035e1d145b98993040203343e0849f06e6312c3a6802905d601141d8865900d214a411d40cd957a21842f2849d0b162dac326864f13d614a42e58bbd0bae2f1452d8a89143e2902021c8650a0221840d98497108a0c841db8b6b13b21b745548983070e14fc267881d0bca12742c58c5f01ba1f940ad832f189614745e882b10752145c1e588d5157a2b145fd829114522b8c44c87ab019a2b8c5e888610bca12742c58c5f16d62aa402280430cb225cc501832702161934545410b880a2ef4285884d0abe217c2b7810a819b17d42028bbd0a1621342af885f0ade276436e8aa9070e14fc2678899158a235415887e518960d9c422872b021610844b780cd07b6284a2fac64d0c9e1ed4398456f8fc61f845378b811096298c2fa410b8e56042c347859282172dac5548b810216298c537884b0be910163e583710c0a10ac078410b8e561f2c2958a13080a276c0d2818b0ed61a62066c0dd108a1cac3e588b514ce03340d285210f0202ec2968791021615bc3b5451d90ca218428083b70366125c4228861093a17942d782b10506094c430848306ce179424e872b0e9a00a402282e1140619642f589730dda1bcc19384e7114218b428e48b99702162c62f89d7035e249c4ea45af8e561f842d741b3892e211419085e50e561f2c43187e30aa614ac50988f90aca22e40d2804505621d3419981b30f8112ae5628aa90e8a01fc25544258c0a109429449d593f62f1453c8bd918f226d452189e686e313d41b844179552276420b450196d6276436e8aa913060e1c43289d512d2218c53789af0a3e207455889510b322e04640804f10d22ef462f851710c227b4161899b06d20fc457283a114b62dcc41987ab14c628d448d884f17f614045e8892713f6107457181af14a22b04045879d0f32251e55e8a1e8a03219443085e50b060e141ac872b077e120c38d85dd0a2a14042ad855d08de13fc3ec894693ab20e43958865124221844ea86470fc21a3c392859293ab162c62f88650e2e218c3f28c4b009e2ef45b589d90dba2aa44c1838710c20da452d84070a3e2074558895114de19041d087ab0a1621a428b899b13da0fc4419884f12c62f44493840b10be28d45728abd17f627ec57189cf94f231e452649638bca160c1c283590e560efc24184430e36273c2ef85010f62251e05d86f3036d16e62dc894686771e4c19d47a7949e218a24cc72d0d1e12642c985230f4e258a27cc869096213e213fc8690e5a12c413f491d9702219c5e88773035e275c5b987a5146d17d65e8858b18be1dcc0d78b730f4a28f20c2c91d030a2eec4348bd1123a20cc2fa467190d21c4430a87cb120219c4223830f13aa181a468c7110e6a1cdc18b875f94c2234224fcb6b035e0804427855f0ebe27ec5448bc5178e2ef450f849f14b5293e08a8041021506d60d381b50b5529365de858b18be06bc5288c5312ba146c1a0833706ae1e7450f87988a7f21844cd89ed13b22ac41ff853e92f7296c3308aa912f60fc2521cc5312b929063cd89c8947b27ec5288a791473314c63c895d13cd28de5e28bd9139111ae2358606939327ec427841d10be27224aecc5f0b1625722d9c57f0b65289624e895e9177219424e847a90970b0c42547a38f4622ea504c3a715150f06434818907811c9624e87248f2f139c16244df89ce137a392c5e508410b1621982c48bcf1f8439285e689572dcc4c981af095514a632e8a250a5114562f2879680fb21b41cf83d11455017624e85830bca151c30e815100ba01f44df8a0887a3219c1b58043039a0f4218cc3190a2a0c7a518c8650b8a21d42c185e5110a192a263c9d90dba) (ReplayFast.packedGroup 6 0x1f2c39583e510ca038c4ec86dd1552260c5b5802915c612441c38a6f135e147c44c87ab15622544432849d08f6296c32088bd16e61ecc48d8abd00fe2b142f2802d079a25e413182b10346017c1b582db17a20edc1e881af143e08043d28bc715d22f640cd81cf0c9a01344f58a8b063e230c1938087045e067a0cdc8650bca0f3415881a304ae12141f2872b0f961f0406f83e51902145c1db845718962a545fd803481c7157432787b881bf1df422e402d80520f94016859910cd00b6395802c81a71e6c44e402d805a21844328583070a17741ac83b70f96179424188750a2a0efc353895f137e038c2ae846f091a18b44088a8b08fe11d42a684bf097a04ec49f88e50646000c1c08a850cce098c23c402d90c22aa401487cb07ca219401689b310c6276436e8a6f135e2ac455e8ac516d616645c08ae3070e147c44c8a63130612443d589510b16317c640849d008611ec5fd8bbd14b6142c4eb864100aa01fc0d78bc503fa27ec20e885f107e0fe437087f118f22b0450f879b141500b601483e5030a218c430802910ca034c2c183e5030a17944df84530052219428a855d0ab611bc2c185e501be0dac241883b10461e9c24e895f10ea0b6c1f283b70f961c6c1df877d0c5a2bbc0d0854d027624fc09c8a850eaa066c01640d381a621820c2c8650aa61804487857b153d034e014886507ca034c2a985570af61dfa069c02910ca179424e83e50f96034c3e087b90aba0614342867911ba1f9c4ad878909d6182c30889eb0bf208d42e54185805221943e583e501a61ee42ae8bfb030a14a45de418580522b8c432849d08f6296c4a88a6f07ca32040c242358f0620bc1e741fd8a2e2a220c2cabd155227642038ab1158a2dac320807f035e2f1450f879b030a14e46254185830a31bc3ca8c70830b2dac2038ab10c8222f45b986dd070e147c44c87b3157a2b1403f81af04022f14498898309221eac48d89fb0a2e00d2069c865093a11ec52d85e50c8e19343278bfb0e6227ac54587af0bbe172c2f885d9157a2aa44ec840715622b145b5802915c62544537864100fe06bc432832d177a2f1436e83870a3e226445e8b730f6608042f2849d09060f946408a1f0e361e6c174893113f6034429c8c4a81a31b744c18491070e101c28f88990f562ac432088bd16e61ecc48d8517006901a61968a8a80ab145c4274035909e26d42af89f8805b218424185e50c160dec1938a33126e11e425784d301a2169a014c02910ca01a4069806910d21c4430a87cb005221940c28861093a00b403488650052061401a402d879a14e4158872b0346225402f897904ae0ee41d7894105c6015448086050f120c3c0168323097a13c2069c8670e5621a430a871106da1a7434f87cb0926034c446859881a721a41ac84f90b06205c25687710bba121a02ac1cf051a0154069807505520aac03b403590d20cb446888610906179424e87110c2a1f2c163889503fa0ee4326864f14c200d44a08aed05c60af40da8447060e0c8c236860706061bac25984dc83fb21a430a87cb058e22541dc82e30ce225020c2c04f10d101a60c280690b32219a034c18510ca00a444087330f9601a432389bb160e1a14324855d0d1619e43c4860b048501a643280291102061438b886314761ccc1db87cb10c2127443a81fd0052220443281850e2e218c2c188610bca037c24e82db14760edc3e5883b090626fc41187a70496073c49b86af064e01a41bd813b0c1608d4092424b90ca00a444081850b0621842f284530e661f2c125802911021c5c43188610c9a22043ee83d111fe220c193879e84971df43e041fd879a1f7415883d103461acc42488830d6a0c9c03487c105e20dec04389850c1601043c4822103f9090e4d48860846b19b427384e0830b00a416b87dc806b21a437d846a805308d45dd802910ce1a545bf8b6b13b21b745548983070e21a420f8a5b080e147c40e88350a1606145e886470e221f2c3a48ab1157a2b1401a80db10a6298c43285990fc2240413f86bd189623344a8858b18be2b8c2d88b7311de1e94205885f04861cac3e5814e848729bc320807f14e6197c5748a7918f2279c4ae8c5317f6028211ac02910ce1f8432388650b321cac3e58235092e0c84422833d06762184392844b047722dc53242358052219c3f08b0310ca1664395838501f220e40f9833b0f8508a655489d90c8201fc5de88670d2a2dfc2c58c5f16d613dc32f87990f3a31544ae851b06820cdc21783570e921034625871911ad0616432802910ce1f8458186291086148447d41238aae1fcc326814e821715242bd87070e4614f2014cae300522eec5b589d90dba2aa44c183870a7e133c40e8861133627b4432886906e2296c20c8abd0d2210043d5850b0366042c4e285010b16317c3b98b73064a1ecc09181af030a1e9464087e51896102c42f8bfb045106165fd8b8110ca1404014810b157a048c5548861133621a41b88a5b13da276434884190ee61b741c3853f099e10045b58b730f662eec4c1881d0f56142c15887110c2a12743e5858b18be061448e8c4b17ca2f9c42e88c505d6132412582750056010402681fd039e08843c4422996d61dcc5b981af0f4a2e045e8858b18be27ec45c8a7917ca2f9c4a7859518f21c2441b86c713ce028452141b38e22218439586470fc2)) (q (ReplayFast.packedGroup 6 0x1f2c3998c810a2e2b8c1298473177a10fc3318bc50f9a287c4478b070d061f6c3f3819a8523094c4344217805221b443280af0e661f2c071892d0b120dec3988860824f21842f2849d000a16ac15886d6815f02bc434802907fa2192076c5150aba160c2ef85e5093a20443e588390e5a047419d800910e211842fc87890c161d4454580bb069211f434484e2815f00a443284d910ca21842f2849d005221b405788390e5a047415f88670e4a0024076852b087a20b42798525042e059a076c2bd17a2145c15f88670d2a2dac4ec86dd0522296c203876d0cca27b4430899b0cc2133c40e8aa9083203b45bf89c510ca23344a883a114c6183442680af17f600a453783f116e623bc3d289fb083a049c32f8ae309410afe4308865005221b4091886500520ff4057858b18be145c15e8bd113b21b741488a5b080e1db44f6886113361984267886515c622644e2897b16d62dcc3d9886312a229bc250843f124e199440e87ab132621345fd89fb083a217c3318029177a294456082bf18f21fe41fc805b0a36257462a879d128e1e62057c86509fa02bc43088650bca00a44368583145902be057886110ca00a4129c86d102e1ccc129855b0a29047640a87d5124902be1488a5b13b227b45548861133610644328bbd16d61b74203876d0cca147c40e8517005221b42c182bd17a22fec4318a6f07e228d44a88b7308021e8c3d589270a1627ec426841d015e219c4778a510b1620e4004811d06b20726436881110ce191c3e58861133627b44ec8ae30bbe1284230865f0f121e643a9879d189618ea057c517057a2f445b589d90dba0a4452d84070eda2aa428f89ed10c2266c20c8a3508022ef41f88b730f46249c332881d0f56142c4268bfb13f61074431895114de21942f2849d005221b42c18ae3157a12843318a510b16104c16288c3143e0f443cc879d18aa270463c87f907f2016c28d8c750f52312c05780bd0392291a162c86d10c2002441c85e5093a160c1ac87cb11ea17d42ef80e9102211843c486110c162a2c23e82c10a610afe436800913f610742c584130b062b0463c87f906b21f2c47a85f50bbe0fe4408805b08c2146c3c48c750ea627d210bc4270ae20b120a7c7cb029d049e2c58c5f10be2f440508ac118f21fe41fc805b0a36257462a820d10da15cc2ad855d0e5a205c09389a5042d0af6014886510da0fd42c486c10b0621842f2837b0b990a6643685150b1224b41bd41238e5a1f2c091429190ca00a4436858304ff0df429e427d92261c9a0dac8690e221ae440b86150a4e0b8c0da844684eb1b0415f846e84e7089c146425589be2182129c71110da1ca41d3875f1349093e29587ef0ad5092e2138796846b1cdc324422f97a2145c51140c58c8e03120c2ca79137a28e20aac647149500a643284fd005100b64da8ac110de20fc1fc86e110d61fc2014c029005a219c1f28598805b21940168860806b1cac4d9402d80520f9424e8185005a2eec5b5802915c60f943e58869046a1cac01a89b314de1854388822f093a32041ee83e108f6013c52d8bfb157a276436e8aa9070e26bc28f8899130612443d5850b1562254432088bd064a2dcc5c08a6315ca275c2c58c5f00fe06bc3d28bc508e605520c2c8630aa6155c0c287350e8105565e88bd913f6238c20e8c4b10be0ecc41f83f90dc21fc463c8ac1136a2f945f3894f04e6055201ac23517a200b45dd89510052127423d8a5b0f9621a430a871107ca1cac11783cd0562068c12b89ed17022b8c0c28a6f133627641f88417178a2f645b58b730dba2aa41c3853f099e226453187a5106617944c184910f56142c242836b01c6320455e8a1f15d2092c0e7864d125201345fd8a0909c22a5429c84e71896277c01a424b96d600a424e847b13361f2c01688690c2a1c441f282350e5608bc1e682b10346095c4f689d9030a0fc45b98b8115c61b7455483870a7e133c44c8a6312a2296c53784170f4a2eec4c184910f56142c1928bd1157a287c574841d0bca1214640874f0c0a1e2440487b906222a5412584f9097a151a125c539189626f412587690efa1ddc3bd87df12820de42cd893910421b3c2e184ca849714e441f8c4b14f2272a11ac86510c200b443480290f960f9439580e30a5108be4748b0680d301a443241a195ca2f4445e81af16e61e945288830805b218401483e5034200a443283e50e561f2c117802910ca1f2c39583e501c600b42bd8730845f26cc43141a18b32219a0cdcacf15a21ab43a485bf0e1900b65b58aa913b21b74014802d0e561f2c1f28865033626cc53789af15622b8c4a8854914b6190445e8b730b322e041c3851f1132298c5728abd00fe06bc3d2898309221eac4c9832518be320428b8bd10342013c5de8bc517b22fec20d8a51083a2b04045879d143e1e620d0c19b005221943e583e5005a1cac5b58aa913b21b744d98a6f135e2ac457189510a92296c32088bd16e616645c083870a3e22645318ae5157a01fc0d787a5130612443d58993064a162c62f8c810a2e2f4450f8bc715d22f6420e885f107e0fe437087f118f22b045fd89b482ab27ec20e885f107e0fe437087f118f229e45608c4b014202f40aa86c6833700a41f2872b030a00b41e6802910ca12741f2872b0336179415881a304ae12143e58b070d0a1a2c26b419b8052) (q (ReplayFast.packedGroup 6 0x9e004804f10c9002601688690a2e2ef443280190b321a542c58c5f17f62f444ec86dd1552260c1c380290b0a2dac43089ed133612740138b7f119a0ffc28f881d106a142c426800910da233c1f28999157a2b8c06d85e5124e27ec20e885f00ee29bc2978a5b11961a444778a51158231e402189e714e6017c4ae40778032162c62f802d10d2145c5e88027177a276436e8aa9070e21844cd89ed10ca23341ff851f00520024436899901b6249c34a8b7f16d6260c40e88350a1621345fd89fb083a217c5588599157a2b1457183e5115612742c2884b0ee623bc5288ac118f21f2c32387e112be2c0c2eb895114b608a202fc65f01a23152004c0270012166202ec9510e89009e4328861093a00b400c85990052161402f88650032166443080290b0a01741f2802712421c9441c85e509310176432801900ba218202fc86d07ca248439285e510c21f2c39586470fc2257c176868f01720cec4828485108a06944c4405d8c8e1f8407688f4803300a42c280d7005201f44368133005a034c43382b100be068c1e6825700ea006404b8077055625e4098893700ba0f4434c8883033e025406a8a9d04620a2c1ee82a881af243c431407d90ca013c02ec02d10d2145c5de80d310ce068c1588b8100ba32044ec86dd1552260c5b58ae3092221945fd8bd1070e00a42c2886113da266c24e807d10ca218424e899b13da00b44348517177a034c43382b11702017464089d90dba2aa44c18b6b15c612445fd8bd1070e00a4399810b14b614fc4e28419099e25ec44c8b7310661eac531891b10a6179438b8abd10c629bc51a83d112a211cc20481af178e1f340988133079a009c4568a87090a037a03ec86d026204cc1e6805f157a24dc4c4895f00ea175c122801914b6232c28f8999012e10643488b7310661eac53181af1236214c49389fb083a077c1c9891910c60f4403e819f012a089c14540d380ba166205cc6b7097212dc335867b0cea122202ec86500521614430805d0bd228b202ec88d00ba034c433886110ca00a443183d1074e094c221868d14550176446886510c2048c016886901a6219c0e582b10052218c1e8805d026204cc1f283cd145609cc0cf405d97f600b4434851717a22dac0698b8115c6276436e8aa9070e21844468863098e147c44c8a6310ce2ef4558802910ca2af456289d7124e27ec2c58a6f109606bc528898309221eac285884d083a104c2f2849d05620d840e581a3009a16144a880dd0a7a230c52d8a1f01a231544e08c790ff20fe402d851b18ea1ea4625805d068e02e40c340d390ca034c014888d072e0b12069c0d3111a0026432886100121794392869513b21b74554898316d62b8c2488b7f106a0e1c46684c70a3e2264531860d093a266c4f6811d17f600b45e880290b0a1f2c23386470a7a1f844af804f14de296c1f88869177a25445b988ef064a145c5e287a514a208bc20e80d701f207ac23e86b708b612e417640d78b1621945fd802d17a200a42c281c911e9034e490888d10ca1f2c39986470d1e218439288a110720bb43f0852306f21e2c31281f281a32f4410640438fc2191c3e5867d127a08ec3a4402d805a2464014402d90ca00b4434804310c1015627a8180805b00a40cd886501a601542cc8c5f10c2010c5de802d10c212742c2895f0bb21794241871b077e177c2cc88670e561f2c013851512b2038c13a84fe80ab015443488650086218202ac0290336085c1c98389072e2dac43189d90dba29bc4d78aa9070e147c4cc81b51702298c433836b026204cc49b80d319022b8c55e8ab1158a2fec432858510c212742f2848312be212c23d84030ee606bc52d855916e608044a88a1f178e07f44fd858b1086010c08f882305822ef43d381270f3603445428c4b01ae187418c402d96d6218c4ec86dd14de26bc55483870a3e26645c08a63157a2ac45628ae310c2212c3b98b73035e08040698865093a11ec52d8951143e2f1c0fe8867130612443d5899300aa2fec4fd841d19021e6c28b802c842f00a40cd8133036a218c10b80290336218443285e5036a219c0698585004e2a1c3be8452842f2a741e88882836b034c2cc41818a921ef41f540d381a6219c014884310ca1614430849d042d034e069886910ca010c43040d396d6218c4ec86dd14de26bc014819b15520e1c28f899910ca06040da8b8114c6260c57184910f562af45588ac510c2212c3b981af16e6264c10080d306fa16142eb895e81a7296c3f28951143e162c62f8c4b17f62f1c0fe89fb14f231e402a855f10be21840cd83e510ca010c5de80d318a625744b189e6836b0df442180290b0a085a0c0c19b10c61f940da888d0336218c014858510ca04c4467827d07ca0d9c45582d712ee21842f2878306fa257c2ec85f50bbe04cc28a87b10be20ac453283d103460a9c515820506be06020dac8650e561f2c430849d0bca06d4446427d9156161416b83e506fa25dc10bc6470f96218439285e509061c844af87830916112a0cdc86510da1cb414c8860815f21b413e8746805300a427e8864805302bc014886d10ca25a4057819b0b32219a0cdc02910ca2184148802910ca02bc10b886110da0da44cd89d913da0fc45b58b730dba2aa41c3886314de26bc28f8ab1058625441d087b3130620743d5891b064a2af452d8bd117f6) (ReplayFast.packedGroup 6 0x312c2af859917020b1c4b081868057276436e82a715520e1c4f688611336010c28f800900820b14571889914b627144bd8983071a1f1c432829717f60edc28b86db17a2162c027859917022b4c0b682c712da00a44fd841d10be06841fc86e1036a29e4625818903de29ac036802b04120c7a163c9d914b6271415389ed10c2266c4bd872b0591010602088bb10c101064ec8a5b138a2fec1638bbb10d2002416286db17a21b741538aa9070e27b4430899b0086147c395898310ca2b8c44c838d12f61f1c0628b8112c206041698041124e27ec20e8217136a2f64164894285a71cac37e8862859325c437e820080830ac4395800917ca2f9c4a784690b2e1c2421683d70eae062c02081a511622412163c8690962205c3628864858b219c2cc42bf97a2145c14c86db02d90af63e585fd0f7d0a8e4fd82a284ff27644e282c314b609fc537420f893a17a42e441fb821607ea01cc20f00722b7a157c7cb081d05de43084a30aba218c3f185e9086a05dc2d542ab8fc61cac54c87bb0b550aa6493823a854f13f443242a3883a085a14cc8670d2a05b20c3c029128627ec5ec8a79136a061a11dc55f13f608ea0c3cc4b0b16061a148c54b10c509fe3f1872b0a8509f643084e5061109ce4da841d158221bc0cd83f900b606d42c5418585e62222093c12714920612129c58b10da06cc4f98181124e27ec20e885f03360fe402d81b5158226d45ec894312e22e043e58154847729e44de823a848b2dfc151423b833606d44fe41fb8f3207ea117c8af0ac908a62738470844f146422242258376234a0fdc79d141e06d20c3c94918ea061a0efc6f90dea0abc4c6418790de077c0c341a992da250c0d481fd03f506be28b8126819b1ccc06685df10f1061e0d7818707f1076e63a81da8353145c4884019957a006204bc869035206ac15880970e260a32106c1b313e6249c4fd841d12e2250c5ec89b5158221bc0d0820d066d048643088650bca0bec090843900d107ee2af89fb03f5014e1b582b10376068c10283d1028e014c441420190c629bc1004217958221bc0d083f9041b1b842c581b48403254425041fb94f226f40e481b513e107ce4328a2110d907ae2b685cf05a5077e63d89f683b731ec28d41c998f21c3a0dacc7913ed06ce5ba87b2835f32044e341a1990220fa0cdcc8110e5061e64087f4830b1ff442941818a16214a0b6c60d1099053e3fe884c824f1ff44274123844a1ffa08eca45178d042e1ca81fa81a72a2c432405d81a60172076c72b029d039e4f5850881bf11ec43240d78a2a219206ac72510c1034e02182c881a310444e140cd902220a440740b9828e1c7c05b813e802b0e7c00a8a2a81430b5c149409789f621a204ac5530fd619443298864811712c4399881713a501f6413816c80ef076c49d405f9552218c4ec86dd14de26bc55882c300b9015602283da80870ffc483402794b6002400c802714e6226c1bf4009801213f4432402d8a46210c3c987e10e5625aa014cbd10a2e249a013c01907d100260048919005100664ec886113da266c3484009805a00244338b810032162c62f886517f6276436e8aa913060e1c0148b6b10c629bc4d78ab10a3e20740138999157a2b8c3d58a63158a015402f8aa910c6276436e8a6f135e2ac4014802710da2af45628b6b00122e041c3851f1332298c4c1881d0f56219c57180190b16317c4328bfb005a0f9426a804314b6232c0d789510fca2dcc4c987a5143e312c19289fb0142157c0c2405f99020dc44a88a5b119619045b9899300fe0c940d787a513f6107442f805f18f22b0450f80a080bf20fc3f889f080ab2aa443189d90dba29bc4d78ab10052009c55e8b6b00122e041c3851f1332298c4c1881d0f562b8c00c858b18be21945fd802d17a216144348bbd0a2e142c426805f190201544a88a5b0c8201fc0d0405f805a0024433802710da0f9400c858b18be21a428b8bd11552218c4ec86dd14de26bc5588abd158a2e045718b6b070e147c4cc8a63177a275c4938983103a1eac285884d17f627ec20e885f0086033445c402790ca013c432802719022dac4ec86dd1552260c1c3886314de26bc28f881d156200b400488671702006462f8bfb17a200a42c28869177a145c55e8ac512a2266457180550f56298c52d88cb0a16275c3208325124e01fc4fd81af083a2944560808b143e0342013c865009e009a021ca6f1096218a013c02d10d2145c5e88bbd16d6276436e8aa913060e1c4318a6f135e147c40e800910ce219457188990f56142c4268b8114c62ac400c858b18be2fec014858504fe296c4a8864115ca275c49389fb083a217c01383e50fca2af4625807f139d009e43280290b0a09fc52d80190b16317c01688690a2e2f445b580091702276436e8aa9070e218c53789af0a3e2b8c44c8a6310ce2ef455889510c822b944eb8927130620743d5850b109a2fec4fd841d10be1d144f6841714a22b0463c87f907f2016c28d895d18aa251c06840098052161448780190b16317c4ec86dd15520e1c004841f14b6101c28f8029004e21b44cc88cb16d62dcc3d9802d00be23bc3d28983103a1eac48d832517f627ec20e885f16fe218c4a88a6f15c62af42cc83e5119e1a545e8886113da11cc4cd865f01422b0463c89e712ba315402180e680bf002443280190365)))) (q (q (ReplayFast.packedGroup 6 0x22ec036829d07c2296c02f8201016e1f1c0d9802517020b1c01683b707a2014c00a402d98be00b45de81a918960f0426881b906aa26dc12682650a0a082a016c32d0e561f2c32e80e301a5009643085e5093a1cac3f088a50b5e00b41b585590185008624e80250042002405b887d146101e603480cd10c901a6004806300322b8c4ec86dd054e2aa41c389ed10c2266c021851f113218bc432849d0db62fec0158241105600940108bd10c56145c45d8a5b04fe02dc01c87c700d221f4518806d14de08040d982bf0b322e04163896d005227ec20e807905620dac1e88849002901e662f8217136a2f6408e8abd021501b60158021004a018c00c887d054e02dc0048297044a0f8443282b1053a179424e83b70e56154c04a8919136617244f287d301e602e40828107116901a6432872b0dfa218a016c7b70b66173200cc06910c222ec00480630db621a40368b8113b221844cd89ed00861b741538aa9070e2194571862f106a147c44c8bd100f2179424e804f17762fec015824110560cc42c58a5b138a01744b08181005a00ac010802500f221f405b800900c60ac414e886510c21274434806d0e561f8c2a9808d00320f8446f89b313ca23f40828107020222d433f8120803321a40368865054e013c430849d0bca01e40468c5f0aa62f4400480630db62e044ec899b13da010c36e8aa9070e2b8c31788351776147c44c8a5b138a01744b0818105620a745fd802b04820cc41128719003214ac3f1802b0042009443e80b710c20cc43958009034e26ac218856b03e209e40ae864b020604140838101056e0f6c09088b48033161c106801914e500b65378201005a25c42c3894309ce2f6449889fb083a049462f82170dee1e6455e810a824b0ac40d183cd1302095c02289448243051c05d87950eb502362a9802b0042009443e80b70012260408289e50c9501e6015806310c227b4434806d170221944318a6d058617942a987e303b2276436e82a715520e1c4cd80430a3e260c415891f142e10444e6806910d20cc42c387e3054e013c4ec899b00862eec00486db048220ac395858b15522f440af8ae3007200b403c8a5a80db2184031802b06620ac4432806d011a0dac0d183cd024221840158331011a068c036836b0bca127400e800904be095c2428a570c3e1e4430982110cea0b84103408d90c212742f380d50fc21cac5818af914ae17e419186810d0e0d2438e808d0f821e3c57789ad07e607c42f0406d90c6154c185406390ce1662020c9b70c9500e648f85750ee500b636e8aa9070e010c28f889917f600b425089708057018c015806d10c900b64b0892713f610744a18bd9136a104c0d083f9157a07ec370402b824a00b4031802b18be00241588187056200ac62f81a3005a2184031848310861cac004803913020f5c34c8865008a0cac10885e5093a0efc11585eb14321c6c37986e709ce228432185230f161f644058041135a25d41e78714830f21a41db829710ca0fdc1eb80cc808316dc1a740398082218a016c063152e218c4308721005a120c00488650bca1274452869b01aa1b9452b82e10cf613b400286430072200c434412590ce1f843958b0680c704940158c5f0012018c0d182b1030e0dac43288f507fa0ee44348297104e0fdc0c64187824a21b438b88628047008c2be837e824b00ac62f83cd10c21cac004818703460ac4359842d04ae1214432849d024a17941b58757031a081c3f084210d6e179c00282e109ce13a42758a570d021a1c45085230f821fb43c541878e56219c3f08b06824b219443185ef0876080c2a9863e80c70314433402b90c222ec015806310ca01b643688610906179424e83bf0b2223d42c1871b0d861b0440885ff0a6e1742031c2a715522764430899b13da296c20c89c50dba0e1c021851f005601a40318865019a254450b85991702061c571897b15a60b1c4c18411139a002443386db052e0edc2c581df019a002432b886705620f840fc829710c20cb4315806d094a0dec26d87af031101b643085e50906127438d83bf10ce0a9c1db88430e56002438f8699034a068c290818906e61f644588223008a0c7c2f585ab143201b42738791101629ac09d875d024a1c044d641df977a01f40f78c4b17f606a20c4c32d0e560af20c3c02b00d216644338009052e0892066c8610bca120c24e871b077e210c39588630fc6154c2a8820f0efe2bbc313891680c71664433802b00d20a9c1db886109061cac00488650bca12741df804f0b061c6c38b8863030e0e5c201854700c615742ad85d915de11bc06687d905620f5c4d08756830f002414b822480d321a4430872b10ca1f2c071865d00d10106430848310861cac3f185ef0be6219424e80350aa608a438d87c90f8a215457785d30a6e245c0ef880b069e18842dd854f064500ae015886d10c201041b48864808306240c38041005621844cd89ed054e276410483f114b62ef45e889d90dba0a9c554838713da21844cd80430a3e260c20c8a35080210443e380090db6145c5fd825315c60802104c71710d9062643380c4830f00ac1fe8864808300ac43483fd10c900ae43088bb13b2296c4e28041054e0edc28b8009058a1b6c5e886dd15520e1c4f688611336010c28f898317f62b8c14b886511320e344bd87c700562ef403e815f03de) (q (ReplayFast.packedGroup 6 0x127400480b7022228c202ec72d0dfd002e5fd805d048201bc55485e50b060cc441c808902b21cf44238087010a073c4be81bb039a071c4548a6f07162dac51583d90016147c40e8abd15c60ff405b889912122ef409b87ab0b6205342d1811f137e11dc5e88a3f0a2e037c3e540858b06022402e806f108e17940ac8085010e03341ad8990819b028442c80b7110a259409b85db072e020c0a280fd021a050c0b180cd07cd037e39e81550f822e043be801998be0062066c16507d902260e5829b00ba01bc2f2858310720c044b3827b06b60ad41ef808910b217dc05b873d068a1c2c37f80cd047902260ae85ca810b021404440d5842608540a440d18d3201344f140a190ca178c05040cd84c204da061c86902fe0c6a044c089026d02ee4f488c8817321a417780bd092900fe0ea80e5007d02864028864812f0d1c182408d90ee28a41a880f081171564178407d87660e4203ccbd1136a1bdc2ca82e680ef156400f886280bf21a414d865480bb13f4432404380ba010c38b88628087010c00a83630011017600a888d00872194021886310c217a446680210e561f8c2a9805f00ba17ec434886310c2127403e88cd002a00240e18021035609f404b81770dd21bac113405f80421614172405d8e560084476807d00420bf4046807880ab0b340ca404380420284432808b15c6276436e809515520e1c430899b13da010c28f889901722e040508865002a219c26a8a5b138a0174569800905260b34625895111360d9c31789cd093a00843588c5f0386162c2f28bfb00aa29bc100897100ee049c2af885f157a017c00a8a550011017e5dd803d004e27ec53c805f129226d43cd810b0cae0dfa02ac02110861cac3f18a13055601540db40b98142219401088610e421274421832d04aa229406a843711660cec2c986770c85028643288690142002400a802110c217942d78a5510cd028600a800906b60f4a04ac09510c21274432409590ca15dc43285d511b2172a017ca79005d0236010800906fa284415c827c80fb0084430849d0c6101e6412802080ef25c44b686cd024501b60b68995029d00be0e48949005d017e0e4802f83b6017a014c029005d01a60af82a880c72444544855f13f6217c53c81a1036a017e37083f8805f254c5e8802e80a7154c2f6403d92e206143668942805f00bc0c5803c805b27cc016403d97a22eec43489271026087c4ef402f977620cc4a98bbb10d2249c40989dd0b0d00b60d7894303fa08ea015c03d005d009e54486a1126100965dd802510d10086432802110da21841b4886110ca179424e8027004221b42c188390e5a013c00a8009069a226c43482970dfe230c2fb807c804f0084436871710c5009649388130b2a2bea005c3d90015008600a83e517f62f444ec86dd0012219401084fd15520e1c2c580250db62954112886917762b8c050829309aa037462f82cd14b6226c43089ed1896101c4e2899b12f6147c31788990f8e013c0158b810cae2b4c3d081810abe217c55e802712e2250c5ec893113f629e40e483370dc218f463a8949136a165c0f688a68057005443283e5004a00840048a5510d20a4c43084fd044a135406e832f0bca013c57189d90dba2aa41c38a5b080e147c44c89c5133627b44bd8951059a312c0508c5f0e562eec36d858b157e2fec3f0802d01aa29bc10081b313e62af4015898f0ae603a4078855b0232092c45089050692189434484a880572f444ec86dd070e101c317851f11321f1c0c0855f10be06145ec893113f629e40e483370dc218f463a8949136a1bdc460888f0f3100964328025157e037a012c86710ca0084004801507ca2afc0e1889b06c61cac3f08025059a218401581ad0bca014c14b83b7051a0ae4337833904aa0cc4422890b00fa113c44981a504b2173408f87ad03a1014e55e8bbb0056276436e8865004213f45548983070e296c203851f12a20054012800907ca271448f8a1701a221844cd89ed059a312c1b18c5f10ce03743f0872b0b162afc5fd8bd115c600e428381810abe217c0168a6f040209145ec893113f629e40e483370dc218f463a8949136a1bdc46087d6805b21842f385e5002a00241a68553087a14ac48785c9045e15fc2c085d30bb203c40b3842b059602ea015c01510ca008400481c307ca218443387e10e560d8c55f802b052e0a3415c83d4805721940278868804b21844338009002a0d8c06e81c3069a1f841f2834306ca0d74581872b03f22afc2f28025001200542f2886706c61f84581872b157e03e441c80d706760dec2fc8a04804b0fbc42283c906762a9c3378113051a03c414b81e5122900864328abf10c600842eb854110a9008643288cd0042005400481c310c6178c43082d70e860ac41a68abf067e0ccc2a987e30b92057429581d9076a0c2c148804502521d340ff81a5085a0cac4824021801200544668a5510d20ac41f2822510c621940e188c70fc600844328009002a233452a804f10d100864468aeb034a178c1da80450d1201dc0de4015802a00240dd88670fc2073c3e7401590c20054436802b004a008443240258e2e218a00cc96112a606044a18bd91262106c1394015805621944308079004201a4004806300322b8c4ec86dd054e2aa41c389ed1336010c28f88990c5e0a5c1db86db17f6162c31582b1044a) (ReplayFast.packedGroup 6 0x210401f80930b4a225c43f8b7f0fd2312c0228a6310d22eec2c589f3027a0a0c143828518be0acc15082a5157a24240158345103616c44a981271286157c013885f13f600bc55789010a66277c1d6402b81ba00cc3e580450fc20e3c015824302e2039a030c061008500461f28043076e00440544091808621941f280910d26037a048c07910ca0f94048808d05be0444092873b064e0d4a092c3e50122023416e804305be013c2d4841f10d104461f28091011a0b7402182df11ce013c322860b02220f94048833d0119044614282a511e1024612380f3009e107a030c09100c100ae31281bf0056117a079c04310d20a6c03780f281d321842f28125094e1142027c04310ca0f940a981c3053e04444308693050a024c1ad85ad011a05a4149804f0bca0f24156859f02b2037401d834d096901e643080e910c900965dd886916d62dfc5548039004a254c4fd8943005e2f6403c405b80260edc1f28131015100b602d81550335007e016801f035103361f2801f019903de32a8134806f152401b40cf81ee033c4364165876e0592036c06d0531044e08980428107020c436405f80be010a0c1c1630af100f601e824482c30584021c043002905fe28f862f0e050506395814082ef217c0aa81b500b7016c1fc416d94de0254266416794de025455483d880b7016c00f86e080a3007c028404f803e013a005c00b10d900be00f802e82cb0bfc4364163907221b2031c01f00c5022e045886c82bb007c1514155803e06820a7c27510d9052e0aa886c81af035c43641498e2e21b20a3c6df10d90516479886c82870e0c436413d803e223209ac45510d904863cf886c80b30164436411d950e21b2086c01f0f0903fe00f885681f7007c1d440f7951e21b2061c2f110d902ee00f83ee815728bc43640a9803e280a053c01f1121023600f83ee810f007c3b740818a8e21b203bc73910d901ce361886c80ab1ccc4364053803e0e72024c0490325014602a886c809f21b4027886302a60f9408881c3053e0d3401d80dd02b2262c1d4828d01260acc15685ad021a1cac30a87cb082a28a450a80f6809f219c027886d10ca154c1f281c3053e0c741cd8861108a17a421e87ef049e0a14146835b0572110413581f70e56164a027c86d07ca070c14f82dd05be239c142404b90da163435f80fe8083179423e85a0806f154c03b401f809e03144328583009621942c18839009e047443483b7002a0a6c1fb8839009e005443288670b06007c08e8869010202541db829b00de0404028804110c22a9422488e700020dec1ad888510b2195430c87cb0e66056418f887d000600dc34b80f50ff61d54351825b1141012e431804b0bc6010643285831072013c00f811d10d202541db8015053601bc11e865510ce01043e5873302b224341cb822d0ff611944308a25098a130c260853509360dea028c5e510c1007e4308867003e0254027801500fa21944b4886310820b541c280bd02b2160c41c85e5100e22142ad855d0242014422488690239014616a8095076621942c18867009e005418a81290962030a00fc04f10ca25a44318385002a056443088650b06013c00a85e50b8a221400f404190ca160c04a804080970d6c0298860808304d402780150176205c43489d1053e2a3c43280ab10ce13bc01d808711ee0ee421188e7014e01cc3b0818310fa012c05b8af50081012e0278015053e02ec40b8a8f0ec221a40c189d110ca02ac43384ef0076021c47b83b90846239c053807310fa0144430804b03ae03c42f285590b99012e0278015053e00ec04388f70846239c053876110d2060c18f80a90096269c1cb80fb011a25fa09ac71710c502ae02780150176205c14f8a8f11ee0ee4027801503760a7c21182b103210236432854903f2108c2ac80ab134e0f8404640bb81761ccc41c880e80a7014c43240bb810e013c00a829f10ca12c443488f700de00ec22488e7026a06ec0e281c110ce043c31c8485017504d60278015096221a4037829f076e08f404387fb100204d402f88f70892239c14283970f9608b2043c04f02b20052032c08700c903ae01b80ea825324dc18a8001032e0dec542847d0a9a04da090c5a30b4214b423e830d1265047640b87330ee1046643085e5062e12a41bc84330a1d013e4328119009e21a208cc0430232219c1f2896682330f944b3806f076e046414d823d04d20f940088121012216b408e886110ca17942c1883902520484048809508921cea094c6930572091c1d28a2b00020f140928129058211f43cf412990c20c8c323844c824b218423b828f0b4104861f2801100de0edc08c829b047a248c14488cf048e09241d281130b5904761c288648233205c25886c510c90406080823c80f326d435880788227024431b4011801e00440ea814a8223010c0488398821b21b4434810f0641042e247886c807f024c01f410782b203742fb86f080870f94021408990da1ccc04441058a220f0a068c2b901a1033e51780cf0dbd040e4c8886681f721a41de813d01f608f2080c0cf0ca903f614282870d950176079886d10d2017411e40f990da28bc04240f390d20edc11e40e5817e283206fc1cf05a1033616b8a9c811321b441c85c6810b21b441c874a81072194040c00910c6178c2c18a2c8017020404a808300ba04da004c8610016))) (q (ReplayFast.packedGroup 6 0x13e023816b13d605c450d8860809b2aac52d89b10a7900de023800b07fa00ac43183b302d627ac00a804d01262ae4397886102b2170423e811f017a00dc02c8051064e0b540278a2b02f22bfa02cc8670b310136023816b13d605c44308a1b0056218c00583fd08fa179408f804d07c20164193801510820b5404a8159006e129c0b080bd0766002c158804f026228ac49b8129140e06740cb8295150a027c35d8763002d01664338598809b0134433859880a3005404a821d10fa2a1400b809b026d00d60158863002a00dc01a86ee809f0c9c16a8095076629a40438a85114615144cf404d802a00ac431800b07fa0c9c420804d026221ea026c327021901264b68126808f0dec02386ef0f95011e327837b0e622182020cc5f0eee1df42368860806b00543e987d101d500ce395800b0f1e20844a040318eae2daa015c72b0dfa219200fc00b0e561f2c30a8901114225040728758803b0edc281401b816e183a00ccaa906fe1aa200bc5590a9203d2005c86110ca1794005886910ca0074327864d002a1f2c00b801910c6025402f86190036191c433872b005627ac2be80030b162b8c0b38aa914de27b40f5851f113205fc4208b8110c22fec1db815900de312c5de801f08fa034a00fc11f00620e4c1c48a2b021e023c5b58a630b9a15642a48011119602fc4a98759003e1e5462f86a510460dac1894031827604e421485b8805700644318015003a191c433884110d2002c430801b012a0edc14d806f047a013c0ac886500ca16141c48a2b0bca00ac0058015012a21a40ac806f076e0a6c3c6823c8057047c242848310b5007600588690032218c04a805f0c320edc00a829b00de08f40278159002e1f2c432801d10c21cac2cc86ef0f9e2a4c4338841005601942c28a2b0bca00041bd89870f1a047a015c37310c60254001802b0022042405f83fb0eb21d94450847704e216742c285bd027500763e585590ddd006e430800b10d20064431809500be18641db8015053601bc11e815908921f2c00d8aaf00a2221c2c2813312be007400a80ad018e02ec1238692803b28ac4db80330a1a03bc26284c303ce19a200dc49d10c9006643287cb0069005e005886910ca1664433872b0f96005444f80171366218a00bc095108228ac445400b90ca015400a886900de0a6c00580ab0109002e4348865002a0a6c02a8159001600ec00b817d02e6193430581450746022c431888700aa00544cb80f103ce051a00bc8650f960154071810b002a002c01d886905360564037826704c6218400b832702e221a443287cb00aa038c085801500b601bc253837710c621f400c80b1062a00c41dc8084803328c44364017862e0dec19482350c661fdc0e7865b00f22abc433835b11ce0a040ce8017006201341028863020a02340f08ac6801721943e5805501c6002c326810b002a21a44308b6b0536060c04280891552033c00c807301a50066571801510d227b42e78387101a124432388670106218443285e5170219345fd8bbd17a2145c1338079117e20f4097835b02421cbc050885908fa12ec4318a6f14b60e2c2708aab0a3e24a448f8a1700720062005cb6b10ca2fec00a87cb00aa038c5718159177a0474061805901162a4c11a886314de059c0b68a5b071602544a884911552147c44c87ab001600dc0088c4b017e006c30589ed155600e4419895500d1006e432805515260164431808b002a002c00880b1018604741b987cb01c60dec085805b064e0c5400e801b10d2219400a829b02c6022407b8233046e023c05688610102179425d84dd0d6e0342005c09510ca1f2c0618869002a0154071815900de0104434801505360004005404186f6042c0b181650f1a0104430400b80b2218c08e837310ca0154549808b00b600540ac886900de058c22c808501ee033c22788870172020c005818f0092011a046c869016e113c05583e3047d01e600a81cf0c8e040a034c8690a2e2f445de80550eb21da41ba806880b7015400a88690536024c02d87cb002a21040a5886680b7218c30081cf0c8e0a2c158886680a70d4449a405190d20edc00a805301fe03cc123805101921a4a028c86901fe005412388e71339013e434806f076e0a6c080403f817e2b9a017c0210536033c042402b8a5a158c3d3402582b202c4070401182b2045454d400d812203744a88a5b009e01e45fd809510ca0f9443089ed001a074c0ea88cf004a010c1f2829b00b6004408980a711ce094414440258056233c0668c5f15c62aa44dc83870362147c44c81cb1776036c1f280510b16312c0e78b6b101a12443d58695157a0cf4046836f0302157c42f80ed11b60092015c0610b5a1cec0468329077614b445188b3062e18940bd400d801a0f94021802b014a010a015c09d05090036048804302b2037401580ef022e21441c78157012e003403c88650f961cac1e383e500861a4c15c802f00020b744f580e7011a05c442280e9023100be0218693056628ac47380fb01f900ae04880dd00860f9400686930572056443287d306961f84323872b065e02344228169027a0ab410d83c904a2091c2c98a2900c203cc07a861501622b3418a8819000203a2006c04f16d62b8c04a8aa90122296c4dc8387101a12444f681b10a3e22643d5886101ba1a5403c804317f621941f2800d001e) (q (ReplayFast.packedGroup 6 0x440148027001e2194002802f0002005c434815b00de0a6c430849d0bca0d9c06e81cb002200a415a800700120004432800710c21794012800301ad00264c88099013a172c26184c509760024119837909c2158408d805c8013003c0028869001201bc14d801100520064018802d0056002c11c83f7089e186400680570442294a003c00f02de05ac4328005002e21a443081cb00362642000c00f10ca0004433801110c2179424e80150b9a130c26284bb0d6e11f429a837a800300bc0108863001e219443388610002179424e847d002a12ec35b4001801e21940088029000a219c43085e5093a00542e684bb09020dec007800100260074003801f0015005e43280110052008c00b402f805e2182018c6ff003100be4328011093a14f2007c00f10c100160018004805b000c017400980060024436402b800603e2014c00302c5009e00180ae804b000c0a7402380061cf443640218006052200fc00302850076001853a8037000c09040198006188a00bc0030c05005600180808027000c03b401180061162007c00f000607cc010400f893a2192006c87d020d002e06e802110d201bc01d88a711361b4a001c8650006002c431800f001a219a007c3e512ce010a005c00b10ce0034432855310ce0c2c430400b80860f944b34007804a240a002c00b00aa27fc042400380160ff400188670b31000e015886300320b6c62f8095002a11245dd80d90262003c00981590016004432e8bd10c9a1cfc0b9817d1552059c2cc87cf12b22e043ef800305aa29a405980b5157a03041d180350b2e22fc1c5894d13462b8c28f890902fe00145b58bfb1132057c53189f3124e05744da8bd91286254c2d88ad10d5a16fc31a801c8007004432687cb0056218c00c8095002a02c409881590016182439f817302fa000c4a083b913c2006c5138007033221f400b82ae800f00ac4318095002a00642248159016204c4008873f0016000c4a083b90cba19345718167155227841588bd117760b6c62f858b0b32312c55e8bfb0036008c28f889902fe24245c0801f002219343e787790eea186c17b800b0cba00ac4318095002a11240ac80b102620ee409f842300e227843ef89590b321f2c06c8609144e1b8c00e8335090a09dc12b825d07960f24136826f0e0a21f440580f5025a001c289805303e9007e16786c917ce057c2af817714f227ec493896113ae16c453182410061006e388800a80072af400580110e7e19343e78ae317f61e443c9879518961f7c1b98599170225642c5802b10c6006416d8c5f012a00542248bbb01b204c40ac865d17a218240b9817d155205b40b380030e22002a001c01b0f960054015886302b2000c038806b012a02c400a801d0ace0ee430382bb03ea06ec32b822310fa028c18f4003806600ac4318095001605042da85bd02a216e40a6863500060c7c32b801e80372b4447588990822273401189090b6225840c0855f02ee29e44fd8927005211a45b583a30035008e53789ed03d5007600585b9029a000c5008900803300540158863012a056400580110c9a1cfc000884104320c54515807d00ce01840198141090a1f3c4ac87df00321d9c3b283350b6a16f431a801e80331f2c0058015128200fc30b4011808e05ac0b8801105ea2182008c861008e05ac4f5800b006e012c571802b10c6254404a8aa90a920e2c52d8a6f13da2aac01c81670a3e22642ac8023002a03145c0858b18962fec2af801d089202c416d8bbb0022317c4b0804902ee2dac53c89fb004e00f432b8018803b1794023847d02d627ac2ac8549018a219c00a802b10c6210404a81590016012c30a87cb0e560c9c18a802d1776013c50a8697003a00540158863076e219c19389370756264408f805900a100b601b80c510ce011c1938937002a00ac4318841062a002c0258c4b00462fec2af8ae312a2025455485490716296c53789ed155600e40b3851f113205fc2ac81591702162c4b082b10756067434c83e107ba00b40158863012a00dc0628867008e0c9c49b801510820c540ce82b10d3203542f2847d094e2544005804b15c62e042c58c4b15521ac435d86a3009a011c0b589eb0016118c4218037018a219c1938937062a0674015886305621a6402586150e56317c020898106d60f340cf82d910460114170831303ba1384379879505f225042c786d503d2190a026c063007a29cc55e807e805b01344fd89bd005a06d453c8c5f079a1acc4bc881f033e016c35581e303c2238202dc0cb046201ec03a4059872605d2027c6d90da21a8a026cbd10052249c5b58957003604aa024c96112a6129c015886300160b6c62f817714f227ec01480271086118c4a18783147d008e0158863012a25445718aa914de008c026854914b60e2c01c89ed1555008e55e804702d605c401580951552059c4f58ae30046226428f838b0a920faa011c04715c605ac4f58037018a2e04433802b02da00541c689cd15a6008c5b5804900160054015886302b21cac2a4855900361554036832d17a1012655c8786804703145c08ad300162b8c015816d071a27344318951012a2aa45378953024e048c024802314e601fc027854914b627b4555404d8056218c4a8804715c605ac0b88095155229bc02c803913d6286c4f7804c80b305ac53781eb0e6227ba025c9ff0095) (ReplayFast.packedGroup 0 0x20084431400190ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a004002000008000002000000000000000088400000460200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a004002000008000002000000000000000088400000460200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a004002000008000002000000000000000088400000460200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 54, 58, 82, 87, 91, 157, 183, 205, 218, 229, 231, 235, 250] 0x40008a004002000008000002000000000000000088400000460200040000000 hsat ?_ (by rfl)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
