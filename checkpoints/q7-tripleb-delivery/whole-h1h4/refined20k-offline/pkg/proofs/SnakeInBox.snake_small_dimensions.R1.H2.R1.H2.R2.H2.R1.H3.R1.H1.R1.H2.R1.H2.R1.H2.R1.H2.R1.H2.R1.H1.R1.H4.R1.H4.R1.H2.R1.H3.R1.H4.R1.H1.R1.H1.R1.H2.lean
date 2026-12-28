import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232463889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x115195) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023c470881)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x19226444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1e634c59873)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3746684d)) (.fork (leaf 0xf21dc39867) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762bc558a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235464859)) (.fork (leaf 0x1762744d893) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722d454839) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e635469893)) (.fork (leaf 0x14224447889) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x101153) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762d459893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1c22844f89d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1a632c61883) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da334658c5)) (.fork (leaf 0xf21d439855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c64869)) (.fork (leaf 0x1622a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x111197) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45b8b5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234467891)) (.fork (leaf 0x19a2744888d) (leaf 0x12589a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc56831) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1be27c4d81f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3446784f)) (.fork (leaf 0x1021f42e83d) (leaf 0x121892))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ba2744d895) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xea1941a825)) (.fork (leaf 0x1f62ec5589b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3646a855)) (.fork (leaf 0x1a625c49883) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722d4598a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea394628a5)) (.fork (leaf 0x1c629451883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1b235c6a8d3)) (leaf 0x1181c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be35c69897)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x5b036)) (.fork (leaf 0x1ee2dc53837) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c2344678cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x124818))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x17e2844f897) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xee1cc33863)) (.fork (leaf 0x1822fc5d8af) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc33837) (leaf 0x120810))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x17627c4d88b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd219431845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e635c69893)) (.fork (leaf 0x1a22c448889) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762dc59833) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744c821) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1ca31461845) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 98 [97, 114, 34] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba344668c5)) (.fork (leaf 0xf21d432855) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1722844c889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x18620c21803)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x19e27c4888f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ce394718c3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14227c4e89b)) (.fork (leaf 0x2023045e8a1) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de33c6584f)) (.fork (leaf 0x14624c41803) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17e2c45788f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ba2f45089d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822f45d8b5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea35462855)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722d44a835) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x16a2b4528a3) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xb0d5a2b2)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b234464889)) (.fork (leaf 0x1e61d439853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be3646b897)) (.fork (leaf 0x1ae27c4c897) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x85)) (.fork (leaf 0x16e2cc53837) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x13623c45883) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x106605408))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xd219c32863)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1dc39837) (leaf 0xc758723e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c678af)) (.fork (leaf 0x1da2b45582d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2f45d89b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b635c69893)) (.fork (leaf 0x16224446889) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62d459893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1822844f891) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1aa324628c3) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3346588d)) (.fork (leaf 0xea1cc32855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x1722a452889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1b22644b889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc5a839) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c234466891)) (.fork (leaf 0x19a2b44680d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c457891) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846f8a1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2dc5783f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19e32c6384f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xde1ac1782b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3646a895)) (.fork (leaf 0x16a2644a893) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ea2d459835) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c718c7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a473869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x73066)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344678c9)) (.fork (leaf 0x15a2744688b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622bc568a9) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be35c6785f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021e43b839) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba35469855)) (.fork (leaf 0x16625449883) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x112a23)) (.fork (leaf 0x1e62ec59893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d239462865)) (.fork (leaf 0x1822844e821) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ca354648c5) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1942a835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3945686d)) (.fork (leaf 0x15e2b45588b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0x13e2744d893) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b839) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b6354698c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1161f5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718c3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x18e31461883) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19e31c4784f)) (.fork (leaf 0x13224444809) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1de2c45782f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ba2f44e895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x20230440841)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1aa2d44e895) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2944a835) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c63867)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1378be))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xb2d5e2ba)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b232462889)) (.fork (leaf 0x1e61d439863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1171a5) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c69897)) (.fork (leaf 0x1ae2644b893) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x20238460881)) (.fork (leaf 0x16e2cc53897) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x11e23445883) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e29c4782f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822f45689d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3344684d)) (.fork (leaf 0xf21dc33837) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1762bc5582b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b23544c859)) (.fork (leaf 0x1762744d88b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13a2540e815)) (.fork (leaf 0x1722d44c839) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1a224447889) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762d459833) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea394718a5)) (.fork (leaf 0x1822844f899) (leaf 0x110619430))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1d439865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1d22a453889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1422644b889) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc5a899) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c48851)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x116a2b)) (.fork (leaf 0x13e25c4781f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1de33c5788f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de33c658c7)) (.fork (leaf 0x1021fc3b83f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63d479873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13a26c4681d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xee19c1b827)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16a2cc52895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea39452865)) (.fork (leaf 0x16629c51883) (leaf 0x115623444))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e3346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ae27c4b817) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c66891)) (.fork (leaf 0x15a2444688b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x2023e440879)) (.fork (leaf 0x1822fc5b8af) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be344678cb)) (.fork (leaf 0x1021e43b875) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c4768e9)) (.fork (leaf 0x17a2b44682d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e636c698c3)) (.fork (leaf 0x12e25449883) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e62dc59893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1c22844e891) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1da394668c5)) (.fork (leaf 0x1ca334648c5) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a23346288d)) (.fork (leaf 0xfa1d432835) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646b899)) (.fork (leaf 0x1b22e44c889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45b899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x15e27c4788b) (leaf 0x12681c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e22c456891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x202304588a1) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be33c6384f)) (.fork (leaf 0x18628c41803) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17e2c45782f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1722d41c835)) (.fork (leaf 0x1822f45d89d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1aa2744c895) (leaf 0x129822))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17a2d452895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce38c63867)) (.fork (leaf 0x15a29451825) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xb1d5c2b6)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d236464889)) (.fork (leaf 0x1e61cc31853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c63897)) (.fork (leaf 0x16e27c4b893) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x87)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19623c45883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14227c4d897) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2b44e83d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63746d85b)) (.fork (leaf 0x17627c4d893) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2ec598ab) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x16228448889) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762dc59893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ca38c52865)) (.fork (leaf 0x1822844e899) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ca334628c3) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3346584d)) (.fork (leaf 0x1ea1d439865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722c454889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646b899)) (.fork (leaf 0x1722644a889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45b899) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233448851)) (.fork (leaf 0x19e2444788b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622bc48831) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1be35c4f897)) (.fork (leaf 0x118a2f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be33c6588f)) (.fork (leaf 0x14622c41803) (leaf 0x122814))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63dc79873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1422744a81d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3746a855)) (.fork (leaf 0x16a2744a893) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c71867)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1ea3cc728e3)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(conC h 11 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x10d197) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x79072)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c234467891)) (.fork (leaf 0x19a2b44688b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3d479875)) (.fork (leaf 0x1622bc56891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1be27c4d88f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2ec5b83f) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be3446788f)) (.fork (leaf 0x102a03) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ba2844e89b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xda19416825)) (.fork (leaf 0x1f62ec598ab) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x13625c49883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e4748d9)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14e29451883) (leaf 0x114621440))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1ee39c6b8c7)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [93, 91, 31] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3346284d)) (.fork (leaf 0x1ea1d432835) (leaf 0xc4581300))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3345686d)) (.fork (leaf 0x1762b4558a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646a899)) (.fork (leaf 0x17627c4e89b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822e45a899) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b635469893)) (.fork (leaf 0x19e2bc4780f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x14227c4e891) (leaf 0x134838))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1a631461883) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1de37c6784f)) (.fork (leaf 0x19224444809) (leaf 0x123816))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e638c69873)) (.fork (leaf 0x17e2bc5588f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x131832))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xea1942a845)) (.fork (leaf 0x17a2ec5689d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023e470881)) (.fork (leaf 0x1722dc53897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x11a804)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a232462889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10f1a5) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c698c7)) (.fork (leaf 0x16e2644b893) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2023c460881)) (.fork (leaf 0x17e2dc59837) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1922a444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2bc5382f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746689d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xba16c2a853)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3344684d)) (.fork (leaf 0xf21dc39837) (leaf 0x11f88e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762bc5588b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646a899)) (.fork (leaf 0x1b62744d893) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xba1540e815)) (.fork (leaf 0x1f22e45a899) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e635469853)) (.fork (leaf 0x16224447889) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da39471865)) (.fork (leaf 0x14227c4e821) (leaf 0x110619268))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1622bc568ab)) (.fork (leaf 0x1c632c61883) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21d439835) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1722a453889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13225c4a889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234467851)) (.fork (leaf 0x19a2b44888d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822c4578a9) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1121df)) (.fork (leaf 0x17e27c4b88f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2ec5783f) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233c4784f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63d4798d3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13a26c4a81d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda19422825) (leaf 0x7e0dc17827)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1a62cc49883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea39462865)) (.fork (leaf 0x15629c51883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1ba36c6a8d3)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b633c668cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239c72869)) (.fork (leaf 0x16e2bc538a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x5d03a)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344678cd)) (.fork (leaf 0x13a2444688b) (leaf 0x124898))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6789f)) (.fork (leaf 0x1be2844f897) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x2023c440871)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x120890))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4778e9)) (.fork (leaf 0x1da2c45682d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1b627c4d88b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd219431825) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635c69853)) (.fork (leaf 0x340580a012223846010) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1822844e891) (leaf 0x13583a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1aa334648c5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da344668c5)) (.fork (leaf 0xf21d432835) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c64859)) (.fork (leaf 0x1b22844c889) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12222408809)) (.fork (leaf 0x1722dc54839) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c456891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ce394718a3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x2023045c8b1) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e32c4784f)) (.fork (leaf 0x18624c41803) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1de2fc588af) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x17a2844e81d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822f45d8ad) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1aa3144a855)) (.fork (leaf 0x16a2744c895) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ea2e45a835) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xb155b2b4)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d234464889)) (.fork (leaf 0x1e61dc39853) (leaf 0x11b806))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7)) (.fork (leaf 0x16e2cc4b837) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15623c45883) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xda1ac32863)) (.fork (leaf 0x1fa2f45689d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1cc33837) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1762744d81b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1a224446889) (leaf 0x12789e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762dc598a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ca38c62865)) (.fork (leaf 0x1c22844f891) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1aa334628c3) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xea1cc32835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239454869)) (.fork (leaf 0x1d22a452889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1422644a889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11620c05803)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e234466891)) (.fork (leaf 0x15e2444788b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e22c457891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023846c8a1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1ea3545a895)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de37c678cb)) (.fork (leaf 0x12622c41803) (leaf 0xcf597242))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1622bc5388f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x17a2844e895) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1622b41882d)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3646a855)) (.fork (leaf 0x1aa2644a893) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x110a1f)) (.fork (leaf 0x1722d452895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1d239c728e3)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e2bc53827) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c64851)) (.fork (leaf 0x19a2744688b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1be27c4d897) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c6388f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1422744d895) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x7a0d416825)) (.fork (leaf 0x1762cc5589b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1a625449883) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1d239452865)) (.fork (leaf 0x1c22844e821) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1de39c678c7)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da374668c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e2b45582b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13e2744d88b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2d459893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c718a3)) (.fork (leaf 0x14227c4e899) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1da394568a5)) (.fork (leaf 0x19631461883) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de37c6788f)) (.fork (leaf 0x15224444809) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c698b3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17a2744a81d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xda19426845)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1aa2744a815) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023f470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xb355f2bc)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 0 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0xea1cc29833) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x16e27c4c897) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x5)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x13623445883) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1de2fc5788f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x20238440861)) (.fork (leaf 0x17a2d45689d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1da2f4568ab) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be3746d85b)) (.fork (leaf 0x1b62744d88b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xea1541a815)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x14224446889) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea39471865)) (.fork (leaf 0x1c22844f899) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x17e2ec578ab)) (.fork (leaf 0x19a324628c3) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da374668cb)) (.fork (leaf 0xfa1d439835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1622a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1722644b889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233464851)) (.fork (leaf 0x15a2744680d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622bc54831) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846f8d9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133836))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2dc5789f) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021fc2f83f) (leaf 0xce595242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622bc558a7) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c23746d89d)) (.fork (leaf 0x17a2744d81d) (leaf 0x130830))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xda1ac1682b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235462855)) (.fork (leaf 0x13a2644a893) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1c62ac51883) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1be36c6b8d3)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xba56d236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x6b056)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c66851)) (.fork (leaf 0x19a2444688b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1be2844f81f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de344678cb)) (.fork (leaf 0x1021e43b869) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4748b1)) (.fork (leaf 0x1da2f45682d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1b62ec4d893) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1422741081d)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e636c69893)) (.fork (leaf 0x13625449883) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec598a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227448821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x19a32462845) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 98 [100, 102, 34] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1d42a835) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da394668ad)) (.fork (leaf 0x1762bc568ab) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23646b859)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x15222414809)) (.fork (leaf 0x1722dc4c839) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae35469853)) (.fork (leaf 0x19e27c4788b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e6394718a3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de33c6384f)) (.fork (leaf 0x10ea1b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622bc4782f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23746a89d)) (.fork (leaf 0x13a2544681d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ea2d452895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xb255d2b8)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 0 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61cc31833) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ae27c4b893) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x4f01e)) (.fork (leaf 0x16e29c4b837) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0x19626c45883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14227c4b88f) (leaf 0x107607262))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xde1ac33863)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2c45688d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1b627c4d893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ae34c61853)) (.fork (leaf 0x1a228448889) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1c22844e899) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca354628c3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [107, 97, 41] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a32c4684d)) (.fork (leaf 0xea1cc2a835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1d22c454889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646b859)) (.fork (leaf 0x1b22644a889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45b839) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e639c728e3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2023045e8b9) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1be33c6584f)) (.fork (leaf 0x18622c41803) (leaf 0x122894))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1622bc5382f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1422744681d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x720dc1a833)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea35462895)) (.fork (leaf 0x1aa2744a893) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1722d452835) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c71867)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1ee3cc738e3)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba334658c5)) (.fork (leaf 0xf21d439865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1f23a473869)) (.fork (leaf 0x15229c52889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x110197) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234467851)) (.fork (leaf 0x15a2744888d) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13e26c4781f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2ec5789f) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be3446784f)) (.fork (leaf 0x1021f43685d) (leaf 0x121812))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1422744d81d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x15a29416825)) (.fork (leaf 0x1f62ec5989b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0x16625c49883) (leaf 0x128820))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f1b3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3b472865)) (.fork (leaf 0x16629451883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1a233c668cb)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19a3144684d)) (.fork (leaf 0x1ea1d42a835) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762b45588b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1b627c4e89b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x12223c46889) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762d4598a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1181e3)) (.fork (leaf 0x1822844f89d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1de39c578a7)) (.fork (leaf 0x19631c61883) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be33c4784f)) (.fork (leaf 0x15226444809) (leaf 0x123896))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1e638c59873)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ba3546685d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xde19c27847)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10e195) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2023e460881)) (.fork (leaf 0x1722dc53837) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xb4561234)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 1 2 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1962148c7ed11010a3e1b78b7d06e10a0658e819f05010a364be8985162a0abc17b428b962e246c5f489148513220c5ef888084e31df4138428397760a0a120c24116290a0e2f9816110221f3442442818856106213fc6470ca2071a13ec8d502c109ee3678b1c84f305d422d42778a2e2c5a13ac81104e71f2c424427192e215242c0426f82ca097c3f3888880670dac1b980330752058a136c4a30d3a198a095c91302562462135cacb0e2509a60b586c70be217a2130c6af0d6608fa12fc895111e059212ec4a3112a213212dc44b082509264c3898f165108fe491823e848f0c4417b824385720aec0ad4241827223ec11fc92702c908f63478b19068a0fc41e3423b8896113438c423981d603b40b14237956a2a8c20c4235916222d40b04233864e2c5c491891c82732c5447b813911f508c615882ad02b508b615b82b502b508867e48fd8832f065c70f421f832e387210ec1971c35086e0cb8e188433065c70b417f82fe34c210bc17f1a5d083e0bf8d2c841705fc695420182fe34a20c3c1871a4507fe0c38d2083fb061c68f41f1830e34720f7c1871a3506360c68d0083db063467f41eb831a33f20f4c18d19f5079e0c68cf883bf002c67841dd8342326a0edc1a1193107660d08c9683af068464a41d580da31d20c8c19118c9074e0c88c62832b065462b41ad832a31520c2cc47035a061461c41d1835a30d20e7cb090c01073655184f90df5072e4598b1683930c2417b41c78d2a2e9434941c58d3217e433041b58b92172c59441ab81c22c3a0cbce13000238520c7cc6d18de01fe27d807f1629063667a816b19ed061e68b8d190c35060e6818b5f1a090606699863b1a6905fe692816f1a4d05ee2a58b128197338466f8b57196901be66480cb1995002e0058cdb1992332c068800b0316068466d806f1916326c656800b034201b466d806f19ba33046618cb5195232640da8c8681a3327c5aa8ca080df332c6648c7d169631fa005c1c500de068464e818b191e065c63d819118d603440bf81810306061c0bd800b1fae3f545fd400b801630220bdc17b182d061e0c68c208307061c6174181830630fa0bfc17f189d03460c78c5c80df06840c5806d032206546588cb3193e328464d8c8b191a31f463f8c7718ca315c0688185030230dc61c8c33184e01bc61240d1988e310462180d1035507160d0818b00da33146638cb5036632b464d8c8d036b31d46368b4518dd06ce65a8c9f16a232820d6c1ad1846059c61241ad8302309a0d5c599161d0686648816d1925062e036819718f101b60d081ab031606140c08c491896310c61b8c391866309c0368c248357065462c41a18322319a0cbc197032a063c62d4197832231a20cacc510006314a0c8cc5f02d231820c7c17f031631320bfc18302fe30f20c1c187030630b20c3c18d030e307a0c6c18d031e3f547e98bf8831f002c603418d82f630520c5c17f030a30ea0bfc18302fe30aa0c1c187030630720c3c18703163f4c7e88bf68317002c602418782f6304a0c2c17f030230a20bfc18302fe306a0c1c183030a3f447e78bf4830b002c601418382f630420c0c17f183206040c18fcd1f962fc20c1c00b17fd06060bd8c0c82ff05fc0c08fcf1f9a2fca0c0c00b180105fe607817b9616302a005cb0717f900260048b99001505de0048b97001505d60048b95001505ce0048b93001505c60048b870015001e0048b79001500160028b39000d05be0028b37000d05b60028b35000d000e0028b33000d00060008b31000505ae0008b2f000505a60008b2d0005059e0008b2b000505965868b091649058e5858b07164505865848b0d1641056e5838b0b163d05660058b05001105560058b030011054e0058aff0011051e0058af900110516579800a82832bbc005413f95da002a09ec9ab001504ee40480068273201400341379006001a095c7ff000d04a63fe8006824b1fec00341178f86000a088c7c10005043e3df800282171ee400141098f6a002a083c7b3001504163d8800a82071ebc00540fb8c62001a07cc62d000d03d6314800681bf189c00340db8c46001a06cc621000d035e30f800681ab179c00140d38bca000a066c5e3000503162f080028187177400140c18a6a001a05fc533000d02f62988006816f14bc00340b58a5a001a059c52b000d02c62948006815b149c003409d8a4a001a04cc523000d025e2708002812b135c001409389a2001a048c4cf000d023e2668006811b132c003408b8992001a044c4c7000d021e2628006810b130c003407d8982001a03cc4bf000d01be243800280db1214001406b800e120c0024069800e12040024067800e11fc0024065800e11f40024063800e11ec0024061800e11e4002405f800611d4000405d800611cc000405b800611c40004059800611bc0004057800611b40004055800611ac000405184ee0012025c275000901161388004808309bc002403d8486000201bc241000100d611e8000806704f4002403182760012016c107000100ae04580048053021c0024027805a0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xb4c58a42d985b22c52274c16f0c65138e0b48070805f059c017439987322c621d0c3a116310e7e1cf8b18873b0e7458c414382de050a1e2c3c516350efe1df8b1a87870f0c58d43c187822c6a270c16b0bd1137e1e38b1a89bb05dc57844db92322c5a26cc913162d135e5438b1c89ab002457b44d195062c72267c76b162513365448b1c81bb03745874415882a2c72265c5b3161d13260b484e4898f16b458744c58b5e2c3a246c76d162507ae2d88b0e83b31d9c58941958ec62c4a068c00908d1028e0f580a319d2032c66f8ce119d6170c6658ccf1972065464f817b1941028e24681d91996332406881d91992123405181951976328c0eb846b031e074c0d6847503a230c459d8c3281a332d465c80d10329028e64f80a31941130e76d83a31db913065898765178e1da225fc0ab0152056a18ac31512d20be2170c4a505c112ae6b386a11ad112a619e815a81c7038c587449182ce205425c8490892f24f44a18b2889270f1458d447588ea31120ecc1d919a50b1e1638f9c891f0b1c7cd448d83b233520c7c18f18e111ae2358c8089172c543ed897f11ed070e0df8b610385122658a83150fb623fa14fce83053e3a12243cdbd0e5236fa242cb1b07aa0fc419883c489073b6c4948edc83331ab40cc8165000a058a240cdf9031a37da23fcdcb1b7a36fc5bb447d9d06225c742447b85ea2d3c17f44798f3e1d8a23bc5550ec50fc61f88b1888af04d41cf432384861072172c25716290b8e1f783bc84d7097c22b816484b72a8c5538b1504ae0daa0efc25708720daa0edc92512422ca20eac8b3116e096c58e41b384a60ea41b741a18a2609aa0c6c7a31625062e1908323161e061e28985ac83070b8c58e417f824606f2064c2e512522c52037c167092101b645e88b902c1002e0c1847702fe061c0c88d15031a076c0ea800b00da062c0d08cf119be33cc64f81b300de3284670855b18dd01be63a8c8d00de328464f8ce119be31f463f80c90b1a2c3a037cc9b190e32646578cc100de335a0eac1d51952077c0658cbc83b7077c06581db198233640058cf288ef060469f41839aa6354423b81831a8111de0c88d1103fe085c0f6c1811a7906460f6847703b233640c881db198511de67781d919a633246658ced19c22d6466f41d9832232fc65e81b3032b06146524191830a0754655418583b211dc23c8191032a11d40c24479831e31ca23bc46b190511d662084bd188511ce70280071c0d0c9e72080051c850bb61768b0f1e160c9c78642ed9e160bb4786442d9eda0f5c7b742c7858e3e642168f96858f0b1c58e44719f7205dc7dd41dd9f8200247e141db83aa32bc0ee846b0316322a0eac1db08e2063c0ea447188d6321a237cb171c661fdc71a446d866200ca104cdbd041236fa235cc7d04ee31fa233ccdf19c211962eb85d102c9118673e8e911d263a0c7428e77170239ba22fc4a512e20b0a22ec33b04a20dd222dc7d911fd116624f866288af1f4c428412590962144251812502c911564bd89751651114e392872304bd113e44c889d02c9113634780d901260592224cb1508862f9447e444391ea2c5206cc68b01b21a3a220c7a70c261a2a21fcb1d15062f94545443b96360fb41e34417882e2c72218cb0f0aaa109e3cf85ac884b2c3c2d883f9084716f40b24421833606740ad441f96360f740a583be823707d408d81c2881f0674038440781422c3a202c3d506760daa201c3a90756058a200c34f069a056a1ffcb1511f62f5c47e43f9961e16c404e85ac83ef23dc58a41c183ee058a09ec941128a0592084c109027a2ca20dec1bd168207021ebc3d71635047608e828e87eb0efc58d43e9867e0efa1f3c165000a08e21f1c5d90bb62ca21efc4ef0b010f6635a86b3165109f646b827c879f1b3436583b7902e05821cdcb130efa0e6a163cf971f320b1c5528b1487631cc43958b28875f1df43b243a3927224cc0b2439b962618dc29e879f05550e5621c82d487271cd45944391922e2c5a1c7c25f10950e366b68d8283f736f40fd8dbe8717141c38c4387974616da1c1c7d302c90e0648e8bad122d03960728b0e86fb2c4c31b876c86f72c6c1a283ed06ad0d9e47f8b1485cf0ccc173436596360d141b1c3ef06ad0d8648e8baf12350afe05e80b50afd0a76066829c81eb0afc07a871a86b32c6c1de8b8b07810d5e1de8b1a86ab3e040b98f8286a70ce420d40e781ce2c3a1a8c1650fa623fa070cb0f16920382197ca8717a22a32196c2f917060bd2195ceab1d810c3e78b81711e310bc67d182f0860b2e1420c430386721052179c8c711a60bd2160c2c11f590bc61608faa85a30b4458a42ed933a2c5a175c33305010b9e214841a85c7106c5b8841285c31df429e858285bb0494094884681bf197406f865a81eb03e407a865885b714e427242d7885e105a140cb1d08960a02168c2d916fa0b6a167c69b0d250b3634d869f16510b267a883ad1ea50b1e7cb843b1f310b164458ba511110b0e4248bdf108d0b067d381751f510a9e1538b0e857f035c06c8658856f1b6436b81608537234414d42ab8ece2f443b642a9912628c442542a78b5a2ec42d742a581820592151c6d50da60582150cb17131a246a146c97105190a76061865a853723340b042999122224c5944297930a25c417c4295817e0592149c65b1786) (ReplayFast.packedGroup 6 0x32606481628c9316b423582c10a7607b417882168c8f021c04884c48c671c940b246318c360e5a317c6350c720582316cd9b1b61173e2e78b1a8c57212c5e9884c852b2c5c587851309b604ac14a84ca8c531c9438c4627893a0582310cb0f132e1882312cb17047e0594311c7e70a01188658785130976131a30fc4ed0991187630687230e350236424808d10a10d4658a8241047e13dc1a84619847e05943e9851687eb2c6c1ea83f48c2f2c3c2dd85090995185621784148c232c543ed8ab303ed183e2528a371091182e4be84a509f21e1c2c046018efa1802302c77706f9029e05280a702b5180e3bb86018c6e1dba1b1c14906c517f61f883ed11010a6612f8731053117de32281948a3b06545e2851c8beb126c03745ed8c8619040b045e98c8a0efa2f3c14b02b51796521869f0d1d178e4408885025211322f0c63f0c7a05822efc49d00dd0cde19b833502b517761e985ce875f18ec1d745cf877e2da426f44a9867612a22e5c12107c2095c0ef8b8906d10b9e1738b1c83532c7421781a5082d069e0d481a702b5170612882448b7f01ec16a403b8076054401745b78a9a132218cc31912fe2c522dac9b5136e058214cc2990e56097a2d9c9b50b631fb428f45af9d5e3ae22adcb130c6e1ddc267443b87a62c6c198843a8a6f3cc47a3421b9e4e3c0c10d45359dbe3bc2299ceb51da114c675a8eca8a5f3a2474f452d9cbe39ca239ce5f1cf111be239846e8a57370c6eb45299b863772293c2011b5914966cb8dac89d7365c6d941ef83de360a0c0c1811abd12066a28d5e864f06046ac42199a8a35620f8c1f10a6e3b820f8c1d30a6a3b320e9c1d30a663ada0e9c1d30a623a820e9c1d30a5e3a2a0e9c1d3090239d20e9c32703a607c410c8e28864f0c9c73041d389d6074c2968dee89d711c42958dd888e310b42948dc4885b08042938dae840308042928d98840307bc2758d8483df06641008d6e833306040f78d5a8303079c0c08d4683271a9c0c9819885b7234427681690d92143c16d43558f5a18120c2c1850ab506b60c28ccf035a11c467341e7830a079c2168cd0858f0d5416345398a720b1a2a5c3550a9516b629c854a8b573d347af45a99e9e3d722d3cf4d1eb916967968f3c8b473cb479d459d9df6087a2cdced91dd9166676b8eec8b2f3b6477545939dae3baa2c7ceab1d8516367568ec08b0f39fc74a45799d023a522bbce7f1d2d15d67408e968ae7083c73541979bc6065a2b8cde5032d15be6dd8dce8adb36e46e7456b9b7637422b0cd8f1b45002e0058d7a8abb002c6bc455b999e079a0c2c55b030a329a2adcca3197507767d881dc842f3ebc0ee41ff9f623ed20f6cfaf1f69028e0518d6283a3028c6b0400b8146002c6b2419183a23522051c55b03da085c0ff80a30322344a2adc1d11a9d153e0e88d4a83bb3ecc0ee42c19f4a0b02163cf95058d152e7c982c6891f3e44247453b9f1e123a1aacf6b06a914e67b4835488eb3d9c23a446b9eca11d2187cf6308d5087e784821e843b3c1c10e42ed9e0a0c3c1768f10861f0c3c78e45379d9214d675985339d3a14c6743852f9ce212061938e5c841f38bc107420b9c5a082a0fece2b03f911be71381f0864f086424083271c4a11bc71b4327864e3912240ce4f1ca1065e6fa819683d337cc0f441d79be2075a239cded03a50866296821908e637ac2408dfa88e711cc704452d9baa14ae6e085299b56149e6ca85259b0213ae6b582019aae07be0c08d4283cf33940d6418188e2060410081ef1a0e338c0f34181830234da238cccd085b328c65b418f9866063a110cc31031d077611081dd08e23efa0eec1dd1f8d0886110842d08e23ef2216c1dd1f890d561aa8f7f085a3dd21aac3551f1111d623a8f7d085a3dca23ac3551f0d11ae2358f7b085a3dc2235c3551f09087e10f82ed1e29087e1878f20843b08741768f12843b0c3c78f421b84360bb4787421b861e3c6a107c20f043611bc71f421b864e3932107ce4f1cb1082e105820f08de38f2107c3271c95082e7278e5683fb07f4105846f1c75082e1938e4883fb393c72a41f183e207f42378e3883fb0c9c72341f19c9e394a0cbc19703e2120470141f188e638420f4c21f03d2120470041e988e6383a0ebc21d03ae12046ff41d788e638320e9c21b03a612046fe41d388e6382a0e8c1d1041e028c68681fc83a3060469d41ad835a082c0f881e91a1106b60c08d38831f075c235818f03a606b40e8847489cb3ddc1f88f78891326dc2fb86c709c1103e4cc8b16825f05a4041840e821b05ac0a7812f021911de186848888d305a427584e488b72c5449d845a80e305a4039807088b32c4c3cf847685cb2a845538aa305ca0dca1f9c69d08b1096e550825a86a72c742148352823b0eac08e42fd931a26644cb840705f90f7e2a083de877b05a416d431f877a2c6a004c3f300120c7c23444198b062ea42c442ab88322c72070c0e101c904ae0958b1682db0aac589409b82da026a291c4191639104e2098b1c8837106c58e4397872e2c62290c0070f6d0b5616a8b148a3f00043e2417382e62962231c005101d05de0bb84628a3b1da4589451b8eca2c4a28cc16d0a6d145e47e8b148a2b245458b4501923a2c5a27fc8f916290916000824489fb23ec58a44d38006134a0b8c171135913ee0b5810c85a7))) (q (ReplayFast.packedGroup 6 0x136a402c8b31639200e34e86908bd7023c03e86948687181c2f5434186820d0c0ad430186420c02071cb0f01c62cf4072480189ca168a174c2e9162e120c58a402b961e038c59f80e6805300a401581be8fff206c40e809a8f133b8c176c7891de60bb23fec77d0fe91fee04d81948e171a74385409b8d9a1b2c0b040198042007c00c81c101350ba676d82e91db91fe66708cdf01ee170c58747f583b22f3c28d46719da619c410e47f390fa39ba3f8ce8317023a1229ac53504351fbe58986370f2e133a3f2c8cb162d0ede40c83b68e2f2c4c0ca8bb3099d187e38c8bbd0e2d150e35d85110c3d13b62a184ed0d761f923abcda7090e36c46e3464f894a1d5a0fac7830c9d026e11c809a838307d40e04397855e10bc20e4045872e01141cf46938d32183434947eb963a112c0cf82aa8fd31cfc06d82948fcb232428884c888db10e412a846c8e1b0f44386447f9b9a11fc6d38db0810f021c0b247e3897218e424c806e8fc30e2c3708164892318e424847bd92e212942c142a581b61c64152839084f31ef413c47df8f063cda2acc4f502c9155e2ac855702c11f7609482c48faf09dc26c47d1847e2c5a3e2c6cf15962a3a3e1c4ef0f9e05823e0c7990e25012602480e08f7f1de427c85808f7b24a458b47bb809203923dcc1150f6f08440dd47b58fe60e823d9c97312d20b523d7c7af16251ec628885ec84e3129413847af8f2e156a3d6c47d1d1904ee18682b305ed0236428808d02760592211c5bb084500c60dd8031037d07ae25d81ea8f5703bc0788b268c071e7c3014303963a10a418147a987a6077a0d4cb1d0f520d3c0d484008f532c7421785230836068c11641a9845a06a23d2c42b0e291e8e11886528f3b154431f84b70bbd1e4e21782d48ea705ec246473d962a2a8c39e473b84b21a3428f46a7962a1cec27f44c19626152457484c08c9314f4246422184421a9a2cec2210c9114e6110853889cb1d4c2ce421b89ca1d4c10d430f84420c3a176c75305d9153e253854e88df1a2423741fd8d1207f2238c4a7031e11c46ee420b8d12082a2b9c6890ae5074625381d08323129c0c84181831e129c0c040a3894e028a0e9c18f0d12129c0e98eca8a4f129c0c78526885b129c0c7842c864f063c25383268f1f063c25384711bad07be253818f03dd0666253818f0331079e253818f03cd032e253818f01950806253818f040236ca2b0c00b0ac116b611085ac858f0884163454b8442152a23ac22108e911ae110846a8b4b13942d245a389ca168a10ec7530439087e3a98efd043d1e262728f288f07139479547818a8215140b042598fba096458a477588a20fac192822b01a104ce09984fa88f311e4589477186622c623b6cb1502c21db43e581f68ecf0fcc24f869d0ecd1dbe27f8bd309f91db645f88c102c11dae58780a101c51da63318767977619723b2cb1b07ee05441ab47639b7a081c6df42d3962a01ec21c82d28ebf2c743678acb09a11d7628583908b8733842e18cde8eb71e7c34a47578f0e196a3a3cf510e8e3d4a3aac18f094e0664255838c87830efc5c783c08ea326344b146f78dee2c5a14fc29f1cee396c731468d902220540b0455d881e2634196400b894e15743468d5503121d44005468d83a2002a0c4c1891a81139658d8f23067e3c92253cd0302463412110c4e51635063e0c784a704411a26344868d16291d4e78089851dfd1d460c880a28c33186458a474d87da0f222a9c553096a177a3a5c3ed072d1d1e5158a2902c91d1618683008e87013c017474195962b5c20d4129827604a4280402f807200ba042c085011e131239fc4cb00fa131a314c5070c511cf658a87dd09f207da39dcba906cd109658781650962109239cc3ef07910ef628683bc8e6f28dc2ff82928e6309442e34137909604dc42445c784ce0912153cb0f0a260a9a2e2c5c70b8a2ca2397c3d5077d1cae34c860d0d291ca634c87218c1a071a33fc25f0cfd1b1644a86c48e2b112c20e41c58d3217e40e28b9f0cc51c361e58b268e171a640b24709962e2b2c28984d88e073d647ad82c91e7e3d12229cf451ea90e2e6de87331b7d06b675c8ecf1dc5061612f84530715032e0c280cb03591c0612f862a8dfb398c73b41899ace06246b44687962e1a1a37cc17116510e061c08b168def249c28484da8deb3ccc7a246ed83da085a356cd670d5a35a2375cd931b351ba6306869301f21c72373c60d0e3603e434946e5824206ea371c42b08391b866de87371b7d04f676d813d1db902d606080b509f91b7e090837081b71c6406d8712816f0d9c05b81f68dbb1f2c28f46db962e21dc52186c983b6140204dc08101351b1e4428bd9110d1b162518a3d0c551abe7588eb88d4f2c647a082c90b4e3d247ac86488d1b388412c8e228cab195458b46899c421f7471146878a16136c06087188d07140405884d88bd717ac27046819596144c0d080db0e3119fe0b2826b0fa62e7c427467d820a0504594467b89c2058233bc165047e1f9c48f46739da63b9a043c093010e1a52338cee71ded19be1908b0e8cdb0fb426f466b811201e42624669962e1f9c280813b1115195632a8667847e136a32bc25f02ca1f9c4454655962e2ebc28586248ca70c3417b408b8cb6022c330425d946e0972328cbb90cb9193e79b864d9e923d62325c32108f5) (q (ReplayFast.packedGroup 6 0xee026809f0075089611281aa8d83143c360494f8c322eac1a846bb862605da297c52d0a5d1ae635c86bb02c1253620783149297249c3b74947865a1dba36fcb1d055e1b7a4a2cb130d9e1fba27dc11909f5250e36984e18c2613824a0c40f0ca9227658b8997113924f6207899108f524ee34c85f90cc524e621184188ebb2c5c493875c92631b3449849038d3a127c32e45859aaa240a044c0890b0924d64c2896d05ed24c6288885492070c9c481492d847e247e27a83fe922714f42a48912921312e40374907915e19522d8c7cf0b61132e27c84ca894f0b1c24784a6920712ac1c643bd89de0ef2099c7db03ed045608a813291cf2c3c3cf8424840b36f41028dbe80fb01f4047868e8c2b2c74157861484d718ac250826a828704b40a14783863a0be205ac139016a0592376c97d0ed91a2603e857e8a77226c0b244a785820bc4376421b8a760bc20fac43d153e0daa0f8c907121207d20c7c90711ce240c3c1821b0d12063c25381f11de11d5648188e70ea9088648482208b3b24242ce452f920e14ba238c8e7120611c22c7c9070b1d0cae483832a8303239c0c041d3920e239c481878303a5149e47389030a4d10b6473890308590c9e47383268f1f239c481878e83df239c48181ee8333239c0cc40cb91ce032a1c6c9030719080648188e70401158648185608017240c0058d8f1b490b0648482c085e32424178491d920e3a8a48dc9031b1524664818d868c23241c75344cb92fa18421c3c3870995245e3c08542922b2c7420d8b730829162e29e84230b15244e587832105e9244617b8b5305fd18ce3918632921f0484215836a824f049c27d4617897e0bd2212cb0f0a7a265c30b8424921b07ec6d3490b9b92364c292420384062c9a294c52903ad06ee09081ba8fe31fc473749099f3e20dc7d049079d32241c74c8b17116e3a6a483cb1505663a6a337cdb708fd16262c28b9d0b11081e0bd853d0cde0cb2102c207040a058a482cb150fa62372481cd7d0da235fa47fcb1b07ba173a47ecb1d08520abc20a46d196261b421b9cb1d055e0c0a1b7c37316c20dba47dcf451dc6234a47cc78d02d920763ef8f488fc7206c40e81608bcf05342f3452b8a5611ba2a3c547103a1f8a1b4c25706d123de19c842b0b8523d619080a105f123b658d83390bb923ae15e82f4821b046408648e992e2261417f41e783ce239e64f817b1941238641c8e7a91bb2c544be84f908851b7e214833906062dcc20d45c387aa1b7a0f3c1e70196170c6654819962a0be417a897f0b4a0d9a2a9c8190aa51f0e58a86a70f860ffa46cc14f02a2090a18dc31b060e0be246bc14d0296090a12ac16304aa00ca46ac1d71b8e376a469c2ed1e65233e58a84f9119d075e3c181d688df1e0c23741e98f0607a22b8c7830ae1065e3c18196919f2c5455181f68a7f14fc4b889628913184c24443cf90320f3a1e1c3d50785232e1eb84a5026d230e4be84a50b01163658e8aa31166135a230c3f706b107d67318e7d08c215d4753858d1d7a164c76988011dce169c40781f50b3922fe08f83ab06e122f62418ec68dd7372c23f84870dd522ee001840291732c743678ae5158a1332456c25f04d6128c31541bb887206ea19fc33f1635200e25988028dd31ba45d786e69013207440448a9962e1f9c4918360914f12ec3cf80d8914b3a0c4528e848c4318843d38b0e8c0b1adc58987970f5e2edc30248a3802e0044121437b963619b45b3837a9143198c5cf8660913f01940348618911b2234270489d8dee189244cc7730efe2ca242cc4b30d3a1a3a226c8590899225e444817e8ab3156458a42498d361a7c12448678a1e131a2acc559048101de58986cf10cd006603b80188b472c5449185a28e971d2c58c488d9632186c3a5488b80ae016c31a85f30c2619ea444c1f903e62c9a015c081005513a62fc87230d3213a23c1cde90f1a379a051c783014622146ae40a3814635d2442cd671ad22db46aa45f58a8a17d233dc5b50cf5220e15786528693023c0b2413383360d2409941b980f608440dd8b6f0371220628987e890d3144c39f486796261e5c322819484c7098c122485f963a08b430a466d868a19b23a1c14d0e8515362a6855102c1215627784c8908b2c5c26c8be10a29210e4ae82f690833b4c7a48ee7101e1f7a41fc6990bf6198241ec9910fef103c17c460f8fee2c5a2d2c8d3162d168e3ec86a68b071f3430742a7961e265c153456f9b7a08146df456b8ade15ac6de8dbf1b6a2ddc6d340b38b0602cc2c044e589ca169210fc21f0b4907f610f85a283af075c0fe41d183a235d23c1c0a31aed16963c185a4841f1e0c79c420b84161a241078e6c9077082c73448398416399a10ecef9043920de58b8ad68e630ab439845bf962a10e42df464996261e7c32445538c72154a3a1c09f0e851dc658d8a510ee2137a1b1c363163520d63028b128b6723342d946c18d8213c42db45dd8bba2c6a1e3c3f1078d115e58c844b08ad124624e84908edf1dbc58a451d8a3a2c4a21dc43b163512062a7848090672b2c2664831868e0d240ad482f963a100420a482b8942213a414c4010489209e54f8b1c8c0315243cb86cf0c0120961a28b1886c30d8458b481f87a60efa40bcae912c5203e77b821c901b12ec345480b8f2e178a404c4b90bc5201e58b88b31596) (ReplayFast.packedGroup 6 0xd422e3c341163a2ba4325853d161d0d0619c8340869b230c25287bd09ea037c32e813706910d061a08ae907ee0d5c1a688d90eca10321a6c4510699137649284dc881b260c4d6434d8b8e2c621a0c9fb161e0d044df834d069e103430b49bf93f62c3c22883f706ae053c46c86170b8e2c621a0c33906820ae415d89b686830fdc4fd8b0f06420bd405580a902f61df41a0879713f10d561aa89be941f0f5c26f49fb867214f43be89fb17a20fdc4f8848d0f3127ee19c89fa93ff026c3e049398a7a1df406f893893f70fdc4fd82b9057626da469cee311a6114a49cc77d127104360cd810c92f725f425282c290672c74367883288a32c64198845116f60fdc26f422992f608a226ec921047e128c4ff404180a20104506445188a225f4252825907ee280c161445186622c62114cae115321372106cb27111208340df400988a208a40044a0d963204d41ce4a0b8efa14f40b648ab9156076a1e1c1490785114e58c8f410592114a504c63b06b1281e27c8270940b18ec2304a0387ae137a28bc351047e145a452c15111490dc609183708d631ac40ed4a019ec211aa4ffc3d90cb901c60d2807093fb069420a49fb88560ce429e877d082a1e644fcc9f70c760d5a4fbc6d1091927d624084ab130d13ee3cc81868263053c0d1813109f527ce30784d880572c3c075802a93e318ec1ab49b787ee1d94452835681072c3c0a8814f02b612fc04146178642185a452c14f02b505c619c84de81271ad41ec808f0126076c0b8489b8a362ed426745779cde161c2bb8e831d0a229473d889b10721f844d3cdc703d119ee6708cdf01fa1fe44d389508c1320e44db45ef8c1217bc33d449b8a8a126a4f4c1e713d10fc61f88b1a91bb2f8446e49ef9d22163a237c52b090e11ba066c2a3019a06824f6c46f0a4e121c29549eb8fb6243a4f4c481130d279e3ed884892b7256c4ac819493cb39bc23e852e93c70c4448849e1860e0c7417d49df8a26136a2acc9df0ab1175611885d48d5708fc35581da93bf1f4c35346bd963a1af42c6433b86760efa4b3ce6312cd27763f080030409233e4be88ce8ef72b843bd84ce8d7710d435d49db8c26155a4ecc4db17b20e42071c27701c5221e58987790a922702433c25f110d1e0e18387828c3b1e5c35b861c88832c3c25d899710ce1884220854c909f22543638079109d131e28684c6872f067c1cb495192a233824ebc4bb07f1219e3cf86410bda153443345f5897217d24eac5e7077d252e27b894a811b02dc046836693a70284310421d9dc608721c5c38b08cd0c06050830093a320ec73d48878966221a30ec60d0e46187232bc25f0cae12cc36349cf975e1c7208ac14b0229205e35b86330df5085e4c6881683db07b410b49c796261b0c3bc84c093832c4c35b879709191d7627781f68eaf21b4345407d80fa059230ec71d175e1872352c75712bd1a8e35186a51651126e4be849b0f7d18565ec875c8a3313dc285851885af18545c882d6937b2e4420a49bb8ef219224dcc0cb043126de73d89b39d22244a498c2af0bab0c2448842d7855e0b5a227c44f0ba90a9e58784bb0f4e0a9a485ce5b123513ae6c98d9b09d6242a22aced51dcd05c622a8170923711cc23e850283bb3d540ee47eb866610ac3f5446f9b2610b4295890d08dd17562ea81708a2f2eac28b48fb80ce01842ac42098a8224c2101cdbd1b7e082410141938326359a445c8fb1ea91846257868e8b8f0ae42e3457180be1b4c445420b8ae2082a0cbc197041515ce2b885728583065c2b941ed858207b22c7c6110b1d24663088ebe9227184475e41d183a2246a051c0a3123507a66f081e8919735cc48c4819865a206236dca4f10fa1b6a11ec3d7047922c60bd8912826704cc58a45b1916216c2103c549040d227e035889e8cdb19b458d479d87a6232a230c461163511b6010801d08d91cee02e805f0e751ce6198814907aa1ce2398c33f1379132e2658b14868718d41a146058c0a2c4a19ac3350e610ed640a879c839f048c0e743b387660ed411c49b192d21d42112cb0f0f5608945934049961e03b402449af855e0c3417b44658afe227c23247c18a261f024d6c42b082926ae7738ec51da5020e04180dc825f01d4097478f8f321cfa237c78f08dd26a618888f4934f0ed41d9816287730ee47a849a59b8e14a24d1cec51d9d11c615781c883af11c40eb434188560d0420a46e588561b924d0c38d09d5129e235830f094d2476747891c891f1e5c38b42218fbe0882178c4871b8d07fe67080fd19bd0776163830f0582123c0ff82f103b9267e25984d2933b1f4c447884e92a3337c07f895090ab21540b0499b95462c720d6c1ad05d916061078f488a773a0c74288a50a75022604485808f5b1eb448e49999cee140a4c7c433074e0db2485c90b03f6371a4c5cddf03d1261e6b88918870b0e141bb836e8327064c6b445039d1a2472234c50308d1260e0d181a502b509ae4be826a87730ee47a94981871a36724b9c79f101925be1c6852492d7123c17849679cee3b3c4b2ce8d123a3ae2099ca9f0265258e10280050fc1242e6ce8da70eae36c448549619d9e1e224afcddb03ad254e1c68d9d1b6125460808b268c9b10ac09083e106820daa1ddc5a70fbe19342ce43b987720eec0b1426b84be09aa04fc7970e51013634c85fb0cbd)))) (q (q (ReplayFast.packedGroup 6 0x12a42ee47ab8c161e1c27c8bb108a113de24e84f682e32c6c1e981708e6f129439b413b916604ec58a45198c6608fc28c8164898b2c3c25d89970f4e144c26243b387661eaa505c6130f2e18cc19e49e7962e1f9c42249d993b22c5a4dec4c30006032229fc993102614fa403cb17047e1f9c457890c8dbb20dc56583048c2f0f5430b44ad932e0b12037c495095a01ba2cec68d0db9166e75c8ed50b3620042d389e70b39185658b850b124e2b2c4598615100d105e58e89bd082d27ae30d81350e25273e25288130a921df435e85e112fa02cc06f865d04be10643e988529377178432d49b78f2e0df220cc41901660d224d6c25913d50e0e58a836701620e0a4a5c8d906c9205e1578816823b0f5408e4823917e2dec16e47a5935a2c7227fcb1500c2019c11f88b309fd07460e88d67014606446a08b6b1ad10236188808c806f20843e98823006d024e35980928ab32c544be85588a2f145c58a4397833e1e920f7c345072d075e0f781d6891f123c589440d881a2c72433c06310cd215e4db8b1a889b215c22648fb8efa2c4a17dc98d05f5199e0a38666845b069411643c3915e0f0a27dc4fb161d0d2e5058b1282630d2c09845f58c8617d2467c9bb16250b5e16b8b1c9137252c58a477b8ef62c4a3fac8cf1629104e03488fa860b2c741828412865f0cbc58e433d939e1c6a07aca3b01e9043619e810c8fd71fd458946c191362c4a282c7eb1639082645a820886d322d436040c981923b6a12dc43d1546096c58a8b8906d108867978220890b121458c43e182420f82273c4e70a090f861f081de94332c6c1ab8b6709bd285e2418eb10a6127e63be89f8849b093458a4a15914a0d922f5c5eb02c914a62948b1c942705bc2614a118e16071a128c43904a210121d0cb1907422d941ce42fb881e265c20382fa872f112c1cb40c99dba0ba40644427961e12d42a88426941b1df4252865a85ab2c5412b85be819f033c063424d849a0b52502c5f10c9d27ee128836c93e327c458e47678efa18dc3b349f98c6e20fa4facb1d15d2231c4f8c83317da1d7a4f6c5b516390d3e58d814f069e0c7a414c82902b5279e7ac8f490fbe203c4d18ee893cb18ec1df49df87ca0fac3d5493b925e24dc594438b8f0e24ea0e9c9ed071614aa0c7c1d30a6a063c2418eb088ff2c6423f81629363058c12980328ab72c4c361855a83af075c4af490d962e26341b048c38fae039a148c98d05211bae77282ec880b048420245ef902622b2178cd9b1b6e1baa0e0c4030287058c0e081428403015c2f741d783ce153c6ae89871b3a080417881d6891f17b4247433b963605241ea833a909318dc0e2482b894a28dc3324817861a0c023dbcb1d08560ccc20a473f8c8a0d5a340c7990d0102c604c80b10edd02364bf830d011916c634685b0868f2c6c1a383628e632254415472d867e0ce426b435580e60d5235ec97d07bd1aee19884030b85199e39682988c2f2c6c19883ef0789171e72d89e489eb13d422845058a0a1322116c00d045a01d42714595962e26444ef45298d9e1342275c8b3162d0e3636887ee83af079c2a78d5d130e08641c684eb1b2610b40eb890d0a51164625187688aff2c5c06d866689ef28dc4f3447f880609941d0445192fa12942bf42dd823e0eac1b640098c6e0b743be80090fe90f0e40989b0842b0f4410a86ba85bb0b741988b1886ab04843db42dd87ee0f0c26f82dd163a1b3c00483d707a6045c21f8acb162d045e4be84a506aa1f2c08b43558a821df42f08781018a196a08bc11710910d0608c81bc85bb118446c82dd06721b4421584150d9d0b862fc881685bb0fdc1ac800911b222c41d742958486185a145c99103e108be0cf8da684530cac2c94225845e03420f8c73f052903d63bf8228814f029c17b40bb89ee205a041c70b0d2d00de385865c801300243be8cb506822c742e385a51ec22ba47778bd115ca2b8422883f716323d045028461066210ec39c8151029e283c72d8d410462374c252897d1d5e2c5c76280df0cb613740918037161e332c565808314c203144e6876f06ce13e43e581ce8107079c2a780a3001627d46d0856b0582120c1648f8b163a135c2c6843d153e364c1b68f2f1b3636dc23f898b107207c44af84eb0eaa338466f87f901fa100a01bc97d094a282c17089390b2a164416e828a801300241988b1880130d0458e83f706ae05242e38b1709be283c4f885a515d22f445728ae111862c3c0298321014223d418d8313006e29ac53083cb01062c3c050832100a62c641fb800881071df405d81ab031a05b42b184a5128e03d426e4037961e23d4050831b0eca0fdc1ab814f04623abc7628b171ba6137c7b08eef0622396c1898b0f01420c840298f41163205246a08b1d0b4a0fdc1e582c906aa00260048227044a020c1d3803714190d560c880a30016332c06589f51b4215ac1608b0f09063e2c58e8da715961af46da84d71b261bac54f8d9b13163cbc6d8883903e2257c6e38203045e02ec0d541cf8e620d540e749bf8d3a197a461c341163a0fdc4f8853d0efa1e7c0b645c78b8e0cc458c45c78b8e22c43be83f713e2283c1ab81490bba230c252897d09ea037c32e8419011e05943e982c28b8f171c1988b188b8f171c1a08b1d15d20fdc4f8864b161e1df43cf816c81af035c32f47bd9546) (q (ReplayFast.packedGroup 6 0x27c3be87ef0ee21e5c300839b14ca29b452c865f161e2c5c30a87ed02ca1f2404c4027800206940938b130c760f4c452877d04661044368863b0ce20e344c18b13098229b4013809f12820bd2119c77114b1085e40d896d0a92085a04ccb17162a026411f823306ce2a9e4c282f894e72c4c36188ce871f02cc1c7475192e21d420fbc985061207da239ce6508e51b065368a730d81243e1ea890e944b2c4c361883487332c641cc8b91073921a63cc88688b671f342d941eb944a059203ecb0f097601f40f54aa592fa04ca540ca8116252a761f684de881302943d14337881211ea08cc15b066e04640ef4a9b895626e44b74a979dce3b4c460c9b312261d763f88e768aa71c2c34a4049961e0c8402443b7962a23043ae4273894a154c1db827302c12a4638684de951f12ac4c048cb946e24e2244c64109112186198836e90a321c44308850910b1b3c26041e783ce261c4658885043129f658b851314f92a3635b87ae951714ac255896e9513268446a895f150f07ec53745bf861a16fa0c4c9870312032a0dcc43903712a16065839b199517be2f7867f15071fec52c434f96360fbc1a7405380a61a2a540c77d06f91aae49286a30d55125e24b870a87f7112c0cf83fa94fb2c5c4cb88448153229446c80a905e91cde3c3873694f708644b74a7185322142131c98d04c529be6d3896e93ab275458d4a6b8f2e1c4a4eac3dd13a916c62d881608ddb1bb458a40cb8196261c4658885137127a65318a468ac3158458a48dd9a8212ac4f445618fb62acc46e84ca832f15840cb42bf81f20afa04cc09916290606531818092273a4c48949199d2624622c7ce930b1d20ee74889188aeb20ec2ba4a5b907639f241cc8390ae907a66e481e892bf37244af41d183a2367a51cc1d11b41002e0e8800a8147028c6cf4a0b814636823aac0a3001514963aa852489031d546ce41e783ce12022a7c1e70a9d032e06584808ff70f5c1f884de85170a2c58b46b994b62c7220ec6b9083910de20784368faf1fec58a459d80be167238dc71b16251afe35f8a0a84031b4c100460195d21802359c6b3162d18d61e987d68927124c58d42698c6a09a22c5c58b1635219e4628a388a47148c58e480780d6201a09dc8c702750e5e19983968b6f0184433412f815204ba1c3c387161d054e460815282ab00440aa450d8a1a1b342db45f5902a17d21fcc66f131501f61fc807c8ea3204c3a84a45846e0d42468c53d1995150e4688542832f15ac522819694c7032c2a74a619b4e121c51a46b585f2062c58b424f962a0abc127447f8042008c00e883708fd15e658c83310af119c64598b1688df27fc26f442d885a11ba110cf2f0b2e20043388220825f0ac409742bf88a20afc1a446b3924e02744ec46898d661ad40ed422d802608b203cc0790d1129765348a650e2d29361ea85e70791287602780e092af0fc450141478f22051a461c40f12ae13fe18882f881332c5c4598165047e13fc04c83908f7301ec21787b8835706ac20788c28f73068c3dc49918ade26f248ec015001a260c1aa47d787ae129416147b3909a212c12c87b28f1f2c4c2f688ce8e7b2c3c2a6878e8dab2c744598acb065d197e0bd816c8c9b1c2c31b8777038a0594251826d0cba048c1eb836a8c8b133c5db848c89270f540a4849284c7204c32b424b8662092c13140b3894a02ca2c5c3ef143914b632284928a43169458e44e18ef213e42c5441d82c217c427043fb885e0ef61a2841c8653140c48e87f10a590c5e188830081a30ca41fd80d085ab293458a424f962a0c5c16a41a1962a22cc39e41878f4e184c0d04159962e2c3c4c8818682ab0054127864c82a71b541de414782b205540a981470d362264290465981521f5c27144378a2614521cacb1500ea0e52185c6590cbd084e1d18b1682ef10dc109830b02ed1ff658985490ff9046e108811a8f7f15243df4a5b95960a8c2684a5990b22ef44014a5780b2015451b849d137529560bd819484d3184c1344a53857a22cc20a49ad87aa26b2528c25302c5293618b824c807f03b401f80c6872712ec1c943e982920f541f44a4b862223d2524ca9316511b6636c85b6948f35542558a3e948b0bc44c54a13930a0bda4ffc3e507d62c9a4d6c339135916162c285249127284c064476989321da22bccb1904ca0ea41d040a7861a029a291c42b0666148a2bac5750af21fc473d41eb83d62c3a333c61313fd08be6e5822f1b6908660f382188b73144c1c9c9970b710a6644988910cce0e4c14c4a41855e0b9a51fcd5d130d131e587854d098e058251ecdd3131528ee1f883ef0c6e1a3a51cc98d0fda136251acdb51b9528ce0ff89629457142c26d44e98c1a13a24ccce6f08fa26620c3cb0f0f4e061a041c637010528a645b865485172c3c3cc85130515288e3cc851301b51abe24186ae905717ec415424d962a01ec217824c8b1317fc332427392fa09ca279c4f30b11288636787c0940b18f45024939894a196a45bc8371596148a358c8b3116e1e92130c2610d61207e3be84a50d7a25f44bd82750fa6178449c4127903e2c6a089c113024d01f6453807c943f058434685f48c5f18ec1ab44e18c5e138250ec331092519665e2865889f72c3c4cb84fa8ff702dc1b3893f02c91c6e3cb87fa815b1c6c05687128527048c09082929437) (ReplayFast.packedGroup 6 0x1f7e3ef85a895071f7c7a54a419daa3ba22ccced30b311d567698ee88adb1d542b6400b801615b22b5c7550ad52886005856a8b5b3e2c2d6454b9f16152a10dcf8b043526de7c685ac933b3e342a549879f1a086a433cae91639210e5488b1a8177018405d46ab92421aaa403ca151635102600984088c2f26dc58941498292185a3e2ca4116391cc606587c485c31ddc17044f189e22c5202cc05916350e161c28b148e4f2a9458a464d953a2c6a322c94b1635096e550825a8403017c100462b8c8a2c4a1e0c3c116350f6e5468b1282ef0f6c0bb44b190ce2c5a240c065100d0a7e14f88c0853b079c240418586d2265c45986c30eee1a0456587990a26061451086290e321c9c33b84b10946024c26981b5146218ac14e868c8443197c58d8b1906621774249806315062c3c0508615162e2b2c551830d0eee0fbc1108b0f0142220a110c8430872129427c897d05c2267433f873104b21932031ca830736374c58c8b0f16360fbc0868eb11cde197c58d8b190662177423e84931a8206443aa8ccb0196282c2b58e5b0582161c1958ec515062b8457287771ec23bbc58b8a61131618240318b0f0142220a031cf8b0442224c251863700c504360508b1b021a0d640a887a280c70cc476d8edd05d2224c064892f0806018c4c3865d023e0a3e1eb828e9507026458a8eaf162e120c5418a8f8d6e1e6429e8a80944f39bc23e8e5b0eaa121c6d3856d0582161c5058a269507197c58d8b19066217742498d4103221d547b08ccb0196282c6e9856b08fa396c7378b190582161c2828a27865629844c58609144d026658e830d055e1adc5418799013220d2541c911161d0e861d0839e8b731e6429e85b8944f3e347778ec50441261e76d8edd098624dc1ec465f8cbe2c6a0c0c181130d1c46388870f13b127ce195859689ef261418884f69233396c48c465f8cbe0cc458c40998aaa026232fc65f06c62c62144c9970511197e31b87770cbd0e8641b89f3074126c6409891090872c7442185a505620ab419788a5067e0d5a05dc069017525e673189991d7116f628884d88b7312c42de85b88f7f25b43df459b88fa39bc47089ef1e820b247978f8d1cc626643ae859b09063b14110496b894a0a34425464f87ae0f5432746099cb639bc23e8608928328c40b949199cc626622c1c985061220442c1475d90761d7448c45d799c2175c66f4913885624044d848c19cde274446047ad9cca39dc3d64901885622fa399cdbf0e6636f247ec06100c614ea469cb15047e13c2460c47d136516d62da86d489272c6c1f78331092507ae0b98a2703d522d64c08dd30d4922466e9852a845f282c1178a3c8777203c7c683ba90d321a458744f189e222d43b742e180c601ac170488584860e5a430cb1b10221a342e785e10be20f5c1ea864e9093002458d483f954622cc480481b815a0592194c3291d7106266ae81888fa328c432e47cf8d862c723e4c7e708c51f1e75889b28bab005c2ea45038a0624622dfc9791122212a223c549088d0bb658a88b305d9111e57485be844b111c1928224853f274414f47519cc61d423e2c4ab13011ef676788d28f2726044d0475194b623022cdceb10b351cee06f838e8e5f398c4078a5b152d0b8e58d834505c5197e2ff88ca8cb32c6c19c872e861f25ac7b0830e81032c3c04080eb01cd16ce40885b28b7f231c3a844d5932a13522cec40310c116466aa89e9064e2a3a2bcc7d7059915de4dc851f8f3e332a14fc9b3053e244a1c6c1fb11a9027e28f838d0672027c47e8b130a921b445408796813f2c5c4c68b13029a1df428f8b19071a0ce40a8863b162a22bc04f8b130a921b445408796813f148c41b809f0caa2a0c481451f96261df444244e3946e20fc385859102c90e361c68b1d16262ba44a244bf96320fb42bc438d8efa2c4a12ac8bf04a90e1603d879285db1ef458a41f794c2364c1784053897a014a098c70b02ca128c18540a982f60df202cc3d50719009e58b87ed119a0174013859d0709009e1c28b19004e01640988b17119a1fb458a81ef03ee332c53187551b4e0abc758842b1ba62c4c40885b31e5e3b1423e8e5b05920d147a08e6f0a3e1cec3e287c705ba243c0548ae9137a350465a8eef1ec2032c2338a0b090215ac3378db10582262c2bb88e1065626cc2c98ed310023b9c2d3880f0fbe3d247ac846b058e07b44b5830f08a63ccc1768ee31d9e3ae42818e771cc61a944af8d930a490e1653b8b130d9e1df43f7413196261b3c532877d0fdd016602c8a6914ca2c4c3be87ee80b32c4c58c8233162e1b3c5658058815316fc58a405982622c5c3f688cd0002252c1b28a15072e1a0458784bf00b209dc26c8867081e02a202cc1a500b2017402f8384871b05341e04385845a138c03f86ec84fb235c1e042338c6e027a10bc777109107de58b89970e11009e58c8027162618dc12b8b150ce209641e983450f2e297447683c70d4e1a4c52c87d0804f009c58a8b1303ee016402f827d15d215243a88b1683ef24c458787990c6e0d2a013c02703ee180458941f792620e6c587409982f60bda013cb1316320d14093863b0ce20f4c00086cf01322c641a280270ce20f4c000801305761b8c41b8b170fda085c53e8b0f122212fc17a840f0cb201fc0fb87cf070a137a0fbc1f7153e0e1426f4099914a))) (q (ReplayFast.packedGroup 6 0xacc41b80878f2e2c5c4c685490c6e151c1198a810ffe026c3f684b1058a1a0c3828129010d01d65898075074a15244b8881301650e961528b1d16262c5415789110c6e2c5403a8b13054a2c7458c82d70da20abc1fd842f068a106c41b89850f2e17d43be8617094a28dc2c1854105861e0414187d50c260e9433243c59ec20b421d2c0ad0e150e3e66581378a7a1e7c1c940b38efa18dc2528a3701660e3c09b870b10550e4e28485bb07250e562fa85b3056e1df431b84a5146e232c2f98781143e0a6c27384e30faa0b0c4c2891107362c3a152cb1300ea2c5c36785b305271e5c3be85710f020df20fdc1ff0bae224a0efc06900c22c5c565829b0a161a1c5ec82a48393119c292417785922c6203ac17700ea1b4458a8373163505de03a8b130d9d01d603a8b1302f61e5c54040d78d32035c3484075962a01d40bb8b13163a1df423885490c2d05de0bb8b1a831f2c54158839482ef01d458a843902ee172c58c417780ea3ac46c98cb50f7a366c2a780a305e215ac6aa8d41095608644d0817703f6269c105818506562c4c58c8b170efa18dc58a83d3094a0cc40ef81230cc61a6421c8531088e2c540f784ab1e5e3ac47778ec50b2620046e98a89118219cc407818e837710e42e58b18831f3d84270417780ea0f4c58a8b130c021df431b82330f2e07242d28b170ee215742528acb14b21a1c0b2866916320cc40ef882d052504764f28a5880eb2c6c03a8b1d06722c5436f811d04a20abc206814d0cb104766aa8cb51a8208646c987bd1b3612ac4d08b1b00ea2c7419c8eb108fa39bc72d854f014615ac17885730b0e0cac58a84391e5e369c4b781e90c122c4c3be86370f2e08cc3158dd31dde2a2448c8eb9162e3b147678599148220044078b190a621e247b0822080eb01d408e8b1b16322c5408a825107362c3c097805902b5047658c8eb11aaa32d46a082191b261ef46cd84ab134201d40fd847d1cde396c2a780a30ad60bc42b9858706562c6c4d38b131ba6235448c8eb9162a1df426081ef1dde0b243048f2f1ec2215c7a040759636047403a8b18823b2c6458987970c6e1df458d8331023a21643fd8902823b2c4c6c98cb50f7a366c6e984ab1aaa350410c8a891b4e25bc300839b19962c3c7b0854f01460bc44c58eb108fa39bc72d856b0ae6161c19588610b8e3ac448c8eb90c122c5c7778eb10a66290440782c91b26063a03acb131ba6369c65a839b046618045878ccb1dde3ac46aa8d930f7a366c6d88b1507aa11b4255853512323ae4198811d059209442a780a305e2262c3048f6108fa39bc72d856b0ae6161c1958f2f1e8205dc2f3815d00ea06ec0d28b17137a0cd20bbcb1502ee12ac21c83310b860e941ea8eb10a9e364c05187bd05e2262c3048f6108fa39bc72d856b0ae6161c1958d9b1aaa0f141f5867b064e2a2448c8eb9162e0b2476283ba8a6b2a2446a832703fe0812298c4c3137a240c1eb88be831f11f47978ec50b3214c440086eb0fbe3ccc5468703094e3d5429b85350986224c39981ff031d0eee7a08f2f1b26166476788011482169c407881d1eb2129c2298f330f120eec399899090c3364c2958a330859215e76285991d9e290428a47bd8a9e291a3b2c54708391c8e58e8acb0b1916f63398eaf0c1113867a08b191e5e0b24270446b93a2115a1cecb17159616f2133c26707390776767821d103a3d6423585970f122004799820f1e8a07720d6c91903591c2658c859b162d06d60da81648d030c4417b465f895625ba324c7bd094d17e623e883a88af11f44f7418f9cb63b1458b8e6f0956063a110cf2f04410eee75886eb0a622a2c2e3426184c228c40ed4049961e0284024435b8be22282172c3d305c90cd62cb84550a290b8676788fd12c9018e031860484433ccc11042d18b2619cc40083ba84c313742fc826111410b1e799820f15061c0c2d682d084433cbc541870308d6261c0f682c70b561f7c1648f3e80c7018c54741859cde11f42c3406396362c640318b15066217741108b1705c20f5c19a88b31546226c0c2433596362c641f78331163a115c322835b12290b8658c8b1b0662173a110cdd30cbe2c6458b8063162a120c7578b1b092600246a081911996032c19885dd1ec2289c4598aa3113608841eb818484432c6c58c83310b9d061658b84f904122184170826a80c72c6c58c806306620cd43b2840910ad0436095816481c71fb4384406380c61adc3d740999cb625e2031cb190d6e1ddc04c8ae515c2018c11080e3021a18dc324410d96360fbc0868b0e81c72c5c459800316360cc42ee86b709261ddc0c28acb161e028407680e30bf21c8c0e640e38caa08fc2078bd901c60e42110cb1b16320fbc58b8221021a0a9a2d4c6730a2b200440784e18b4e20742d68f5905a307b4235821a84432c5c110899700c6000c04c86b7061a1a043cc8acb0a2618a40b287e700f61454095893305660b42110cb1b16320fbc587810d161e3b146658eb100c6000c32f8b1b16320cc42ee84931a820b247a08f611dde3cbc58b82210142220a110cdd31cde11f472d81910196282c2b58a610ae6161c195898b0c12166440085a70b5a07b410d846b1eb2207440786730c3a130a031cb190132124c58b8063044222cc10b85a900ca128c4be84e08b532274565420f841e16a2546c20f1e95) (q (ReplayFast.packedGroup 6 0x1e2450b86ea83a71d740ab40d781ae021c58c81d3010e2c4c31b80d7040e1df40b6879683a72c4c3cb820705ae1b4454041578b32145442b86af0ce5035e6c98cb50f7a366c06b8b190502369c6d881570f4e0b2458d808707da2c7419c8eaf162a3cbc2a780a305e22c4c6e9853d032e262c0e9837b1639074e0e9877d06fa257c36586cd0aea2c5c762832b09063d8421d8e5b0ea2280c1398eef05090576368819f0f81055e06b8b19077a2c544be8b1b163a0ce40438b130c6e1df43cb81570a9209c431589f700fe0f3c0ae834d07ae19320abc0d716320a0458987970efa18dc6e98eaf196a153c6c980a30f7a0bc42b58ccb161e369c13e820b077a396c41c832b1b3636c458d808707da12ac58e833908562c547978d551dde2c5c76284830b2620041f082bb057229346a081d302ae257c732890b0ea23ae43398ecf101e1e247b0822087c3105c45889f6877b2c6421d808682bb0fd40ae86e481af2c6c0438b1907da0cc43178305077a280c58a8b1711662b2c252897d0c2a25ec3e9870b0cba1e143c586db14b2059406b887310c6212a1dec08708762c621c9c2cd0fa22ca2182c33107da2862175c8b3162d0a167a082d085030bac58e41878da6061a0e9cd5509cd055e6c98cb5043225bc0e940b3925a0592043cb1300eb01d404382b305022c5c1198075010e1d9c31b877d16321e5c0ab8b1d16360d14059823f0a9225b44c688af090227dc32a830502c902ce03a8b170502055c04382a70ece08cc11f820901660a12182c6dd123d0a1631b877d0bea25f446585f30b6208d44e287c285030a0458d8b1902ae2c740dd87b685032c5c0ab8b1d16362c641a281a3034a28641ee89e50782053436882a70f2e1df40dd862b030624441c48285105109f66c98cb50f7a366c6d8854f01460bc44d381e9086a16120ddc3dd04f906ce373881a80db01b423440878c6e01d458b848302ae2c742158f2f1cde364c65a87bd1b36153c05182f10ad6355458d83390366396c23e85730b0e3d843cb8b1905920a046d38db1010e055c58e8339085623dc1ea8304810f3504255877d043206ec47089ef010e396c7378d55196a086423e854f1b26028c3de82f10ad615cc2c381571b361b443158dd31dde2a24384408785ae1ac445b8eaf0c123b147a080871dde0b42182cb1d09be0efc1bb88d7083506ce65a8d930f7a01d40ab8b1716362c747628b191b360ce41408da71b620c142558d551a8208644b782330efa0a9c215879707a6120c3b88a5903660e4c2a4898d115e27dc51443939cde364c2a780a30f7a0bc46cd8b1d06720a046d38db11aaa08640dd89d10ad6082c0c2845705923d847978eef12623abc46082d11e810c9e3b88a590ca90c1658e833907a60efc215815513aa235c4fe41b39ba6257a0abc0751626055c58b81b304122b2c459897d0f2e2c6c01385ed143e184c0e382330d3a185432a867f10d61d5a0d9cb13162e01d456588b30f2e06cc29e85b90a26265c1c982330ced06ce03a8b130bea2c5c1048471036506ee4d38a8703d106ce6658dd31d8a01d458b848302ae11f47378cb50a9e364c05187bd05e215ac72d85730b0e262c47089ef0b262c4c58c82c91e5e111c77782a71ec22c6c6cd8d5509563d0428a83050b79055e58981bb046601d43008b17054e22cc56581b302ae1e5c31b86150a763b144988eaf1dde355465a8d41043212ac66584831cde364c3de8d9b0a9e028c1788dd314ba065c4c58a890b0e274422b88c10b2619cc407821f064e3d0458c8f6116363cbc21682c9103a3ae42d38f590c910c9e3b385a302c906ee58d807516261b3c58b88b3159606cc0ab81bb16320d1450c83f107ba0f0446b8637153e0a9c3cb871715d224c448885a3130a104c11981c194b205920ddcb1b11ee055421581710cb2179c58c88d7034a0ddc1de41b38f2e14f42dc8513132e0e4c119867682af332c2708ccb00ea2c4c58b82090d9e1e5c540854508e22c4c03a8b17054e12ac65a854f1b26028c3de8dd3032e0bc44c5818516360f742418d9b1aaa06ec0908eaf16320cac1e0833107c2055c0d98a890a6a0c9c6d887f903fe07046d344e19a8201d45898b1704121b3c3cb8a810a8a11c47378cb50a9e364c05187bd05e2374c4c58d9b0956355410c8a8913a2065c0c2845716261804777879700ea18dc58b82a70d9e1df43a98233159622cc58d8f6107a61dc458c8a59059210b42fc86150c4a13841634471953e16d21f0cb1b0d9e1e5c58c833107c23abc460859708e1139e6a084ab14f513862ae85ae89830e5c58d83d511ae0f02238c2c91e5e3d8431b871715d23bbc7a085151d8a19ca237c7ad1d710dc619880030d76100c48183f307ae0dc2236c2590d4d10d62eb8a32885b0f4c1988e6f1b261eb42168ce119be11b408080ff104610cc21a846e88db0f4c3fc81ff14a21672206c7f903fe244a1f5c23f0ab10b1e7978b171d8a120c2c986731d9e20044078789058d074e0e9806510c10c1623e8f2f074a0b2428a8a89060a19ca1d2c331087208641938d410ff207fc1ea8254860b246441d42b38fb628dc4bd42a591820b4203ac075163502ce4988b1c80eb01d458b82a680eb2c641528b1d16262c5403a89310a9202cc3688797150102ce58a82a5163a01d44988b13163a0d142178415060a) (ReplayFast.packedGroup 6 0x286450789028123063c5898b1b01220afc58b409186e6158458b4079962a13e44be889f00f218cc28c8241013a08ec11b4079962a08fc4be84f90c32059413a8a52806f12943c38b150fea0a0c44d84f912fa114404885d300f2240c01b876f027e0a120fdc4f9047e07ea0eacb150666112c0ea8a44811f1de458a828309f225f424d8aa308a21db4047835a857f16cc2fa84890536245c50f42a98a161c9430f428585521b1c52781da85072c544be82ec84fb223c12f842309e509c658a823f04e208d452986bf04eb10f44824271962a13e44be889f0c3a1afc10485170f96287a135c63b0e2d07ee3e9883e83d3063c58987790d6e18dc3cb84ce832732d43de85911302338466f87f90ba2064a0efc9a31481077676285988393235c3a6418f96322c4c0c78b1b06f60d141b18074835b08040b04199946e0b0c14187cd1375063e06b818f05662c520c7cb1b06e6035c0c782b31629063e5898b1701ae111c157839481fb17741988b1a81c72c5c4cb88cd01c503de58a8257031d035e58d80d701322c6419883d30b9d026658c80fd01ae026424980f682af052458d40f796261e6407b8b130a7a2c74157877d06661e944fb863b06c903de58a881f07ae03dc58d410d95960a6c0ef810c81fb0e6c04cc099163502ae3cb85f507c1026658c80d70e722c5c58c8099162602ac762848308fa035c0048e6f1cb632d42a78d9304fa028c6a081e705e215cc2c3850503d223844f785931b36369c6d88b1d07de2c3c11284a512fa1df41ef842b0662332c7978f6106923abc304867303fa03dc1eb83cb07a218d413a89bb04b21f4c4e78123131e0db477789510752203c29289dd044226940d640f78662173a04cc0d71632124c58b8f6101ae2c6407e81990b1618ec04c8b130156035c00481571d5e32d42a78d93014635040f382f116323d8407e81990b16374c4c58609029e05442238eef090611f47378e5b04fa15cc2c3832b05923cbc4428da7039224647628f4103b9026658980ab01ae00240ab8eaf196a153c6c980a31a82079c1788dd3131618240cc84471dde120c459847d1cde396c13e85730b0e0cac07a877d19962c3c58c82c91e5e1b3c3af87eb0e2e045c3cd8f41146203dc04c833483332c4c05580d7094a25f43be83df07ae09d42f081fb0cba151415b86750e2d03f606b8b1907de0cc426f8b1315ca111c7778f6108fa02ac06b80091cde396c65a854f1b2609f40518d4103ce0bc42b9858702ae3abc19584a512fa1df41ef80f51632332c16483d707960f4431a82750fa617b40fd80df02f6119c6e9819913160d3430489191d7209ac07e8645058d03f61648f2f0906165c4008455101e1f7c587847d1b26106418e83251d8a0b1c1018271072e14bc6d3828481ef338466f88b301ee03f42ec83e30b3a076c549846c850b197c295426b916612944be82a90d8a16fc13583eb09ea17345244157962e0afc58980ab01ae2c6419881570c760b740ab863b17a2002419881ef004e0a142e742dd851a173a15fcb130efa2512146c77d094a25f41eb863503f623c408b86d4850b12944be877d07be0f5c31a81fb137619743e988f30f021d6415f80c30679055e1f7833106ad02ae58c80d70e72035c5898b19162a02ac1988b1d055e10e41f784a50efa0dcc0d282e71412280c32d8123142a17041bf89fa8157035c58c8493162e350458984471dde374c7628285051a3cbc58c82c91d62396c65a854f1b2609f405181e705e215cc4c588390656035c1988b1505ba02ac0a8814f04620eec7b0860902ae3d021ddc77d040e284c1fb428d9632035c1f78358850b2c6406b83ef0662280c25280d716322c4c58a877d161e111c05583f50c76037c7588d411ba607bc6d381c90d9e0a1448c8eb9196a153c6c980a303ce0bc44c58e5b0ea20b747628f6104fa15cc41c832b1dde0cc466582c90b9e0a343ce846703320eea142c20705020a121fac3ef06b102ae16e8b130efa2c5458c80d707de0cc4587817b16a602ac20d814f0c7608c450183f48837035c58c83ef06b10b767628f611d62396c65a854f1b2609f40518d4103ce0bc42b98dd3131620e41958b13088e3bbc3be84a5162a10e458c80d707de0cc46658b0f05923cbc5ef88151022173c504835714060adc1e583d101be196c0a8814f024608c44d88985108e096416e898f137a164c400841b16261df40bd86168837106419083250c122544339834d101e24643ef8eb91d9e1e247998a8d0e06129c229441990260bd2209c33912290d263be897d094a0f7c58e8339055e060c2e7883707ae18d413a87d311e6236c2f0845101be1974359834887eb23a41fa41fb92fa0f5c31a80df0cba1f4c20c4099869a02620abc59919962c3c65a8157123214540fd834c87ef0fdc501862f07eb129439d43e182c2026c309833c8287008c3508142877b0f4c2ce434d9b2635040f38d9b0332364c2558a88850b0ebc23041e99b26332c0658d9b1b4e36c465a854f01460bc458789a703d210d429241c99b26332c0658d9b1b622c3c65a81c911aa257c002820503fe14920e4c0cb1b3632d46d888d512be1ccc0e441dd9d720772140cae906420cb20eec45503b909f6051856a84e712f434a41fb83f619ca0c7c309031d09c67a08f2f1d763b3c520880f103a3d6425384531e66))))) (q (q (q (ReplayFast.packedGroup 6 0x1de401b86d11cb62c641a2836314321ef450581f7045e15cc41c83d50cb201642f4826b1ba6233c4e08ccb0a821e040558175068a0abc15f8353071217044c1417583261a942cd8a770dde250a09cc3d50ee2026403a80370da22c4c58b80d516320d1415784290e820aa430e83d50f2e1de432b81078bd21d4c2ae40d5962e01d458980370da22c7406a8b1b006e1b4403a8b17163a2b2c1548b130c3a121c65a854f1b4e15b404c847d1cde396c6e982c10b0e04e429e8ccb02ea0cac4f78eb111c2041c4c585d70d5a29840c08a0a82eb2c4c09c853d19962c747b08dd31e82026458b80750c3a00dc36882bf16320b247978797088e3bbc3bc8175162604e429e8ccb163a3d846e98f4101322c5c58c8075057e0b2479782a7088e3bbc2438da71cde396c65a854f0926064c3de8db10d4a282c0fb89a71cc623840e941758c6e0f6c3bd8ae502023b1412a40d5962a15844be84f90e46126c1048aa31636068419f876d01aa031432781b1035e0daa09cc075163a2c4c3cb8a24820f25f40fd40bf87aa0cc41b54099996a153c0838d4103ce282c2b5809900ea182c0bd87ab19962c3c3c384a509f225f401b8e5b017e2c4c5038b1b1ec23bbc004820706422c5c76288b11aaa3abc2b088eb09060ae420884ab042e0864797889f08ca1cc4233866f0ae628f441c832b0b26200409c8a1d034d04e610c81e71b4e22d424385271cc61d44339880f04421e247678eb91122246a05fc09900ea2c7408387ab161e2c6c5898a07064202fa083cb1b05da2c6204cc07516261de458a82070c6e270203acb17006e1b4458980750a921e5c540407581ae01d41598b1480eb2c6404c8b1b068a00dc1578b130f2e035c36882a70bea24444c2810700ea0d8c252877d150215040cc4107840e2a0204ccb1301ae00dc3688b1d0b660a4a03ccb1d058a134201bcb1b162600dc03c8b1d088e2c5a01bc079163a2c4c14b8ae115ca04e41638099163200dc0ba8b16806f00dc2498b17162a13e458e8aa312fa1e5c2fa86c30ef2082439188b30eda1dbc3208613018a071c08381cc806f00dc58b4107820e1aaa0bac2c701322c6419882c91e8201e458e8b131ec2062c09c847d1cde3cbc7778e5b196a153c0ba83d509261ef4505856b1ba60b6c1608ccb0b0e064c337898b11c227bc1388b1902ea08c40c542718d4a398c0e94231822a08c20bac079163a2c4c1638b1905923d0414b8f6115c22b9409c80990ef23cbc77782170c6e04040ba8dd30736332c762825588fa39bc72d8cb50a9e2374505856b03ee15cc2c3898b11c227bc6a08b1d0b2608ec28a86a50ce60a7430485d704e2119a0bac079163a2c4c16380990ef218dc58c829715c22b940c587751ba627041cd8ccb01fe262c09c847d1cde32d42a788dd141615ac72d82c10b0e23844f78b13058e02643bc8079163a0a5c5728ae1042e18dc08084ab1a822c641648f411ec23cbc7778ec50b2608ec28a86730c123ac413a82891aa903fe65a854f11ba282c2528d41066219bc07f829c8203129476d8edd098624bc49b869d0966225426985d3072503fe6708cdf0ff207fc21c810101fe17642ed82550e1a05d41c94037962a01e458e88b315462c4c10b8637006d0b6e36182db132e12ec467878f0a5a1fb440885fc84e309c47584231825e08c2174cb1905923d0479781dd0a2a19cc17484c308720dc214bc079163a2c4c16380990ef22512144cb1307de0b1c1988099162e01e458e86c30e46280c08b418b854e2c5a03ec3d50ef22c3c29e879f16320cc40a4807d07e214b40b6407d961e12ec3cf853d05b6265c14487e70fda17b403e413980f22c7458982c70132062c19080bf060a2c6205fc7970d861de410b84a50c6e02a419682f5052e2c542d28aa309f2126c00486bd0ede04e422886ed017e184c2f5418b858e026458787ab00f22c4c1638099163a2c540c583051631062e587853d0ef21b0c3cc82170c0602a41968b17081e062c2a18513159607c425a88cd14ea1072176c3ed06622862173cb1d041211c216ecb1d153e1b520e9cec5162e26640e94231866201641ea8121087228640ad82310b820de422e42c7962601e458e8b170bea16cc15b8292858b2fb426640cd919a033414d42858a8e1e1c4c6881309da071412f8657058a2e943f6826f02c21d9406283f2832732d46aa83a5032509d63d58ccb196a075c56585d7048107ee0fd816484e325f40fd42418f0e13e44be88b308a207ec35981648477396c73788e11cc624640e941e98c2208fa0c7c2f5065a1694265407980f2063c5898217162e18742608b188123182c58a4079831e07a45898b1b162e08ec048854300f2009c53b85f5083908ee0488b1b03d229e4589818f162e0ce42a087611632027415784290e2a07a45898091031e2c6c58b87590a821d8403c80270f02151453b83e10dde250a04ecb150fea26b4047407981222c4c0c7877900f2081c31b879702d9022658a828309f225f404440918122141458c4091831e2c4c58d8b1706e62c54241849b1d5e024479783391cb632d42a78da7090e15b403c8e6f08fa09c42eb84a10d5a16e43df8ccb1dde06046e98a0b058229842c3898b0656182458c8f4105923b141e24079831e2c543058b1916262c6c45882bd067218dc3cb818f0d6e2c5c3bc83ed00f2) (q (ReplayFast.packedGroup 6 0x1a7430841e98f4e1a4c0f440b390fe02ca09eceaf0ea21bf47578b150ce61d54170813c851b128c34e865104f90a264dc81e6823f18dc26189bd09461a7408f865d07560a3a142cb0f1326275a13ec4a3137d09d63d3872884e71e54167427193d235546a084ab1372254a135c6fd19962354065862c84b70e8c21b42558946134a089c4a90bce044a120c80f12ca3b3c3c4821f0b0216ac0cc81ed043605de0d88176847712ac0f342378efa15242a3809b0c2d01b604d806d02c108c642081b0844b20740d8422183a2288210cca391441050e0c48a388037047c00f801b0806050a0f3c793071a29bc4af41858ce6077c24181e682ab055445e8184840f39bc2374201866608da0ffc23f0d521aaa0fdc47306523b3a0f3ceb112c901d603a82a7162d075e7aa81d68287006c00f814283bb0034204418993d2298c0c441d79eb611d20e9cf590a9507367ac899c83633d6450041af9cca296a0d3cf61136d06667b085ac83273d8429c418b93de16620c2c58f0b310606195859882fb27bc2c9417593de165a0aac58f0b2d04e64c0866e821b06340be8272820f043458b410188e22c7207fc2ed1635035e2098b1c81ab00442ea40bf87fa089202dc05b040102261058184810f065c0c24075963200dc21d80bf011201d401b893101aa271c04340d580ea022401b8931017e2c64171863b16262ba43fe40bf962601d4044803712621df42a487970c6e2c644fb82d6817722bc4754089962602fc3cb8cb50a9e1ef4505856b1aaa2c6403a8b1b068a3d847578b151e8200dc6e98b171d8a120c104863701aa02fc03a8b1b0c6e2c5c3cb8b150efa08cc06b84f90d6e2acc4e085ff0ea6151405d8089162a0af45f08235126a184c22181c70fb21c2a044c5a302ca1c2c259823d0111035e05f8b19006e10ec04340d59e5e035c164843b07a61adc3bc89c1119e221c20687170a8a332c77785910cde262c1058185065603540b8842b16360d140aa88f7083e01641bb8983064503566a084ab0272075c15240bf96362c6401b8075068a1772059c87d0d1502a60598b14813b24844c48977089d02463c0885480eb01d401b8b1901222c6421d8036812303f40434075806e2c6c06a8b1907a61dc40558b130c6e2c74361877900ea2c5455184f9162e2b2c3cb8a59015203fa03acdd3006e2c6c06a8eef1ec202fc5898b1d0d862c5c7a08b19196a153c18489110b4a0ab4158809d199605246a088dd0c6e12ac505856b02ea355410c87310cde262c1058091067e0b2421d83d304ae0614252877107160604797818b00ea18dc7628779163a1b0c56587970f5e29643bd810715ca1954080418b996a00dc0eb87f903fe0ef20c0c9cd13862832080ceb11182077408085a8812300dc58d83d301aa2c6458b8b13017e1dc41848911055a0ac40a484a506621de431b8175163a16943618acb0f2e1ebc30b8269065e1dec0838ae50f022a54172825b0fda0eb4091868306c20244331892b059905d601b8b1b114a0f4c1e0414996360f742f383c081ff22cc30a8233047e1894207894681ab2c745898447162d02fe5898b0f163a1b0c04e40ab96360cc42ee409d8a7a1e7c5404099963a23344da832e81131e1c044409194b213a40b2408f8d361a7c24b40898d3a127c2c440759cde11aa01bc0370122067c58d8b19163a022458b8b1300ea00dc10b808f162601d4044821701322c5c58e807d163208c4048408f962a15844be81a1036206bc05f4089812200dc0cf8b1b16322c5c03a8b130ef200dc58e85f5011202ac58c8b1b00ea035439b833109562c4c31b8cb511ba350404c85f5162e2c742238eef1ec21de401b86d11ba63b145658617030215045028613013a1fec4018d5504823ac423e8e6f196a153c505856b1cb60b042c3832b04320ba44c083f90c11022658a8561011225f427c8aa30a8206843b683310c82023c09083d503620daa055c09908fa39bc65a854f01aa2374505856b1cb6374c1608587163a0e6c6658b1901222c6c58b8b1301561dd403a873706620b2479784ab0c6e35042238eef1ec23d043bc80370da23b143cb89450ef62b9408080ff131623844f7823b0b26145433986091d6209d414685cf1aa9035658b8b1301322c7458d8b19012201d4118807c81572c5c03a8b130ef2026458788e70a7a09f43f384ac81232c5c03a8b130c3a024204ec68d0b9e0f5c502409181223bbc04c8b1701aa3d8403a80ab0ac23cbc58a84831d5e121c65a854f1b4e15b401b8e5b16323d04164814916262c6c58b807501562c54104809901aa009c45985ed013905260ba8b1905923d047778f6116363cbc23e8e6f1cb6153c0a48dd30f7a0b0411785870c120cac76282d082eb237450581f7045e15cc41c860906563b14168409180ea02ac5898549012102ae58d807501322c4c58b80d501561cdc1578037196a23742a78487045e396c6d3856d141607dc2b9883902ea062c7b087790f2e1b4431b8811067210a43a082a9050a3bbc2558d4116321c2445a82191aaa0fbc2468a03140a1e020c5c5f50ef2060402d813912890606408829b122e1a320bac6370da20ce415784290e820aa430e87790f2e1d4c12f855d12d61fec32b4139804e29dc20e40ab813204e47b088131dde20445898b1701aa1e5c1538075090e32d42a78da70ada) (ReplayFast.packedGroup 6 0xb243db821d0da23b3c511826b12c90a464bd8b1485171df449c4285859624a4414860f121909465878a2305150936137824d050e22941e4422d8336256446488c50bc21df43f541b3963a191458c419b8a922c4a069c7050e0e12c204bc027056d01de0cd8340807310bc1578740805f03b43dd4015962600bc58e8ae9002a2c3c04b853e805f06cc00a8b0f0f3e155403b8039050a00bc1a28b18805f00bc06784bb13261e7c2aa80d3097619042f687e305222c5a069c5e3101a25743f180d30329033e1f88a1880730dec58c402f8a1e2c5a00ac07704ee01d405081b9163a18141088015162a0c3415787b90e8a10bc03d822d162e1444017882f02b61b441288001091d00be0a68039019e00ba00ac07503722c74050807704ee0a6400a82b511ae01c42f342b586d62c6214ccb170a920f0a0dcc447162d025e04b88c7162d025e04b86d10fca06e44578b1683730c0c58a409780ee025c58b88c50bda1e5c4ad407780ee2c5c2238b1c81af04840dc40778cb2052c0a680750c0a0b942f38001002a035c03b8b190aae221414c40d78cb201d430282e50bce0054000833911ae1e5c3d280d703061b4441b85f713b629aa14cc6130d9e0d24535403f814200fa128c015130506ce39c8b18820b01d407680eb13be10cc35d404b80960e12081c8b31139030611f8b0f0caa2764207835280cf04140ed401580ea004400a838f163a10045898a1900ce03041f68b1881832c5c58e82b9163a0b540088015163a100450c83f1030620dc4c688af0182004400a8b1d080228641f883dd0bd223fc0c1883700022c6422585f50f2e026c37340c184c6249c5154067871e2c74008801508022c4c50c83f1002e000458b80c1162a25a44578067071e2c740088015080228641f68b1880cf26344098243030620dc08187db109e2c641a3844b0cd21e5c32a80670c1a0b4404d857f0f6206ca081c011002a2c7420080170486060c47b8377163103060088015071e2c742008a19002e06a442f82510da22dcc06083ed16310306000838f0022005458e84011626286441b82b507e22c4c5738ae307ae28b42e785e90f2e1ba4315839304c62634285861f0d0e1cd405e8299020603044a486f8856b0ad41f880170f2e2c641a38389105209641ca8797102626345738ae30a161a1c30f894914e10e5613186e70f62036a1c9c3ed16310e3e5748b12871b023c58a87d908b615e2170c63702ca1c2c25982e1038d0e2e5878b170a261cf404d857e86ff0c54423405f80be199a1bcc7ed14f90dce12f87c886e32c5c28985950fee136a13ac23f04e90db6306871d01f21a521b5c3d507810c664d8831905850da630a8700823b19fc03288ad02ca0f5c3fd811c86b720dc565852316310d4e13b850b07ce1daa191c7970e520c8c32a434d95a2135217fcb1d069214a20f8c2af061a1e5c36783490c96220c58b8b0f0c6e05ec2898a5514f207c2031c06300e907c617f8911081e07c21a4cacb162d0a260658d5509560a2219ec0a305e212ac51f433595d22c4a199c7330dc2258c12f84a30d3a267a197c7330dc219fa0f5ca43145e07aa195c63714b10ca606584931a810c8e5658b16848339bc120430f8ada15ac2438d9301450c2672d8dd304320b0451c82c91e5e0bc44c58839045220042d3819903da086c0d8881d101e19cc304875101fe079c6a082f48483396c2c38240860b2c4c570877f0fdd0bb617689e883f7396c0fd42f593720bb61a58cca85cb10ac48e426f962a0c341c2405191ee0144487406380c62c4a134c3390f49035e21580d683af20740eb4111962e04441534187961e12ec27d8551132e1e7c0138187098d044658c8b1300c6355424383051b4e002c58b82f51e5e0bb424182690d6e3b1423e8e6f0c0a3bbc6e983091cb60b042c38111055220dc3e28eaf04522004172880f0ce618244c58a61071e050a088c30908fa39bc58980631aaa121c1828da70016374c72d82c10b0e2c5c30e82f51e5e0bb424182690d6e3b143028eef02221814050888282233abc114880105ca203c3398609131629840a18ccb132e12ec1b484f912fa16e43c78619022209ba184cb171626018c182861d05da1e5c35b8605014205c416389e30c6e0fc415e88a9106a29642af8518860b2c64134850485eb2c5c2b086050142220a176c6050142220c58a42699626009c3cb83db144a29dc13487808327259440e81b11d9e222c0c942e991420b3449f808e83ab0fb419c81d514060a3214bc29f0fe226ca10ec1fd043908ae6aa829683af073437a81d681a308ac06842db9246118a0ebc1d705b5083e3a886fd0ce625944078ecf041d0b9658c8f4105920ba2107c789041d06ee0dd8b1a843b169c10e82e485c328ec318420f843e160410782e085d3169c172c81d05c3069c17042e38b020b920c9c19305c50b960d886f503263d54171c30f03d90b860d882db930e07b2168c64310110b3e11f85c903b50afe46382be858f103c4c684fe858b103c3124275881e2062120c6fd08fa08a43048673048106d64b488130bdd04fe58b8b0f098a1e9c25d8513132e09d42f289d90cee04ac49089250d3a19ac52c8a4f036a19f409f865c857f169432942b196360f341f284de836b17140da42a58fce1f7214ec513159619da14bcd4115350a4e4c68906851f))) (q (ReplayFast.packedGroup 6 0x203c3ef805b04b200cc0138f2f01623bbc58b8b1509063b1475780071a822a146e9800d00c6364c0c880a303ee021c1148801059202f44c586090ce6203c3ef8da70c5a11f472d8e6f0e66235437e89651d9e1e241718f40806705940018f4105c61e2476789650dfa23543b18203079600ca02dc0271e5e02c47778b17162a120c7628eaf0ce2001c45486151a822a146e9800d00c6364c0c880a303ee021c1148801059202f44c586090ce6203c3ef8da70c5a0ce423e8e5b1cde016c39988d50dfa3d040c9405b87de05942518a03122226141614027801a2c5c05e802701a22c54338807501422c4c1a487db02ae17844a5808d01c226144d8825d0caa17ec02d857d14ae0582070ca370fb60d2416180af093a06b432a408d881e28dc3ed8a9f05f6106427b81ad011902f603a80b1001a02f458c40d1962e2c541048b12817b028401d834f048d02e61a28362815f28dc05740b1866a2c4c367819b0f2e1472006c00d162501de58b8b0f0aaa0942006c0b11632003421d8ae906f618dc53c8797067201d41a4872903e22c5430a813f0642028418a811d10e221bc42c8322801b18dc0588a79162e1e5c19c8075001a0f4c12783c704de216405082c70645003600387970c6e0bb46d3800d00ea04446c9862d0e52355410c8dd3147207dc4c580891cde12ac0588ae91dde2c641648f411d8a2c5c7978e5b030e11f447080a100ee39bc72d88e108fa01d477782c91d8a2c5c19c8f2f07aa243c47b8051120209641d689bd02fa20042d3888308fa396c7378ec5162e2c5475786150c12097c339880f05c61e2476789650dfa23544ee87e705b501de6a0804f0dfa140c0c588010b4e01dc050888280ef2c54757813d12ca203c767807681631e5c36786370e2d01de03b82e2814f103c4c6847a812f2c5c1a482750ca9003658b8075012e2c5400680a7001a2c4c3cb8075012e2c5436782af0ae2192c01387811501029e310817b135d0036589863715d2066c006409796261b3c04b86170ee61e5c28e8a7715ca2ba411986710ae20d2458b8621014e1f6c51b84910b62144426489d9047e237c057c4a30585029e03a80a10c2a2c5c11986cf16320c141a286370f2e19c41a482c713c60c8c454840b10b20b84521860f0d91025e58b85710b661e02003c007163101de3c48483162d003e0078011014d013e5428d551ba62c4c14481e719961e7c17a400d96261b3c3cb8194800f2c4c03a8007162e025c40b8b15001a066c57483c2801b001c04b80b1162601d440b8637162e192c47a8411130a003410b81d4801b02f41e58007068a0fb404b80b100ea280c47a83130c9610444518321066e028418d8b13102e2c5431b8b170276112c0688897111209f403b8295009e02e404b800700ea192c4518321066e028418d844b01a223d418980bd0796222403b8295009e059c20881bd06be2c4c1a28817162a002431b80b107da280c44b827d130a2c5c09d807f015e227c0708121124e09e411f870b1086088c07482770db2003458b8b1314d2299c52f8a6508f20d0c2d0854d0f6a1362006c76d0dae0d0c303800d0b3e1d6a090cb1516261dbc2248a6914ce297c53287cb08f20e042a6860f111902e60df878d0172198407086990d82227205ec66d000d02c65898075068a06e41ea81c90c95025e1cd8b0e811702f41c3400780ea001c050839b161d003653b8a7f08f1001e003839b161d001e1428075000e0c7418382f8800f01d43ba8007042a0a4a003c1f9162618dc0f78b150ce2067c03a842b162e04440de817f0242022c58983450896067c37182bb1146003403a842b022201dc0ad8167012e06f4090817f162e07e40f78b150ce202c41a2844b00ea10ac08881ef162a19c45898ae515c229945078007074e09e42b1876e816302c458986370f2e133c13f870e816308344ec834881170a1c5728ae114ca29b43a7866101161a7c34d869903b627641c180b1058a0c52143c0750222067c2158b13068a112c37182bb114601dc0ad8167012e18dc3cb8716841b2c4c31b892712461c2c10687490aca198a106cb130c6e1c5a0fccb130c6e1dd40f78b150ce2067c142807508960d141438ae515c22994088842b042a07e41eb820d063a0c1c17c420d8526137c00383a704f21dbc03f879711f2070a0fcc19f00ea0854215828502221dd4106817f03e607e4148831d060e0be2106c4c1162618dc1454007833e10ac3ba821507ca2c5c58a8291041a001c03f876f1462076a149c1f303f20a461a2870d13fe137a143cb130c6e1244143877d0a350a1e5898027056d0a16589819b15d207bc58a83c3162d0036006801700222212006c00d029e0d92006c285001a2212142c8a506c9004e03a800d00260294123426f961e2c5c0718440805f00bc587426b868a0f4c489424d87e20c7a116c293162d06ce0318b1d162606cc58c83ef162e08b41a28015140609ac58e8b19068a0fbc5018b1303662c5c116830d085e01ec16b81a5034609341b285cf02a20a1416f8259050e25ea126c1b3163a09bc58c830d04b20d141f78a0305ae0694126845e84d72c5400485cf11da374c409898d030620dc58e8b190896369c58a8eaf12d2120c7378ec51e8211f46a081911b26028c2b58e5b0d8a0b0432a832f0b0e28d4114898b0c1219cc14887db1e5e) (q (ReplayFast.packedGroup 6 0x29640378a43113218ac069809a800f019c00382ad162a2124589400780ce013415c82ad007a00a458a8eaf000e2c62014c0291625001e58985dd1ba6018c6c9833b1a820644051800101260bc479788671dde3b1458b84831cde11f472d856b0582161c11488010592001a049c0cb02a6332a01acb17113a0302014c06706760ae41288029055a00f401a803d0bba019a01acb1504f60bfc1f883570ff6045c1d7402980ce00f42ee8035009a031421e80671636101415c8b13162e0ab458a803d0002094408e8029006a0134062843d00ce2c6c202803d05720ab458a8b130b9e0f5c0bf809d162d00a6014809304121782049cb1504f6083421f85cf07ae030c05e8b1701be128c04980d10615037e2e783d7162a05fc58b877d094a25f44bd80df11de1862003cf410b4e374c0cc898b03da182411880068127024c4c483d8813b02c406180bd000208243be84a512f617b43e980df0276059404e83d8823b00d402680c5087a019c58d8405007a0ab458a8b130b9e0f5c58b80010d8a047425282090efa17b406f411d855a2c5415c817f00ea083413a8251115a253432a40c5962618dc12882b9009a019c19d803d0b9e0f5c1568b1500c6000413a80c50efa129406f40c587ae2c5c41988670daa025c13e80c5039d034658b80c504121a3204bc17f02ca1f4c04b406780ce18dc5894067855a2c5415c817f00ea083458b803d04ea094403383f114b20344207898d132a262403882f912fe087413f823f0cfe09e44ec40d1962a05fc1f88a59041a09fc312406796360ab458a82b902fe083458b803d0002094450c84df07ae0f4c13f80d1081e22a4312870b0966296436284a304fa219440a865d00ce06f435c80c50d190346128803d05720ab458a807504ea0c5410e817f041a2c5c000811d102a0344140817f041a12cc52c84a3120621ac43282c300ce140447184cc850308fc32a89d910d626544c4827884ff08cc589427990da0e0c34880bd01860b3210ec17f041a2c5c3068613023a1a3428889d9047e296443588650379051608e886f0ca904ee32e866307ae048c09d404d80ea0ab458a82b9104e2c5c01e800104a2013458d85cf16260f5c0bf89f105ba22e405c8b1907d205141f780710c5e22a410482e709321df43b489bb01be27240b286890d4d051615682b3162901361568b150572209c106800104a2013406884d713da13bc0d640d991721e5c05c868f01b207fa026c8150099019e454870b162e05040338b170f2a05145de8691148621943644067889a1cac2f2868f02ca293c43284d300ce1402026c4b9007a0ab458a863916362c5c15c804d16260c4425c803d055a2c5413c86390572083458b827504a227d44f88a4b049e0a940bf880b07e22864271874f0bbd01360268b1314321e5c1f88b1901b20fb413f404d946e1274026821c84ff1b1c0bf825e84f30a9c58b415396261e640a985e1029d09d603a80a102f6188458b426f9a820a22134c00703d9068e0d1824284a30af4290424f881e255417c421b88762c62003c21b000e261a02dc00700b50236003808c806700cc58e4247963a1a744c28a9f071a11da04bc0971639013e0278b1c844709bc58e421d86d22c720d9c0070365040e0818b1c841f0c8c58e41d7800e075a106c3491639080e1828b1c83f30bb458e41f5800e08720f8c007041d07be1848b1c83ab0afc58e41cd853a2c720d3c007034d072e00381cc83930a0458e4107820e2c72071c0e3163906fe1758b1c837b0e7458e41b9888e2c720d6c727163906a62d98b1c83432a1458e4195876e2c720c9c6ed1639054e0a98b1c830f068458e4183800e105a0bfc615163905b62758b1c82af001c3db415189d62c7207ac0f51639053e1a58b1c827f001c16b413d800e141209dc1f5163904de2b88b1c8243001c0d440e9800e060a070c39b1639036e14d8b1c81a30a8c58e40cd82da2c72061ca93163902fe0e58b1c817b2a6458e40b995c22c72058cae5163902965e88b1c811b09a458e408b9a82374c5898289026e332a02dc08b00b610ac58e408b86722c7202dcb1d0556105458b807100b60fc40b8405b963a2c4c31b805b163101c64cb8407058d016e1578b15057a20dc589864514b208cc32a400d801a2c5a019cb130aee0bd2014c79b0699009e587850701161c62003c00716350036762848312c1001e0038349001a009c5878b130f322c6436780b1011a23640318075014a01c413b89eb01b61c4c02d8033162a0ed40d281690c760fbc3388b1714fa038c44e89970c1e0584001866b010a0e6421580c30806198c3c6802881630034046815111b2053c5898033162a2c641f78345004e2c3c3cc86cf06922c5c53e85130c1e27ac1cc882906ba137a053cb0f11022c5a046c00d16320fbc1a2835680b7003405c8b18806701d40198027161e001c58987990d9e0d2458b8513132e13ec3f484b714f203340ca4033804e2c3c589817b0aaa220a013c075004e0034589803300122c52025c04b05b100ce40b802780ea02c40508883163201d458b8027014e252c0064027801a1ce44a58b150ce2001c4548615162e02c405e8075014227840138f2f059200340318215085602fc19c847d1cb6120c7578eef1d8a374c7378d931b4e35040c88a85014607dc316898b010e182411486731002) (ReplayFast.packedGroup 6 0x4c58c834516261e5c00280210126170c4d680cf075a1ba40128d931aaa074458b84831d8a369c52c823f0046203c3398609131628d4370837313b9008e58b84831d8a39bc23e80251b2635541108e5b0582161c1148f2f10020612010cb1905923cbc0128b17004e2c542418eaf1d8a39bc23e8dd31b2635541108e5b0582161c1148013068a3d046a08191067a262c304867303fa00845898233162e009c58a84831d5e3b1423e8dd31aaa088472d82c10b0e08a40da81f50116259a010ceef101e061200ec0131aaa2c641a28b17004e2c542418eaf004a364c7378ec51626374c00e835b0042055c1a283d511ae0efa010cd410466064419e898b0c1219cc0108eef045a01840da40219e5e2c5c2418ec508fa35541108e5b0582161c1148801101e061200ec02705662c52009c6371625001658b8dd3000a00946c9802d1aaa0744009833900a235040c88a4705e2262c00e802107723cbc58c8f4104d6008a002c339005a2c4c31b802900ea0014025805f0c9609443cb8b1907da09941d4847f0732186c0e3870b124e142c4ec405f96262c3c29e862080bb05ec5a780b48097012c03a401380ba00b45898637000a016c02f8b1300ba016c58c83450c6e01d4014801313c60ae451b89d516e20d1458983d304a60ea41ba81230515017e589819f0f2e1b44587851309760db4212405d804e0acc58a4055924e0d82011cdd31cb600b46aa8219058220e40138eaf00523bbc00e8023019211f4737860911c205d44008ec50b4e19cc407881d03620472016cb190c8a023412581a5100d00a603a81b3163204f40148ba500d900a6589879716320d1431b812100ea012c0cd8005005220dc074804505760ae430d868b0d2a1c2c493802d02d6090c04f8356805b01540b3815b005a093202ac05500ba017a02acbaf00ea012c45781610fda0a82014cb130f2e18dc00280290d96184c056855280532c4c31b87970e5622bc0a6805500ba144438d895d15ce255401484da829b2c4c31b87970e56053431b822d0fc61254484414d82c22c4c31b88af131a08b43f187ed14b20d84527802882430fc403a81b300db2c4c31b8075009622bc52c8233047e24343f6806c804f2c6c007c00f004e003c5898075029a204c03d842f036618dc157830d017a2c641fd834503062c5c01c86d104661e5c17e895b094a1a1c131825f0ff61eca013cb0f0976066c0ac400f855e01d41868911161e0abc03a800f061a2c4c217807b024220dc58c83fb03062c5c368879905fa144c511847b110605ec434802702ca279c3f3818e829b2c6421782af03062c5c36887970c6e05343be862a829b01d4498888302f618820a5c6371aaa062428f81f882730fbc1ac411186f22c5a027c4ab009d03de24189aa81eb1d444f940b58d6a09d2026c181117a27ca012cb1b004a2c54088804d100a2c5a026c025162a13e4026811100de009458a8b1301ea266c3e780f7016a17c42fa8192816b1dbc58987770c6e085c58a826d0df60ba44ba80b4823f08fc0ff84b3112a095207bc025162a04444cd876f009a01bc58980f50eee18dc07b879104c22c5a07bc11116261f3c2a0883480df2c4c05887a100dd030e79780c2809b044402640c38592075a026c025162a01344028b16809b013458b407d901e03da026cb19004a2c544cd8b1300c601f4026816911a613c425980c300b20fc44188a1881870f5419885e901b1013603e8025162a2c4c4cd889b0186204434685ed0eee17c408f84a30d3a1994410804c823f2c540b2823f0fa61a9a07bc4e50309030e10680c3004a2c5458983f10f9e163419f8a18818701f40128b151336226c12f86c70966030a03ec063162608ca012cb17163600941ea8b1906620efc58d802501ee01d4589811100fa02840a6814b0f450466281809c81ef009400a8b1a81ab05f40c584830f8d024e00a8eee811319cc400880f0309009658986370eee27040888b13004a18dc0494025833601d40bd830d05f21cdc58b80751626018c58d8b0f081e2c641928ec51dde35546a081990eee18dc10b8f2f0662047c0448801030a203c3398025100a069c5d2817f1152083c12f870b0946157c269402580c62c6c1988075061a374c6aa8d41032212ac51f8a0b1626066409c898b02f63ac4304825707a601ec10a87a906de03dc09382b101aa0ecc0db8025023106f61e984de804b009406341a780c62c4c31b8a59041d0226762806316362c4c6aa8d41032212ac51f8219141604e46e9898b011218dc23e8e6f045205f475888e1100a396c3cb820f07a60f1c42c41859e5e2c647a082c90309068e7588ec5030100ce6a086370065066646889b880972c5403d842f055e0c3402540a98ece02a20c7c25b05b106162d38225022d054e03a803b13c6068c02d40d9900a0364419403786fe00da09dc805132e0732088cb1b022201d208ec2690396074a08bc269034e0662081c969154d01a6034806500d6103c312407d80fa2c7206fc319006d034e0c78b1c81a3040c58b406d846e2c4a02fc55700d9015e02b805e817702ec1798b1c818b08044cd40c385062c72060c17b1185016e02d8074817b205c03a409d830a2c5a049ca73163901be2ad8b1c80cf1dec58e404d8fea2c7201ec87710f21a2a014c481162e2c4c3cb863712422494493823f1422)))) (q (q (ReplayFast.packedGroup 6 0x2a600280e2814f00140df40a5800a040204fc0050371027600281ac813700140d44093800a0682046c0050329022e0028186811300140998b1c810b00140bf407f800a05b203bc005029d019e002806680db001409b4061800a22e202fc00501c1017600280da80b700140664057800a266a02ac005017d014e002827a80a30014402404b800a209a01ec00509ad00e600280b880630014058402f800a0292016c0050f9d004e4708ec5002500a658a8eaf0ea2003a010cec50041009e0aa81a2804311f404e401f8b0216ac0bb8116802b39bc72d847d0dfa0462009cd9303ce1bf423e8118800b001458d400f81ee2c5a005cb0f0a9a1882002c005027a2c62002cb17000a2c641a2883701d209440098b1307da1cfc00780270f2e002c38380b3007a00a402a8a1080172c4c3cb800b1dde066c540400b962e003c24180151d5e3b146e980271aaa002c6c9801316320dec6a08191067a262c0e88a47032e00842ba8229003e19b41eb87db12f6004c58c83ed02e100a605988a8803f2c64797843b1002396c39781848017004c58b800516320d1458983ed0e7e20dc00a8eaf001e120c0138d551d8a1e5c6d38dd300ea181424386b70c3a3bbc005801f08f6094413a802909fe040c72d82c106f6350414684ab106a06440cc8351148e0314559822f116a3cbc41c875101ea022200fc00516320d1441b801f04a203a200fc0270026103c5898b170c3a001458c834507da1cfc41b800f0f2e19b41bd83d7051a08fc1b0860f0e96186c01e401d8e7e1adc58b8797106a280c146801d081e0c84587851300ae154411a857e803b1adc3cb883502f6187405d81030095001658c8027162608cc00983ed068a00b45018d41001e0074587832100ea02840818da71996298c1878dd3004e35540a189e903ee262c1058b1701763d04589873f002a3abc2418ec5000a012c6c9822b051215d4114805b005e081429581af052e19cc03080750026003c1f6801d161e02841908b170176009c6aa8015199627a4081802d068a2c4c39f8a030096374c6a08d930512016c017805109063abc762814303ee262c6d38a63061e082c2ba82291e8200c400f80eb0ece1f6c29d8b1307da0d14587832100ea02840818b1701761cfc7578483047e05943a3836715522ab44548b13161e0c8403a80a11d8a2c5c3cb8875072209dc382835301ca014c08687f304923bbc525805e806300140098027001e00541f6801d00ea2c3c0508321020600b41a28b13162e1cfc05d8a030096016c3ed80510da21e5c0b180311626248c054403187fe0d9c03f843d00621e342718065028a26a41e7805d025200e2030cf2f08760b240fd81f480bf396c0f8402f962e000c017823f02ca09dc09588750721017618880c1049e076202dcb170176249c28589d880a3003c009801d161e0c8403a80a1162e02ec02889270a162762028c01d005a2c4c00983ed068a1cfc5878a0300a2128c34e877d0cb9014600983ed068a003c19080750142040c58b80bb16261cfc0138797028a01d458989a90efa18aa025c6b7051a0aa44a74039894a214a016c01307da0d1450c401d80260fb45898345002a003c58b87970a260074128802d0d6e187431480290c3e1bc437786f30ede248c50c8130805b004c1f683451432003c0138b130026007412883ed068a1cfc3cb804b00262c5c00780151d5e3b140138d551b26007410d80051b4e35040c88a470c5a00b41778eef130a00a4128851300722762025c28f0d26227201cc4831ba6088472d82c11a82064419e898b107208a449189dd11aa1d44339880f043e06143ed8850805b004c00e8b13162e009c13a82510a260fb41a2873f001e0dc441e892712462114385887703d100a61f683451405007658b8b1300ae144c00983ed068a1cfc00780270f2e01d449e8845003a1b44046401d803a2c5c5898a23001e144c0098075127a21141f683450e7e1e5c3258301062e22bc3158459130a1bdc26d857f0ee60504507895d15ce22ac092401d884e08d41c5857f00ee029c085810f095e0214323866b02f608f4340884c802b003c0098b1716261e5c03a82af017a2c3c289893d084e0054257801d00ae08d42bf86d1027e2c62007c00f1629009e0098b17162601d4013801300122c4a013cb15055e02f45878513127a0054342801d02ba04fc58c401d904a00e200acb130f2e01d4218805d1105004e7628b171626369c6e980751cde00940138d93162a3abc2418b19068a004c0d983ef1dde00546a08191061e028c00e81531cb611f41608587045200a40748837005a2c5c3cb89970a260ed402b8111013608d40b08a230d0e15fc26d850d04be128c46f88e51406211a016cccb019607dc4c586090ce6203c10f8027162a0acc0c2402980262c6446c8364803b2c5c153401580261ce458c401380ea2c5c0118b19003a0c44009801503760bda009c01d00b61b4403a8b1700e20c4400980251b2635540e880231e822c640138b1509063abc7378ec516261e5c6d380051ba63504255823303220cf4523898b010e0084114829f0ce61df4540862b0ad2066477782f712de203c128821f115227742958207001a16042d580a90185008e0bd89d28043364c6a08b130f2e374c11d8199150100760138b15056600745b886d1162e009c58a8eaf1ba6) (q (ReplayFast.packedGroup 6 0x45424180590f463abc044822900fa00b410a800f020a1824188804313c6031c0038073029100ee6c980258052009201bc0291cdd00b601083311aaa06f425580ba80532c4c02f8b1b00ea0074587832101420cb403a8029031a00ec01e85670ad2158c58a8b1907da0cc40538b17006e18dc58a802d00ae0714033806f09fa283c26e40378012007403a8021162a00dc58b84831d8a2c647a08ccb161e00a411389e91aaa063425586371d5e364c52580ba807b03fc58c403b805206340684037962e007403a8b0f01420c841968029031a2c5402580510fb625f404e808d0056026c2f6402b80ea15ec2b1805a80532c6403a800900522c3c050802b00ea00243be80490c6e00dc58d8009097d00de0b1801b163600dc1f68331141d00de252865c80532c6c58b800900ea00a401d8439162a25f458783d5014200ac0248321006e022c2ce8b188077002403a8b0f00520284015800900ea2c3c19080a1009200dc35d8b18806f00740594029801201d45878743014200ac0248009163212fc0698162804f01d406b800880433bbc00ec09f1625004e03a85690afa1232006ce6f13a23bbc72d847d0dfa140c013802100f900260568ccb1b4e00340318d93001218b40658d4109262c62004c07516261df4004801300a6185c2b185691ba6235439986e1162a2c5c028861900060392006cb13015a00140068ccb1b4e18b41388d93004a03fc58c400d80ea004c58a8dd30012235458980530f2e2a042b4855f0ac61b84119833300062c5c028861880132c6c0098b151626014c0608009004a015c02a872d16320fb407f801c8013004c58a8dd3015a332c5318d9301462c4c0048005032e07dc4c585751d5e2c3c58d800d006e396c3a8804d013e3bbc014807c806f18dc119809f003f01d41e9807f0142030427f8771010a01a40e0400d80ea2c4c004863704662c6c0098b15015a2c3c05080530182012c0668079007a272c006831107a6093c193400d80ea2c4c029809f015a2c3c0098b1500da03347a0804b00c2374c6658a631b26028c002819703ee262c05f879704663abc0068bdf0d1a007c4bf848b019e02bc05b87d7012a05940f5837d08b6226200fc07508fa3bbc47a8b171d8a120c05e400d815a004c58a8b0f04ba00ca004c00909262c62004cb1300262c5458d80091cde02b46658a631b26028c04f8eaf1dde374c6a080cb03ee021c4c588c1009a3d0400680fd1631003672d847d0dfa25940ef880f043e003400f40139636004c58980530f2e18dc38b4013815a2c3c5898ccb002600dc03a809f01422c5c2ae863d006200e41868053018213fc1e98257002e02e43cb86130ee21a1c50881c704e61f9c034869f0a0224ec1694037806e00141948b18806f01d46e980ad1996298c5878b13013e028405880251b26028c0fb898b010e369c31680371cde3b1458b8eef1cb611f447080d500761ccc46a80da807701d40568b0f1626028458b80b1004a364c6e98ccb14c6028c043847d1d8a39bc0fb898b1cb6238406a8da70c5a00dc2ae8e6f1cb62384589809f1d8a2c5c7778dd3018201f400a88d50dc215bc4de86730c123ac406686250006039201bc01300d900ce03a8a37162e026c05080c1010a03343ed823f04be05944ec80690a22189c01b401380ea2c640568b0f1626028458b830d00a603041988013058e049c05583d304ae02e41e3863b046629643cb86550d0e0b4c0b282130c45004e03a8f41015a332c5318b0f1626027c05080b1004a364c051807b1cde3b1458b830d1b4e0c3c7778dd31cb611f41608587002601d40568b0f1626027c05080b11cde11f46d38ccb14c60c3c6e98e5b0582161c58c80251b26028c7628b171dde124c6a080cb03ee18b44c588e101aa00cc00180e5002a1d9c03e403380ea369c0568b0f1626028405880251b26332c58c84931a82032c3168b171ba6030401f88d512c61f842fa804701da1f9c02e80e10355004e6aa8005046607dc316898b11c2035401d80751ba602b46658a63004a364c0518b13000a07dc4c5863700f60c3458780a11b4e2964251889509661a7426980f300260844242815f018d004e58b8e6f08fa298c1878dd30582161c76288e101aa12ac58980051aaa009404f8eef00661d9c009403b8076130c00a80bd00fa3ac4066804b012d004e009807c81cb01d458980531ba623543be86170abe0cca070c179027100fe58b8e6f08fa369c0568ccb14c60c3c6e98e5b0582161c76280251b26028c6a080cb03ee262c47080d51e822c4c04f8eef002a01f451b82b31d6202f44fc84c2807701d40c48dd311aa08ec4b189b91a82084401f401780ea00ec070401180ea004400b87a281c703e44c4887b10ba25041d840e180ea027c0ee8a1a815b2c4c3cc80770c7a18fc3cc805301822c5c4cb8a230a2616e405640db802a01f2069c3ed0662034c09683ab04cd027e04f8b1681b33abc460804d005201f2069c0750842046c039811302b50346589877d0c6e016a002c0050295033e0028246812f001404b40cd800a0542037c00500dd013e002804e8193001406c4033800a00ca062c0050445030e00280d08183001410640bf800a080a05ec005048102ee00281ee817300140ea40b5800a04ea04cc005013101e600280788167001406940b1800a0722056c005020d) (ReplayFast.packedGroup 5 0x2c4c31b8b17162601d400487970182014400780130002012c04c806d001600140014001962600ec03a8029003a00041088d410026013c3cb8729001e374c0c880a301260bc44c58087001a001a009c075000208443c6802b0cf22c6419884a512ae1972007cb1300ea2c640078001042200ac01880391246023c3c68331094a255c32e400f962600243cb8927006200e44918729142208fc37f88591486076c2e98146800b01c4042871111522842001c0090e520214388803300ca2842000cb13001201d4007800107e22c64198800500a21e5c0188039010a006c494892300260064394811f142208fc079861b0e1e000c20183a1073e103c0f181e50ed5006e1f88b1300ea00243cb80510e22071c0428b1901821ca4508869d0036097c3f387d3006a118c0f181e1075a0e7a009cb13001201d43cb80310072249c49289211252006400980090a26265c58c83f100a2186c30683a1117602d2009c1c70d4607fa007cb13000a00045218797006200e458784c5000e24940848721059d001e587851300a203044ec400580022c6433c8493066223ec25289570cb900060158dd3005200ec5898d5503a201443cb80c1001e007c58c8b13041201d4004801d006e00a4010803b1626003c08a8d550442074401180590f4600040128b13001201d400e802300e60674062821507aa0cc41aa81c309be10cc0f9878313fd00060ad8001000e11044f18e5b002611f4160858701b2262c00282f0803f350452c8729032208fc523808705e2262c00f80130a222762015c02d162601d4004822700461e5c0428b190eea0fbc09a802b00d605bc3068083097a12ec25c8081005e09dc28880e7014a03b411c80ef01e20cc40228041088a1c342ce402f962601ac3cb80850c1a020c34c8051018200bc018803913b21c7c49080fb0762038c422885b146205ca015cb1300121e5c0428b19044e030401580650966020c3878613007a2c4c0148051005e2f642db88151022024201ec8450c1e03f4589802900ca1e5c25980830c262c641f784a30cae1a340b4833106ae283c4528007048a096406f402d96262c3c4cb84bb00a21e5c04280a91152002c309808280572c4c03a80090f2e021458c802300a203040618035047e18944ec8711081e09dc06e84bd00361a5a00fcb130052007452c87970e52021405a8b0f001b007c00640139626002402887970096029425c868b01921c42007c03b162600a403a8d5503a2008c3cb802f001e2c4c00480510f2e00c401c89730976229c34781ff0e21003e5878ccb04de062404382f1131600ac0098b190012008401d8029003a01d40288f411d8a))) (q (ReplayFast.packedGroup 2 0x21c758829f0346002c03a8b130012000458a8b0f01422c5c002830d00e20f4c12b801701721dc416980c10f2e1ca419582130e2214044ec81c70fce142c385400b9e8200dc014802108fa27447628015162e02f403e8b13146e1d9c4fc84c2800f009400080271629001631b8b1280070fbc45283588003) (q (ReplayFast.packedGroup 1 0x7403a803b0012000458a8b0f1996028409780111ba6001c005826f00062c62005c03b006e00a40008dd31996298c05180071a82024c178898b032e) (ReplayFast.packedGroup 0 0xb130c6e014c58d80010f2e1c5a000cb1300021e7c00280768003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400000a0000080a0002000000004000020084004000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400000a0000080a0002000000004000020084004000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400000a0000080a0002000000004000020084004000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 74, 86, 91, 101, 122, 157, 173, 175, 183, 205, 207, 230, 234] 0x4400000a0000080a0002000000004000020084004000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
