import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a631c61883)) (.fork (leaf 0x1b21842c857) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16625c49883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x105603262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x420740c815)) (.fork (leaf 0x1d22e454889) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c64851)) (.fork (leaf 0xd619c31823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x112a23)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be35c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x138840))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb155b2b4)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f636c6985b)) (.fork (leaf 0xee1cc2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xde1ac33863)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10ca17) (leaf 0x85)) (.fork (leaf 0x1141a1) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11e88c)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1b617c2d81b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023c4768b1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2b45582d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b635469893)) (.fork (leaf 0xf21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e639c718c3)) (.fork (leaf 0x15226444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb956b236)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x108139) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x17a2ec5a8b3)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b452825) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11318f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x120890)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca35462845)) (.fork (leaf 0x1b21642a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622b45588d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1101d1)) (.fork (leaf 0x1ce1a433863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb5563234)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0xc217c2b81f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e434839) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2d44e895)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc3582f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5b036)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11f88e)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce33c63847)) (.fork (leaf 0xba16c2a81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63746d85b)) (.fork (leaf 0x10c175) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c69893)) (.fork (leaf 0xf61ac3184b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1962ac45883) (leaf 0x128649276))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021842f821) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4b81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1f61ec3583b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ee35c69897)) (.fork (leaf 0xf61d439833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xae12423843) (leaf 0x15222414809)) (.fork (leaf 0x1622a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcd593242)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b21642b819) (leaf 0x123816))) (.fork (.fork (leaf 0x820c417811) (leaf 0x10e1ed)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x106e06262))) (.fork (.fork (leaf 0x109147) (leaf 0xbe15c0f817)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e234467851)) (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3783f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb355f2bc)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c658c7)) (.fork (leaf 0xc217c2d857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f44087d)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba35462855)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x4f01e)) (.fork (leaf 0x1662ac51883) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ee3a473867)) (.fork (leaf 0x11318d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x20230440841)) (.fork (leaf 0x1da2f45682d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43584b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15623445883) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbc5712e0)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de37c6784f)) (.fork (leaf 0x10815f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x10f1dd)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de39c678c7)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x14620c11803)) (.fork (leaf 0x10d1a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcb58f240)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1131c5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x124818))) (.fork (.fork (leaf 0x104131) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb214424809) (leaf 0x14227c1081f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce39471863)) (.fork (leaf 0x18628c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11b806)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17a2d4568a5)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c63867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc758730c)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b232462889)) (.fork (leaf 0xc21742a84d) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13225c4a889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1dc39857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb215c2a853)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x10d1d3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x340380600a113826048020) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc05792f0)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021842c821) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x104a07) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1d239c728e3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61d439833) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a473869)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xcf597242)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c634c61883)) (.fork (leaf 0x1b21642b849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3945686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61ec39863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x101147) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c234467851)) (.fork (leaf 0xe619c31823) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e27c4781f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb255d2b8)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1742681d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e638c69873)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023c440871)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x87)) (.fork (leaf 0x15629451883) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x10e18d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc357f23c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1b616c2981b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4688b1)) (.fork (leaf 0x10f195) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2944682d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1b435863) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1822844f821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1922a444809) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xba56d236)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe17c2781f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf61cc3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc5d8b3)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c437851) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xca58d240)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x10e1c5)) (.fork (leaf 0x1b617c2e85b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23646a859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622b45582d) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227c4e891) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ce394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb6565234)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe17c2d857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3545a895)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc611421803) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19e27c4788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc6d8623e)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d232463889)) (.fork (leaf 0xba16c2681d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1f63dc79873)) (.fork (leaf 0x110197) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844e821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021842e851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4781f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c237c6789f)) (.fork (leaf 0x102a03) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c72869)) (.fork (leaf 0x1a228448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xce595242)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca31461845)) (.fork (leaf 0x1b21842c855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1131ed)) (.fork (leaf 0x16a2744a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23646b899)) (.fork (leaf 0xe618c29833) (leaf 0x132834))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee15c1b817)) (.fork (leaf 0x10f1ab) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x2023846e8a1)) (.fork (leaf 0x2022043e861) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb4561234)) (leaf 0x1101b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e43a859) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17a2b44e88d)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x5702e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de39c71867)) (.fork (leaf 0x11718d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4d82302)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xc21742d84d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x108133) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63746d8cb)) (.fork (leaf 0x103175) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3184b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15623c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbd5732e4)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021842f859) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1181dd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be36c678cb)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0xee1d439863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10c145) (leaf 0x12222408809)) (.fork (leaf 0x1171a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x121812)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1181c5)) (.fork (leaf 0x1b617c2d853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2b45588d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x14227c4c821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6394718a3)) (.fork (leaf 0x15224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb8569236)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x102139) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3945a8a5)) (leaf 0x10d1b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3582f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce31c53867)) (.fork (leaf 0x11018f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc8589310)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b234464889)) (.fork (leaf 0xfa1742a84d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f636c698cb)) (.fork (leaf 0xee1cc33857) (leaf 0x110619268))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822c456891) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238460881)) (.fork (leaf 0x10e1a1) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc157b2f4)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c2344678c9)) (.fork (leaf 0xe61ac33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021f43a83d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc31853) (leaf 0x131832))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c54869)) (.fork (leaf 0x16625449883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x122894)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a632c61883)) (.fork (leaf 0xf21642b849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a625c49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xba1540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c234467891)) (.fork (leaf 0xe619c31843) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1181f7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf61cc35863)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7)) (.fork (leaf 0x14e29451883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de3a473867)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4748d1)) (.fork (leaf 0x10e195) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21d439855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2c45682d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469853)) (.fork (leaf 0x1d21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c718a3)) (.fork (leaf 0x19226444809) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb9d6c236)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1be33c6388f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13683c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c63857)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d452825) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11518f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc9d8c240)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1b21e42c855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2744c895) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61cc29833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1151d1)) (.fork (leaf 0xd219c23827) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4e899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb5d64234)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3446784f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3544e895)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3384f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc658523e)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0xfa1742d84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3cc59873)) (.fork (leaf 0x10d197) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7e881)) (.fork (leaf 0x14227448821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021842e859) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1c237c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1be36c6b8d3)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x19222424809)) (.fork (leaf 0x1722a453889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c728a9)) (.fork (leaf 0x16228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcdd94242)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21642a849) (leaf 0x123896))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x10f1ed)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec39833) (leaf 0x107607262))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13e25c0f817)) (.fork (leaf 0x10d1ab) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0x1c61cc35863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e4748b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023846e8d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11a804)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c6588f)) (.fork (leaf 0xc217c2d84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc4087f)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x5602c)) (.fork (leaf 0x1c62cc51883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c638a7)) (.fork (leaf 0x11518d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc4581300)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba15426845)) (.fork (leaf 0x1da2b44682d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61bc35863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844e899) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d2394628a5)) (.fork (leaf 0x19623445883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbcd722e2)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be33c4784f)) (.fork (leaf 0x10aa13) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1141dd)) (.fork (leaf 0x1f61ec3983b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x18620c21803)) (.fork (leaf 0x1101a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1151c5)) (.fork (leaf 0x1b61742d81b) (leaf 0x124898))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2744a815) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd216424809) (leaf 0x15a29416825)) (.fork (leaf 0x15a2ac5282d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce19c31827) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x10313d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e6394718c3)) (.fork (leaf 0x13224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb7d68236)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c6588f)) (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2544681d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1da394568a5)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c53867)) (.fork (leaf 0x10d18f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc7d8830e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d232462889)) (.fork (leaf 0xc21742681d) (leaf 0x12689c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1422644b889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213425845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b454831) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b2354698c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c460881)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744888d) (leaf 0x13c848))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f43a86d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a452889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x12e25449883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b21e42c857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x13a2644a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23646b859)) (.fork (leaf 0xf61cc29833) (leaf 0x106605262))) (.fork (.fork (leaf 0x107147) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762b45588b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e234467891)) (.fork (leaf 0xe61ac31843) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb2d5e2ba)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ba1742681d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e634c59873)) (.fork (leaf 0x1722844c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xee19c2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e440879)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba35462895)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x4e01c)) (.fork (leaf 0x15629c51883) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x10f18d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1b616c2581b) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x13e2644b893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1ea1d439855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1da2b45282d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e635469893)) (.fork (leaf 0xf61bc3686b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c22844f821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x11e23445883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbbd702de)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c6788f)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x10e1dd)) (.fork (leaf 0xf61cc3583b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c436831) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12620c09803)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x10f1c5)) (.fork (leaf 0x1b61742d853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1422741081d)) (.fork (leaf 0x17a2b4558a5) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12b826))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844f89d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ce394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb6d66234)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e32c6388f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1be35c4f897)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e27c4780f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc758723e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1a232462889)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x114197) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xf21dc2b837) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844e821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2444688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021842c851) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10317b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f63cc6d8d3)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61d439863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a473869)) (.fork (leaf 0x1a22c448889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xced96242)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21642a849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1161ed)) (.fork (leaf 0x1aa2744a893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61cc31853) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb212423809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1161ab) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10e1d1)) (.fork (leaf 0x101163) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x202384688a1)) (.fork (leaf 0x12622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb4d62234)) (leaf 0x1161b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3446788f)) (.fork (leaf 0xc217c2b84f) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e43a839) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1be33c4f88f)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa3144a855)) (.fork (leaf 0x1da1b42682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2444788b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11f80e)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xba16c2a84d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1f63d479873)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x108175) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xba16c2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844e891) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1da394628a5)) (.fork (leaf 0x19623c45883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842f851) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4b88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba36c6a8d3)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1322240c809)) (.fork (leaf 0x15229c52889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x121892)) (leaf 0x1121bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768d1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde19c17827)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639471863)) (.fork (leaf 0x19224444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb8d6a236)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1de33c6584f)) (.fork (leaf 0xbe15c2781f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x17a2ec568ab)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235c69857)) (.fork (leaf 0xde19c2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11218f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x120810)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d234464889)) (.fork (leaf 0xba1542681d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1b22644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x20238440861)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x5)) (.fork (leaf 0x1101a1) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11e80c)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e2344678c9)) (.fork (leaf 0xd619c31843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1111f7)) (.fork (leaf 0x13e25c4781f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021f43685d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb0d5a2b2)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22c454889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x1a625449883) (leaf 0x140850))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd0d9a244)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc361628bf0858f0b1c5f242a7858e2f8a14fcbd5053f0a7c153c2a7178d0c2e14f8bc286132b142ec430595821702181cac30605011655f80448603251c180cb6d12950bee30c877885f302d417bc45f02890bb64bb894485d70e5c11c42dd800e0b763ea82dd8efe1fea16dc26705b7184416dc8a10c090b666d682d9906236ba16bcd8f05af00046c842d583d62b32013c145004f009c0a542d3811e022202bc34900af015c1a842d195960b4639a82d1969a1cca164cbfb05932ff4161c61b159d02de05b8ad0856731e4159c26b18f50ab664b82ad993206ae56681ab83562b42150cc8705432c6c644429b994a0a6e1378ca68533319414ccc63053330e414ccb171875002e613800b80160a661658299859a0a6662f829985320a6e609829b98460a6e619829b80160a6e166829b855e0a6e62f829b85320a6e630829b988e0a6e624829b98720a6e61d829b985e0a6e610829b85a2304214ccc510533302414ccb0b1815002e169800b85aa002e166800b984a002e165800b982e002e164800b980e002e162800b97f2002e161800b8536002e150800b855a002e159800b8532002e00582d79e760b5e79c8b888017002c5cb429985322e92159c2b3175d0ab61568bbc85430a845e6429b85362f72161c2c317d50b566138c3685a70b34169c2cb05a70abc169cc4b05a73134169cc3905a730ec169cc2705a730cc169cc2305a73054168cc0305a32fec168cb0517f90a7e14f82d197620b461328bb2853f0a7c5da42cd98320b361368c1a85970abc165c2c918090abe16582af859a0abe15782d1854e0b4614f82d197ae0b465ec82d197a20b465e282d1978e0b465e082d1976a0b4609e8bb2859b0b1c5f342cb858a2fd2164c2c905970b1c165c2c317d10b261628bf6858f2f7c163c00317c10b165f682c584ce2fba161c29b05870abc5ed429b85420a6e14d8bca85430ab4150c2a117750ab615982ad855a2eb2159c2b305870b0c162cf39058b3cdc5c342c380162e52159c29917450abe14d82af854e2f2214dc2a105370a6c5dc42a1855a0a861508baa855b0ab4157c2af05673cdc159cf3517090abe0058b92855b0a645d042a785360a9e14f8bb685370a8414dc29b17510a8615082a7854e0ab679a82ad9e662e0a153c00b17210a8614c8b9e853f0a6c14fcba7053f0a7c150c2a1054f3cc4153cf2f16fd0a860058b8c853f0a645cd429b85360a7e14f82a19e660a867988b80853f002c5c7429b973a0a665618b9880172afc5c540098012002e5a5800a852f002414bcb4900150a2e004828b968e002a142c009050b2d140054273801209ce59f800a800f0024003cb2900150016002800795e6001a137c00504df2bc4003426d800a09b6577800680070014001caed000d0006000800395d6000a135c00104d72ba400142678002099e573800284cb0004132cae50005098e562826395822b7a12ecac304bb2afc56e423d958208f65628ada84732afc11ccac315b108de0058237957a002211ac00b046b2aec0044233955e002a116caad001508ae552800a84332a240054217950e002a10aca210015084e50f800a83ef286400541e9907e001a0efc83d000d077641d800683b720e400341cf906e001a0e6c80500050716400800283871ffc00141c18ffa000a0dfc7f7001506f63fa800a83771c0400341b98dfe001a0dbc6fd000d06d637d800683671be400341b18de6001a0d7c6f1000d06b63778006834f1b2c00141a58d8e000a0d0c6c50005067636180028337192400341998c8e001a0cbc643000d06563208006832718fc00341918c7a001a0c7c63b000d06363008002831717f400141898bf6000a0c3c5f7000d06062fa800682ff17cc003417d8be2001a0bdc5ef000d05e62f6800682ef17ac00341758bd2001a0b9c5e7000d05c62f2800682df16c4001416d8b5e000a0b5c5ad000505a62d58002827f16a4001413d8b4e000a09dc007027716940024139800e04e62d18004826f001c09bc5a1000904ce00381338b3e0012098c00702631674002412f800e04be2cd8004824f000c093c5990001049600181258b2e0002091c00302471654000411f8006047e2c980008217000c085c5910001040e00181038b1e000207dc583001103e62be800881ef154400440f58a9e0022079c54d001103c6272800881df11d400440cb88e20022064c46f0011031e18c8004818b0c5400240c386260012060c311000902fe1878004817b0c3400240bb85b2000205cc2d70001027e1658008813b0b24004409b858a002204cc1bd0009021e0dc8004810b06d4002408383660012040c1b1000901fe0c0800080fb05f4000407b82f2000203cc177000101de065800480eb03240024073818e0012038c0c5000901be061800480db0304002406b817a0012034c0bb0009019e05c800480cb01fc000406380f20012030c0770009017e03a800480af01cc002403980e2001201bc06f000900ae0368004805301ac002402780d20012012c0670009008e00280238046001a010c00500430084003401f800a007e00f8006803b001400ec01d000d006e002801b8036001a00cc0050033006400340178002005e00b8002802b000400ac0150005004e00080138026000a008c00100230044001400f8002003e0078002801b0004006c00d0005) (ReplayFast.packedGroup 6 0x16ae15b85ab80aa05122b1c0090ac7158c2c5458d8b1a2f4a2bec57d1e0116a62be8efe86230c4462d42c985922ffa2bac5751819169e01e85a780c60d2a2d2cad10b4b02d42d2c2b7047d0dce6ff837386e638022d1ce430b47240c72245a1857e168623185a18d0e051a061c3490187030c1a5459f800a09722cecd750b3b0afc6b9459b9a8e166e6918d2a8b33211c4a2459786a2165e57b834c8b2b13542c941f383e62b322c9c4bb0b272cc4259412d958e04b6096859395ee04a22c8c547047d163e26d84be88232a842e242bf857e2b3213ccad304f30a1c13cc279044f08a4113c22704710c56208831592062b52165c2650b650ace56782b38eee0ace5ae8772855f1b5c3b742ad91420ab644e823c82930524156cb09029d0a861fb82a187e62b8214dc94905372dbc4a2400b8542002e2c7800b8536002e156800b858a002e64a800b8566002e00582af984e0abe15782cb985e0b2e18a82cb8532310a005c31500170a64005c2cb0017311c005cc5d0017002c63b458f996632f2150ccd10543333c150c58f054332fc150c2a11981163e162858f9922163e1a1858f86b60c966598cba858b0c94162c58f058b0c44162cc5d058b0b142c8c2cb1891163e639858f8622163e62c858f98a2163e638858f98ca163e58c8c6286230b14188cc450623309c163c29f18550b1614f82c5855e30c214fc311053f163c14fc591053f0b1414fc2c7053f163414f4591859230022c7c575181d16365e7858d80ba2f422c4cd810b13001c6c145879b76161e0028dbc8b0b37242c2c8471b95160e739858388c639c22bfc57f0b073b442c1ca051da515fe565857f9da215fe2678ed28afb3bf42bec5111df50c4e78e8313852e3c7a166cf25059b002479342cb855e0b2e61a82cb859a0b2e2ba82cb8596304a157c313055f15f4157c2c9055d15f62ba8c1085932fec164cacf05932ff4164c2c90afb0254563423f847e2b422bdc6df0edd15de566857783fa15de027840c8aeb30242bac0b7181515ce631857398ca15ce35985738d5a098a2b7cdf90adf382c2b7ce0d0adf37fc2b7ce010adf37cc2b7cb371bd5157656a855d870a157617283cc83df16e433141eb959a07ae0f581ef810607ba2adc2630ab709b412e455590fa153a2a9c775159d154636f87748a9f220c131454d83d215360e789b48a9306ac2a4c0b7047d150e4db854396ce26e229bc8d115a914be3b68ace8a570e04295c37704b9094e2678056849b2b44126c247049b08fc126c0ad049b0974126c253049b09345704527807a149e1c0834a8a3702b412e43939a6e0e4e69c83938f122b3a175c39305d509261248ad08a33146c56b40bf87ce02fe05f83ec8a271cc4565451194de2b3a287c69504c5142e05e825c8a131304284c4c515c114163348ac680bb0174566450181ae140606d823889ff122427fc4870471131e26184c7898e2b8227dcad509f7235c27dcb6711b113e64698ad489ef1abc27bc6b115c513ce4f984f393de13ce4f684f393e213ce13184f38d5213be3558ae289cf3ad4273c9f51d6d139648b84e5923a098a26ecad309bb0ac413d44d79a6e135e12c8d3889a71ad4269c6b715c512c63a084b18e7a2b8a255c73f09571d1457144a99e0612a62a58f0489471f2c3d844a1922212864858262893f2b3424fc413093f137424ccb1d03e1125e6768d02892711f4249c4d50965124613c8ad2891f2b34247c1f5091f2c7c206448d93c612365b489e689170ac40a744858daa1b3223dcee508f70a1477344798556053a23bcad308ef0aa421644759c8611d61fd8e4488e73ad4239ceb708e727ec239c9fd04c511c615b814e88df0e1c28d446d9c3a38ba235ce7d08d709cc73f44599e0e1162234c47d0a29119e59d851c860f138c183443188623c4222cc4311e1d112e4f7844b93da2b8a223c6db04c510de566843789b61032219c90d15c510c6785843185163c32216cad3085b087c13b41f583ea2b32213c97d1291108e0cc84238366098a210c82910dd107e69b841f84a234e21edc3db15a909de13b8ad2883b146456b4095812a107630e8ad487ab2b341eac1a907ab135416a427f865a0f5213dc27f04f72c9c13d441787f2105e1fa825c88272854206c1ef1599100e439840396d221da1fec667158d0f9623e83e58a7e14521ecc8fd07b10f7e4ab83df92a62b8a1edc1db07b7235c1ecc90104c50f5e3358ac687ab0c9c11c409181221dba1e9cad107a714fc1e7c0af047d0f0624583c194da0e921dfc153077f055412e43ab95a20eae2a083ab816608fa1d3c5410a290e9640783a593e226d21d0c8970743226c11e439f8a2a0e5e1cd8397873208e20edcad503b7234c0edc1db11ad0df6293876e86f30e441bcc38f04710bb644a82ec86df22544a5436d86d60db61b8825c8057099c015c08900570234015c25d005700ac1b6c061029d0d9e7968f3c85af0b5c6cd436585ae36621b1c2d71b2d0d8616b8d9486bf0b5c6c9429b853632c21adc29b195d0d5e14d8cac86ab0a6c6554353853632a2156c2ad19450d0e1568ca086830ab464f4333855a3272197c2ad19350ace1598c84864b0acc641431b8566320218cc2b318fd0c5e1598c7c862b002c63a42cd859a308a189c2cd18410c461668c1e861f0b3460e42af855e300a162c2c517e5)) (q (ReplayFast.packedGroup 6 0xb4e1bc82d281af0cbc06bc317198d0226133808981ae02260478089843a02222adc3810ab722042adc88b0ab70ddc2ad46a38fe61bb22e5c9890b95178e4c485e28caf262444945e1942e17822eeca8114fd15f655186ea8af32a8c2ee457595422052271caa10e910d9e55086bc85832a8444740a185820282023c4e3008d097e2bc825e853f0a7c32b42c9853e0b2662a82c985920d9e2ba8c6a865f0a7c197c32f06cf0d9c62b447b88f615f2329c6530af91a867598ec28d3f3acc760469d9d623b0234cce931d451a5e7498ea08d2339841b1468f9c82394a346ce3f1ca51a2e7208e508d1338fc72846879c3a38c2340ce1f1c5d19de6fd8e0e8ce337f4707466b9bfa3842334c3571bcd0b5e6af82d68ccf358416b46659a663522331cd351a9519866858d1e8017002c67d465b801633e232bcc55065d0a7e32b829f853e30b232bcc2918810b3678a82cc86b73c4c16643439e2a3c62192cf131e310b161628ce286170b14670400b858a002e0058ce4858f0c2c66442c58cae0b1619282c586b60b161a182c5858e0b161628c928caf0c2c66646558616332a166cf17059910c678484308afb3bdc2be45a99de616a223dcecf08f5194e766847a86cb3b2c1b245839d920d921b1ce6f06c50d86736836088d739ac235c46b0b07160c73b446b88d63a0a2cecded0b0f0b646ec43579b560d5a1aacda906a90d066d383408b0b368c19942d986be0b662c282d98b0e0b666d082d985b236c22c3c5871b7d16162c28dcc85af35c416b43199ade0c62187cd6d061d16266b4830c86bf193c1afc35f0b1316242cecd670b3b16746bb45898b123612327cd510c9b34ec325cd250c933444323cd010b1b33ac2bfccd706a70c5c661432f98d20b2218bc575062f15fc18bc353062f0cbc18bcc8b062f319c18b457f996632d22bacc5306cf30a461e42a797820a9a189cbbf054d0b361b382cd859a0c4e1898f22859b0b34795436786ce15d62ba857f86263c822bac2cd1e5111ee23d85759dc615d62bf8ed888f711ec776436586ca15d677085758afe3b5a1b2c47b1dd50d8e1b183658b0639ea1b1c46b1d0d0d861b083638b0639e21b0c46b1d090d5e1ab836186c20d8e16c8db886c3161c6e343578b0a37521aac35506af0d5c1b0c2d91b6d0d5e2c38dc486ab16146e9434186820d561aa835785b236d21aac5871b850d062c28dd086670ccc1a0c34106ab0b646d943418b0e3702199c5851b9d0b5e16b833386660d062ce8d7e866716246c6431986ca0c6618c83338b3a35f218cc5891b150c3e1b1830f861e0c662ce8d7a861f16246c4430d86c20c36186830f8b3a35e2186c5891b0d0c2e185830d86ae0c36163830d991e0d02185ccb319710b26164830b86aa0c2e199830b86323232164ccb3196d0a9e18782a78aea0a9e16482a7861a0a9e153830b86161632322c6e3159d16f62de864580822b1a321cedb0c87285476e46419cce190673286418c82190e73286438882399a320c95b15a918fe01b863f82aa18fe030863f82c618fe563863f869618fe4ad8666873f2b5c1cfc541073d060e13581838346060a31ec0010c7b210c31ec82b100d18ee133863b819e18ee0578088890b09ac24244f784ce13de059808889e727b4279c9ef09e713dc279460584ce181231cc2bf0fd50e7656b839d873a0e9a1f2c3e515ad18d63a682da8c67017c319c029029d18c61f8863196120faa317cac70c5f1994317cb5307ad189e56786278eee189e5aa87748c4b185c312c26d0c4b1e14312c9190c99033613680cc8a3b147456b45158a2a2b5a28fc51f15ad188e3b98ace8c431dc4567461f8eee2b3a30ec0070ff5186e39b8aca878b0f1456a460b8002201a301c28b151916060028840852f0a5c2c0412982522b1a300c663158d17fe3308ac68bfb199456345fb8f6a2b4a2fcc7b115a517de136864c8beb235456a45f3835617ce56286e685bf000416f45f1816e17c6562862e84e709cc4c845ef84d6060a1e1c3c315a90f1e1e38ad487930f2456a43cd879a2b521e5c3cb15a917b6137870289d3099c044412b82562b1a016c265005907c60f88acc863b001418e4285850a13a20f6c1ed159907560ea8aca83af075c56541d983b22b2a2f5c26b0d99090e1218ad0848b0914568424184822b42167c007059d091e1238ad08bd31ccc56545e78e5a2b2a2f2c735159517663978aca8baf0a5c55445cd80122ac22e4c7b715a517163b78ace8a2f145c56b427d84fa2b4a13dc27b15a5170e13386048b831ee4569458b8f662b4a18dc7af15a50c46004858a858f0c6c163c311058f31b4163cc65058f318c163c5c1058f0c44163cc6d058f0a64163cc63058f3194163cc6f058f1a6c163cc51058f3154163cc3f058f309c16345c1958e056a188c3110b8317042e1c5c30b8b0c442e2cc270b8b0b1c2e2cc410b8b30a42e2c30f0b8b15d42e2c2c90b8b0c342e2c2a70b8b16342e2c30b0b8b2efc2e2caf91781170e18885c39876170e61f85c3984e0b1a2e0cc390b8330fc2e0cc27058d16fe15582808943390c250c4a11c89074e0e98aca866b2564180433186620cd619a82388b67039c2d9c0e3047116c656385b18f8a16c630c83fc8b5f2b342d7c1a305a9166625d85998972166654f8599966a16622d6cacd0b5b067c2d6c1f903e9) (q (ReplayFast.packedGroup 6 0xb1618982c485b30c4c16cc77b05b30a9c16c430d854e0c36189830d8ef60c361868e1686bf0a9c1afc31306bd1636189858d854e16322bfc2a70aff0c4c2bfc57f1aa50c5e1898317854e0c5a197c313065f0a9c197429986260a6615382988cc3002c33046538c86194a23dc64308f50d9632183648b07190c2c146998ffe1a6234bc7ff0d2d0d86320836086c719041b1ce6306c520f63ff8e8e90771ffc74848398b3620e66868d16906f1e1c41bc78304c520d613188358dde20d641289e482572b2c095c28703a504a6095812995ea04a2289cacb0a27186c289cb5b0a2520ce6ff88338ab638020efc95903bd207e1b8881f80760d3a04ac095159d2076632881d8d36318a164cad50593388c164c4750591206e568881b8a8e206e0d4824090332b4c40bc2a904f920562738ebc9023203c131480d959620362dc880d8fb617621a9c2a706a70c4c1a9ccd506a5201e0e68807886a25322e7c5cf100f16dc1654805899212e2401cce710070804401c73f15951fee21887fb8b521fee22c87fc891b12343fdc82f0ff7112c3fdca1313bd196e3e18ace80170c4c005c65b0017200c005ccd300172004005c7fb0015200e185800a9003080465f47ff9d121ffe4cc8e8a8627321c189c64519110a9e3ff82a7854e0c4e2de83128fff2b2c3ffc3130fff010c15347fd9e360b323fdc2c705890a3614687fb8f2e1712026c04d0ff700bc0164449889210aa3fccc650ff3056c6314031806200b2161c2c30ff318641e547f796a217f23facad50feb20440efc61909f1073e0ef81cf839e17d2025c02f0097012c01641b38b8a06ce0d9862285fb0bf416f444188821fd64b18ad48fe700d401647eb83021fae0be85fe8fd320ac11e47759c321dd671687759c761dd23eec0af0111029605287848fab2b4c3eac2a904ed1f4e67387d3841e33a23e8ccd506650b2671382c99c6e392214fcacf053f188414fcb590c450a6614f829985320b223e7c54d04c51f0604986be8f73000c20b4797850e1e5e3cb8ace8f6f377c6f947b599ce1ed639d8ce88f673ad43d9c9ff1d6d08066738201840233a2204ce430813102472247b195961ec636c87b18e7617923d7c0b502891396192835a843b390c10ec4e51c89086e10d821d843a08e20f6c04f03d91e6669b87998f0634e2367c6cf0bd51dd634787758d561dd634887759cba1dd634b877586c21dd23cbc6df15951e4e20b83ca8f2320ac4f241b5836a154a3c7c2b102891e36715878b9c7639323c2c08b09d11dee6ce877b85d2367a3bbcad30eef0ac413b442d855610b20bdc5d902f705ec2f247758d3a1dd674887758eda1dce74e87719d5a3af218ac31504b91db6329876d8b061db6218876d8b521db6192876d88b20d6a3b3c6df0bcd1d7e68b8d2a8ebb1d0c2f3475b89aa12ca3acc60d0b851d5e31685c28eab2b1c3aac6190eab1f6c30047538c2218823a7c4db09651d2656887498a8e1d260d485a483d3098c0f4c1e90e93073c4d8474583021d160be85fc832f17140cbc1970aa51d064448741910a2b8a39ecac70e7b1a4c39ec61307f91ce6264873995961ce636f8739940a26e239bc5150e6f1504568473581b21cd606e82388e67285425b42e990220ba61748ad48e632554398c95d0895153e2a787318f061cc63c387308a9f1dfc2a7c7870a9f1e242a7c7830a9f153c5714731910e098a397ca150e5f136c437463d901a18f2396c9b90e5b1bbc396c1790e5b05fc2f3472989921ca601f83488487090c394cb1d0489082610f82088e4f07e42ad471d942a12da385cacb0e17030c385c6bf03a91c0e4cc84b48e030c6c380cb5f0bf51bfe56386ff89e61bfe37786ff8b7618ba37ecae30dfb112c37eca01136d1bee22b86fb81aa10aa37cc49315991bde38386f78e0a08f237ac0570deb094c37aca0515951ae62d986b8890b1c1424246f3958e1bce4ac86f38c2a1bce34986f38f960ff20eec9b903bb07744d946f1932a1bc64cb823c8dc72654371420981be1ada101c2030413082420b46ef93e21bbe4f982628ddb0b0c56346eb857e1bae15485fa8dd32b44374c2470dd32c341244499959a126624c840c8dcf0ca4373c0dd06711b8e405863c854b0a94371c2b915c11b8617282de8dab00c436ac0dd00591b3617f82de8d9717e4365c21f15a11b2656b86c98a821b2628a86c7844a1b1e11182388d8b1f94362c7bd0bf51b0e0fc86c383fa105a35fc1f90d7f07f412e46bd81d21ae622b842a8d6f0aa435bc28705011ad656886b5833e1ad612a82428d632b2c358c03d0d6307f40eb4339806600b219bc33706730ce411c41cd92b607362208ad4838b07340e2c1c513bd1aae72686ab9c9e1aae23a86ab9c6e1aae7108e268d4f389471c46a59c4a38d2327ce031c2d19366ed8dee8b13376c6fa45858b121612325cd3d1aa5192669e8d588c8f344c693459d9a2634b21a9c3531a05035e06b8cde8b0f331466f435f81ae3362199ccc519b10c3616c830d8b3a381216cc2d9061b161c6f842d985b20c36186833386660d7e1af8da485b30b646ee430d8b1a0c3618686478c9e35aa2c6c57f0b1b19346aa457f8afe16363258d3e8aff15fc2c6c6491a5115fe2bf858d8c8e34522bfc3530aff16346824353862e0d4e2bf8cee862f035c18bc35319b50b4e13382d38026) (ReplayFast.packedGroup 6 0x38544e4ce1313930e2c4e4c8a315a927164d8875196f226ca1edc9f307b72b541edc6ef07b718541ed42f385e60b7a234c75108d32b44234cad708d314fc234c38d08d3159423449c38ea22b3a4e0c1ff138307ec570456d8ada0a024dfce2b137f3af448ace3b122b3ab448ace4d122b26344754905998224162c3890595962416678890599e62416100890599a60cca464c2ad1229230e1c388c39276230e48a8ad4885b10b456946a59c921a9672586a58b461a9671986a489cb2b2c272c5bb09c910ce482843289cb05d428943658b7617f2106ceb906c90816102820d841a105a248cad5092311d4248ce2309231624248ce0d0923386c248ce2b092338ec248ce4d09232634248c8eb09233ab4248cebd092311ec248c43109231394248c459092316a4248c36509233ae4248cea909233a64248c46b09230b24248ce190923381c248c373111d09f6569827d892209f6589827c8cc7198c461cd231a5d20ee2b3883b89fe14520cac5fd032b0654300477b8b161dee2b58ad68e4f1b7c393cacb0e4f1914393c6dd0e4f1c9c0eb469988961a66571869994ce26d234bc8c30d2f0ba434bc8c90d2f227c34bc847128d1a46348869886c70d8c34c434186c61a5a187c30f06810c2e1858cf4858b0b1467b469990761a621abc83b1d3d0d561aa83578ef60d5e1ab8de893170d546f247e186aa378a1b0ce5f06c11f7e075898a85271f7c149cacf05271f84149c293158d1f7e56587df8fbe2b3a0f4cacf03d32b2c0f4c6df03d328140f4c19703d317940f4c55303d3061c0f4c1b703d12626098898892c7208c4b149ab912a26ae3088756926f0e5449b48498992212231ec9950c7908262b482088e6f2b5c39bc7510e6d1b163628ad28a531d34294c6110b850ce6196833885a7003416944838a2214a2018c05500610bf624182fc88ff0c9c23fc47f10a526964568756934722044d1c52b1347222c321492392462b4a380c70115a51b4e3a586d38da6268e38285ea8dc7227437149a18ad626862888518933f08844cfc7a904ed025e04a8097957e025a409c2e910272b044094803900633a22c3c6550b0d26764ac894a8faf112c3ebc4f30faf1f5c1fe499b81e22b82240c47f0903120411c499381c213a24c8c4ff05bd263e36985c4931b39741b0498b81da08e24c4c6ef13131b744da49878dae17aa4c2c9f1130b209c4f1460f95ae183e2b485188c0b183c302497588b610aa4b9c21112e7082c570436f92b20dba0a6c0e1029b039411c414b8296053657e814c92db1a4434b403181a200c241ec961107b2594570446b907a11ae72c846a92d7339c4b5c4ab19d10f861f08e328487090c5684969958e25a61fe8969969a14120dcc1b904c5259e632896798c6057a40ac2e9136d1a8674a86a19d321a8675786a18d4220563298815886220563fe881588b220562d48815902a160a4b2cdff12cb0dfc700486990d237aa4b1c6f112c7202430549619c0225861bd8dfe92bf37fc4afcb371c0124ee451893a929f0a6c49dc38715a9147656b851d8a2e147659e851c91b7236c566456b8ad624ee54f8ad29273056c49cc6ad158d04a60948ac6926f0e1c49bcad5126f228c19a40c7818e097249acd2b1a811ffe56387ff98761ffa3b9c83b0ee5077e0ef8ad49257135c495c41f15c10c7e454831f915a08f217ec38f05fb0b9417ec31f05f9246e006891b865a246e019891a924b00cc1a4492384fa248e588827692431bbc4f346cd88fe1b3248dc2391237140401649198b720b2a48ac959128d244e0e687749223038447e490b9a6e242e41b8d3892072b2c481c28703a923fe1a688ff96560d2a253c4a7081923f605884e891f7033c47dc0d1047123c621d8ae08b4f030c2d3c5a704b923b672688ed9d7a23b672e88ed9d5a23b61b088eb90763a72472c0b511a1236e26d82d491b32cac1e448d7828a235e587814691ab1f0c2e248d3906218c2468c3ed11a32cb41f548cb90861db2462cad5118b0f34462cb03078d128e56984a38dee128a45fc0bd0c6122d608f88b5820622d645a8ad2917b02d41f646ed8f8a1bb630c8600812b025437648ab959622ae26488aa9177000c12e48b58f8622d637b85f8916726d4459cb5b137522c648e88b18dde22be00188af880a0972455c03f03a5229e027825c914b20b430541f1959a07c60f888a595fa07ca44fc43f0e512266174889990160f1244bc0250291224e15b82d4912319140eb47c98f861f263e481d4910f02d40a34027910e009e0138891817e0972447cdeb111f3824447cdd70c9908861108ad0910f054c443c0ab0295220e56b8883843e0e9a43dc0b507cd143e349850e810f074c043c08703a9216e173835090b3055c42cc15915c1214e1c2885385fe1b82424cacb10931b7c424ca050bb121065028841864612da3ffc32f0ff11dd61a3877596620d3a1e1cad507870f0c3bacb3907891db64be89448c8709bc13146418c86190675786418d42190640a876c8627190c189c64106271ffc189ce0d0627386c189ce070ee90b1e18982c799aa0b1e56682c795960b1e66082c784020b1e163884199ba33c241fc6430ed91a46320869088d719042354655862619522c2c77b0b090d063bd834086ab1dec1aa46698ef619a2185c31306150a9e18982c681af0a9c06bc31301ad)))) (q (q (ReplayFast.packedGroup 6 0x3af4556c5830ff5059e0b38ae0955702d42d540a7814e13a21a8c35115572bec1a7458d8b1a1612071c0e3155702c40a247718d3a1dc647587718ee220fa3e3ceb50f8f27d475b47bd851e0752145c7bd05171f1c145c7c905172b8c145c28b1381034602a80d181a20ce2554c23d155317541654aa78a22065a552c5790b8d2a8e05a88d6937b06ac120462d847a14a631685288c9f193432740ff901e26f207ec0ff01fb03f41a4457b959e15ee536857a954334dc550ca551a710ffe0ae83ff87fe03324e9c9d315a11d066ff87418e823802317c5bb0c5f1a5431746fb872a1bee21a86fa874f0e541d34a9d8efe2b8a287c50f0c5d2a6e5398ae291870e544614a978a82090a54ac221152b087c2fc4a918d1225b2547c17907f9079e0f38144855f1864157ca6d055d2a364ac860095170ccc545c32f151700c461c4a89831608f24c1ca5504b91016204840584ba10167218405880a39122e6c9830b99083675e820d9d52083610687fa915f390c457ce45115f1024457c8af0439292e4078a4a8c17202c305c82b0c152a1e4058a2e950b115c3d74a5f84da098a529ca5f07f9012652a8240805f00bc02445ff82e617fa4e4c87513932d3c43c499b9016077a3ffc88104c516a644a85a992ee253222cc5a908b103be1a480ef869a03be077899a8adf309c3ff44a9939212a6254856e8ffb12a43fe4491895212464e4849085af272416bc4a905ad1a8625486a08c8312a4320431393920c4e254831286a7294c1a9cc2706a520fe254883e8c9f2724327468793921a1a236c9c908d9035e61380d686bf309c1af458d984e1636529858c8aff309c2bfca530afd0a666138298892f294c24b466194a61982005ca530017002c542cd0b1a4110c6254843088b312a422c4a819392386253fca531a1129de5298d0694eb272470d4a4394860d42538c61914e31f14538ca6114e305e43004a618f8a29862d88a6194c218ba3f5c7eb10e129be4c08a698baa21ba024c0490059145e56b85178a3e145e592851694cb076c2114a438882290a531c0a9028d29860218a5f88820d2252ec03513fd296e0d88a5b83762792186c4350e510b6652982d993920b6661382d985b20c36327830d94ae0c323fdc4a90ff711ec3fd46498c920c3a52cc07514b30184063445d88ba0c4252bc95f1bd512a62548ad0840b34c42cd42038406081610282a0836b06ec0da4a5584ae2b42211c5c50847108c3114a5399fa294e1108cfe94a3132425a48399a4620e6697883886e300f41b8c37111fd293e4758eac949b210c526c8450479249621f8924949727c44dd4a498c961612523c02f11fd010e2de804380862b2a1c4c0b307130e240444a4595a629161558a45829a09da521c0430c0129064f888b287df0fbc520cb0d07e128fe69b8a3f84aa34e251ec2ab147b0a1c51ec0d3147b159c1404a3b8c8a26d218bcc27062f314418bc7f9062d28e626584b6946f08f451bc31f0c1527662a085a4865f309c197c32f0ffd270e68c89c39a562762110c2211387270c569446f8a8211ba4e9c0b513a528d63f08df69467353c519c7ab1a9928c611c8a3181660f9a517c74b145f1d3411e453795aa14de29b8a2f96de17d2516c567144d0cbe1978a2d853228b640e8c5094571f2c2c54a2984ce08f2513c4c9096d245e01a89179596245e2de851290f7279443dcb6b13cd190e2028643922e190a2a3c54710f528966ff8a258a563802511c30f144735046ab49cb9bfe268e4d18e0080bf2b2c02fc03d00bf075402fc05f139700a40a349bf813209721f4c3e707d32ce41f448dd86ba23761ac834c8633256418c4071878a01c603883cc8633186446e430f93960c3a16bc9cb05af198c16bcd3105af0b5c18ccd45063319a418ccd5b063319dc18cc319137f11b44dfc7e1137f1a244dfcdf7137f25b44dfce0b137f1a744dfce1b137f26fc41f458593961612510c9cb0631199e4e58666943f272c16b42d993960b62186c9cb0619287656a8a1d84ba287620b8a1d85ce0f2a50dc0ad07d5190e321825c943320dc3744a17870a283617882de941710fc56a4a0987da28261f58a0988c6282641888788103020c040c08103b127fe07389ff80aa00b23e0c3cd0f830f243e0c2e70f8127f629189fd8a4a270214bc525052d206656988198ace20624fdc39708391dce23e84b88d0310bc340c383085515be6ef856f9bf215be2b786818cd61a0670d86818d021dce71587738d121dce71d877392da1dce72687738d3a1dce4c687738ee620fa095cacb025700fc09547fd9c4e1ff671e87fd8d1e1ff64b687fd8d3a1ff632987fd88621ff63fe89fb88b227ee2d489fb8b0627ee75e89fb9d5a27ee47589fb931a27ee72689fb8d5627ee2d18e3293d720dc56749df8996150a4eec4c90969206656988199032277658887d48e87339c3a1c74319d1276e6ff89db911638024eccd4313b3343432349d7899626c20dcc17b037306e42f247cd93be1f365bc89e08f7f1efc3e6c7cd15c5275612c824682270734394408595a202161558085848a0216042823e821f043c089c1130691274e155823e88f32b4423cc0a908f30aac23cc47913a701cc12249d1802e274600883968d5f02d4357c45707cd1aa635486af8d5e11ca4e5cd6513970a4c6b142c5858a272e66a8cdc9393) (ReplayFast.packedGroup 6 0x10ec078ce2101e303c40cec587033b0d740cecdeb033b067413ccacd04f3257c13cc20104f3136413cca3104f324ac13ccd1d04f3346413cc66304f334c413cc59b04f319a413ccd2304f3270c13ccd0d04f327dc13cc64704f31f8413cc6490951077e44885c4833b2d040ceca15033b2b340cec19d03bf12240efc09503bf03440efc4ff03bf08940efc3970c750676068819d856e067627f819d844a06761d5819d8356238a090c27902432b3c090ca6d0243211c090cacb02431864090c7c502430674090c7290243227c090c12103bf077c2bec8ab0afb202c2bec6450afb21142beca2f0b8906764ac819d84f20676567819d8f8a067630c819d95d206765a0819d93320676536819d908e0676565819d8992067650a819d94c20676376819d94e20676021819d82d20676182819d8b8e06762be819d90860676517819d8b8a0676211819d833a2b6213ccad304f32ba413cc48904f3121c13cca2104f32b4413cc21f1489079656981e58912079624381e59596079626481e5807e079628081e584f2079648181e583ca004257ac96d15eb1aac5754ae9908e2ba65658ae99442294253fc3610ee116fe0a685be924705344914a7b864225d2157cacf055f1d2c157c7c5055d29de143892294eb0a641994a639bee297670589f8948702bc2744407880e389a40bc81715a528f655e8a3d8a6228f64ed8a3d8c9a28f64858a4894431594510c4af144315ac510cacb1443288451ec113060128862b28a218ad6288619a8ac6943f0e1c50fc2a107d922fe56588bf83aa22fe04388bf938222fe0f188bf83ca22fe29988bf829222fe1df88bf94b222fa4b1ce3d1c99246e05a814a87a708941e9cad107a70adc1e947c195aa1f0621f87c09193040c4644667823e199e092896280230044333c00f12350d563338354942f287c1aa46698cce19a2218ca1f0cd10d0e2188342864b10c4192468794ea1a1a504ca751c5927e653a8e2a86170c2c53f42c5858a29fa4fbcd5d144127666798a768a97152c56849af91a2282241dc83b15ad1b2e11086ca8c5f18bc563460b932a182a4d3c9d915a1262610f8a3c88df11bc56b495b826e262214ac29305290b8e1718a168b0b2ba42c248e1858e345a177c9f305df1b9443d427389e609ce139844a85bf0bbc16f432b865629720f3cad103cf115c0f3c0b503cf079c470c5ab0d8d079e22b81e795a2079e15b81e7816a079e0f389d891bb21ec46ec9e911bb29ec2a4477994da1de656387798f8a1de630c877992b61de65978779885e1de6376877989f61de627c877994e21de61ec8779935e1de64d3877994b61de64f487798ef2237647088dd945e237609e886e8aff15fc2c2434d869a2b1a0cec19d11bb1b742f946a982be298a123c23f048f01ac123434d94860d321accac706b30d64354ca4311b913be6a0864888e73ad4239ceb708e727e4239ceb708e711cc277c6a909df27dc2774af39a46270a2c0c3d90b031bbc2c0c58104c51bb63768ac695e31bbc4f44a9d82d608f21c9cd37072734e41c9c39315392bbe3448aef9c762bb64b68aed9c9a2bae4c687719d4a1dc674a877189ce1dc224bc4970b392ba6686857e955b3a94556c4e7155b1a74556ce9515591f5e3eb8ac691cf056c0a448e389f6209e471882791ce1f322c0c8270b03203c2c04a819c162a06475878d94ea1e363c6898c83af07640ebcaf503ad0b1e1638a76920b241453b45319c122a020ddcacf03771b740ddc9b1037706ec31042598dd6096615982598482096612c853184a22b82203cddf080d0286050853095cf2b34573ccd515cf080416c4ae598a20a6256fcc6515bf058c63148c982462322491c2b10501059e631816782ca059a13dc08f11f9036e56980db9246036e13d80db81b6089a4c1cd37130734e412ac255130527c64f88adf904a27a256ec1e3047d051615b81448c971614325c92b0c952b6e05a8adb856e235a45dc25511752b6609d8ad982662b6609c8834959334dc564cd391593242c564c257159309542cf47bd83f61ef2184c05d06112b161418280956b087c23747ff9bfe1ffe70087ff93b61ffa547ca8f0c01257e660895f9596257e566895f99aa257e1008ab4911f2a04447c95f111d101e6f98abc8803390c200ce4508031004203c40715c12b0e4c68ac38c863932560cd5b144115be2b78332818f018c0634a3199e229da175c2eb14612afe1b5885a87cf0e6c1f34abd9c0e2a0217cc2b705f10d761ac835d86ba165a187ca81061f34ac187ce07061f35041874ab58666125a4d1c06b134701dc468431d86d60c721f3c0b107cd0c3e6f9830f9aae0c3e1878dde923b068c2d244a99bee12a633584a988da12a66eb84a99c6612a66ef84a9895224766f9891d9c862476722891d8626247648e89a39bfe268e6fb89a38cd6268e23689a39bae268e71989a39bbe268e25489a39be6268e20489a393460c4a1f4ce0b07d31a241f4ca7507d325b41f4ce2b07d31a741f4ce3b15690c0e24b8d1881770fa405dc0bb060702fc181c3e7060720c41814abb892e191a1f8c41707e1190e72186439c8a190e2048643923a190a55cce0715732a047134ab78dde279255ac8ed107d146e002857287e30fc428dc3ed0a370bd428d4ab39446377a558cd57061d2abe05a8084955b23ac556cead155b)) (q (ReplayFast.packedGroup 6 0xc8c084cafb02132664084ca9902132a4c084cacf02131f0c084ca6d0213055c084ca9f02132bec084c5d70211055e563815792b2055e30c81578dda055e30a81578af6055e2dc8157950e22ca0a8c6110af50426568810995ae04262a0810989120426243810989b6042602d8109856e0426068810991f6042622f8109816a0426531810989fe04261cb810982a20426112810987b6042628c810982ae04260ac8109848604260848aff821a2bfe07a8afd8a120d222f2c7c30bcb1b7c2f246db8db62bf64f9854295f72a7c57dc32315f7136c2594af9856e16ba57bc4cb0979292e5678a4b8db2292e2f28a4b836e189a4ebc6190af5111e37784479372111e5258446917f203411e4735837226e2287cac70a1f1f2c28745d78e6a2b5a22ec54508b90f7e1ef85d68d531aa445f40598472016602c83d4840f081c12e43cf856e0f3a39ac3230e6b1cd44ebcb4313af2b3c4ebc2e913af136c4ebca6d13af1b7c4ebc4b913af132c4ebc9b313af2de44d847518ea2275a4c7c97d131f293414d4735959e1cd6174873589b61cd639a898f9332263e536898f8dbe263e42089b28e6b0ba439ac4db0e6b263c567442b8e6a10ae21a842a931f25c44c7ca6d131f1b7c4e2414f856e0f52096c577025b07ac096c40d025b0efc096c25d025b072c096c14f025b019c09642ed949a0bb2316c74b131d0e861d0862c95eb06ac16a424b833e092a530cad114c30adc5304aed900228c2575c05b15d70adc3df4ae99d8a160a37fc20703e9185637f861589e6185630a8968954b14d428447f594da1fd253fc6db14ff27cc4db4a778a722b821adc35b149929c642089b294c714e422e43e58fc20f92530cad114c314fc530c1a9047d28863e18a21945e17e24fdcd1713cf24d4558458f8992163a3e8c5870fa31f444ec497f8a8227ea4b8ca0509791b3e37286ce8f7f117c55146f389b612ca2ebc9ed0baf27bc2ebc94b0baf25c42ebc97f0baf112c2ebc7bf0bad18be563862f8f9618be379862f8c5e1bba2ebca030bad270e53689c38dae270e30c89c38f8a1dba0f3c5b303cd25d63e285f8923b35044fb49038fc2298a1f2cdf707c9238e5528308917f058c12e4317958e0c5e61d83168f1b3a543c6ce330f1b38ec3c6c68f15e9113e22789c08ef3382c343434386521bea166c34305991b462a086d1872e1482069c22701a51abe34e86af9c4e1abe41f86af9c7a23b2324c9590b51182e110851482cf059c63245ef906217be41786ae8b3739241b040d381a629da2bec46303c912a61948a50882b262c6fb43e59c161e321edc2250c750eb6148829685a7121c169c48905a713fc169c8fb05a702c416943a389120e8e27f835d872e23f21adc26709fd0d662d98974869b0d0453f43258dde0c9637889e6861b199c13142eb8d162bb2143c96d15d507962a088bc81b7288406dc0db03cb12b40f2cacd03cb052c0f2c32703cb0cb40f2c39703cb1b24568414b95a2043e2a0810f84462472078c22507c9036e56580db81b603c60ed80f1807e03c6078810f8992043e394810f8b2e043e089810f8876043e222810f929a043e231810f92ee043e4be810f83ca043e243810f8912043e47d810f959a043e26c810f81a2043e27f810f872e043e058810f917e043e087814a83cb2b2c0f2ca2114a1076e194830c82f31b442f540db958e036e06d817981e205e65658179899205e650a817992b205e60bc81db9332076e24381db9682076e24481db895a076e56781db94da076e30c81db8f8a076e53081db8dda076e53881db869a076e02181db8692076e30581db86b2076e56881db83b6079630581e5958e07964ac81e58dda079602181e594da07962d481e592ee079641781e5885e07963bc81e590f2079656681e587b60796393854283b715040edc1e503b710540edc42f03b713ec0edc1db050f2994143c19b050f28bc143c263050f0994143c6dd050f0bac143c52f050f20c452d41e594da07964a681e588c6079605a81e583ca0a1e27d828783b60a1e532828783360a1e110828784c60a1e36e8287959a0a1e2978279906e090a0f2c3a303cb0eb41f64179944205e60bc81e583ca09e656882798a8209e61118279923a2b320f2c32703cb0cb40f2c39703cb1b245684179959605e65108a5081b72b2c06dc4c901b7288406dcad301b705e406dc03f01b7240c06dc1e501b505e6567817995a605e6510817982f209e62438279891209e613c8287843e2b420bccacb02f327740bccac702f325640bccacb02f32b4c0bcc61902f30c9c0bcc32d02f3089c0bcca6d02f313240bcc27d02f30a4c0bcc3fd02f318040bcc04302f305e4143c287064b0c941adc64506b722441adc5ef06b7078456643258a5e0c9656883258d920c9615583258a820c9605a8325870e0c96122832583b627aa143c327050f0cb4143c227050f0e7c56841e583ca2b3206dcad301b70a1c06dc9dd01b70c9c06dc0db064b078c566427995a609e60a682798eee2b320cec26509fd0486192835a81e33bc4078cae901e32d04078c4e701e33a54078cea501e3211c078cec501e32b2c078c4c901e3375c078ca2101e33304078c2a701e30b14078c00b01e32b44078c12101e32b1c078cc3b01e30c34078c72901e3227c078c59701e3044c078c44501e30cbc078ce5501e3) (q (ReplayFast.packedGroup 6 0x8e24eec8fb13bb08e44eec0550291020604084168fa701bc3e949b383f226ca402c4db100b0c8c40249b3833e07ca4d8c0a30f0909ee47d827b806209ee13d823883b319140ecc6df03b1268e26a8804836b065c0dac1b504c5263e56b898f8ad6145a4c0cacd1303136c4c0c05b15f123662b389dc80eb01d446cc06907d9228e56a88a391b20f1a3e9cad50fa701dc3e9c8d90fa5202e00f880b8032202e055880b882e0fb23fdcac70ff718643fdc95907f91f4e03b87d380de0f1a3dfc3f90f7f02ac3dfc15301991ef63de8aca8a8f0bfc2a346ff9d7a18be2c1862e8b871d342e144c389a2130e26184b68db7134425b457f9a4615fa315c9810c5718ac47c4145815e05120ebc1d71595044608886db822a074a35cc2390d730cdc4ff46b598a21ad63fc835e8c5f11ec317c7fb0c5f1164317ca9f0241182e31485c2840f339c103cce9040f2b34103c7d3040d175e56885d7833e16921c1c3830d7117261f685c988c621ba041c0830b9302641204591905e16464c0886e82130c8c084454383562792287cad10a1f06a42c8445b95a2116e2af845b8a76182a1efc7b1081905a63e585f8825b0afc57a410995ae0426567810994da042636f810989b60426084812d8e0e04b609681698e9a05a65178169901605a637881698a1e26ca096c109025b2b3c096ca6d025b1b7c096c7c3025b136c096c57b025b1844096c6f7025b202c096c12d02d326640b4cb4314e104b6567812d8f8604b62bd812d89b604b6084812d8e0e04b6308812d94da04b637b812d901604b636f812d897204b6265812d8de226ca084c4db0213150c084cb4302132104084cb4302132664084c3df0213016c084cacf021329b4084c6df02131f0c084c109025b26cc096c80b025b04b40b4ca2f02d32b440b4c26502d30adc0b4c4ff02d302bc0b4c16908b7136c51341698bb205a6406816982d2116a096cacf025b29b4096c999025b1b7c096c489025b121c096cb43025b0f7c096c05b025b1f0c096c109025b175c096c4db025b15ec096c197025b1864096ca87025b2b1c096c4c9025b0344096c597025b23ec096c0d3025b0dac096c5c9025b0afc096445b958e116e22d88d68a8718bc2a1c5430d6b0f7c35ac05b0d6b2b3c35ac6df0d6b1ad436dc74d0db72b4436dc2b70db71b6c37fc4db10091b6e37886db901a1b6e3df8ac68d97067c37f46b5959e1ad653686b58dbe1ad63e186b5832e1ad635a86cb89b6201235ac17b0d6b292c35ac2630d6b203c35acb791361150e26d85438a861ad626584b88c5f136c317c4cb0971150e1ef854380b6150e567854394da150e36f854389b6150e4d985439016150e2a1862f945e18be568862f856e18be402862f901a18be3df8ac68a872b3c2a1ca6d0a871b7c2a1c1dd0a87150c317c7c30c5f136c317c1970c5f20140dc450f8996143e420850f968612e21efcacf07bf29b41efc6df07bf1f0c1efc4db07bf2b5c1efc6db07bf26641efcb4307bf0f7c287c7070a1f1c14287c8410a1f26cc287c80b0a1f28bc287c15104790f7e56b83df8db60f7e5a183df8a1e0f7e08483df89b60f7e1ef862f95ae18be36d862f968618be26d862f908218be44e862f912a18be56b862f914618be084862f959e18be3e1862f95a218be2a0862f8d9618be536862f8db618be36f862f878218be4cc862f8bae18be4d9862f8a8618be460862f8c5e1ad62bd86b58a5e1ad651786b584ca1ad627f86b581661ad612186b58d6a263e4d1898f93d6263e1b6898f82f6263e264859687bf21041efcacf07bf1f0c1efcad107bf15041efc6cb07bf1b7c1efc3c107bf12241efc48707bf2d0c1efc99907bf29b41efc9b307bf150c1efc80b07bf18bc1efc3df131f162c4c7c7bb131f14044c7ca2f131f1adc4c7c265131f2a1c4c7c17b131f13fc4c7c617131f02cc4c7c52f131f27ac12146db959e1b6e3e186db8db6263e4ca898f931e298e3838a638dee298e5178150931f2b5c4c7c109131f2b3c4c7c50f131f1b6c4c7ca63131f265c4c7c995131f28844c7c103131d1b6e56786db94da1b6e08486db95ae1b6e28786db8dbe1b6e26d86db8db62bee3838afb8e0a2bee25c8afb94c62bee1568afb89962bee39c8afb93662bee1ef8afb90162bee51787008db7136c36dc6db15f7132c25c46db8db62bee57d8aff959e2bfe3e18aff82122bfe56b8aff8a1e2bfe5688aff952a2bfe5368aff8c2a2bfe36f8aff93662bfe2a18aff90162bfe5178aff84ca2bfe1ef8aff8b162bfe2b38aff85522bfe2c78aff873e2bfe5438aff82f62bfe0d18aff8c2e2bfe50c852e87bf27bc1efc9ed07bf1f941efc7e707bd1b6e36d8ad695f72b3c57dc7c315f7042457dcad715f7143c57dcad115f72a5457dc8a115f70e7457dc56715f717e457dc74b131d143e56b850f959e143e36f850f8f86143e26d850f8aca143e259850f9332143e243850f8912143e1e0850f8856143e563850f8c32143e2bd850f9082143a543c17b088d298e2b3874e8db72b3c36dc7c30db7042436dc5f90db7159c3a7450f94da143e36f850f9366143e36d850f9016143e2878a638b7228ba30ac80f1481114e2b28453912a0cd21b4c36d06d309741b4c2f506d110ae229842b872a10aa22dc46308b7116c14d45cd94f217320acc4890de5055e0cf825c8213) (ReplayFast.packedGroup 6 0x2b4459bc1a3134d2cd645d8a48937f37cc4dfcabd137f26fc7004b339a4634aa45dcaa111752cc60cf8240965f211c597c3290ed91bfe75686ff8d3e1bfa596c2e7069d2ca60688c38841b3ab410641f790de07de0fb887688331064594c1cd06012c8e5668b2380aa053a590c567164315ac3804421908610823f9c32d0fe51d4650287509177242c45dcad11177000c45dca3f04b90cc668b83318cc20cc616b83319a6e0cc669c833192160cc645d8ad080e70cc4259406980d201ce039824094bf1ed452fca5f040d2c7e10f8ad0905308f4414c829146d2c4e2b28b1389122c4e19484b4960b026c582c0f5160b03e45704b01870e18c257cc417135d028e04680a3814613a2543c04f0291158e230856294fb02541594a7789a229de26c8ae0850b3b14142c7df0ee102f605e828493bb277453bc23914ef294c1df4a65908e29962648a65807e030a529cacd14a70adc529c0550b59292e1c68a4b8aca1f8a2dbc5b7147b17441654a218212288620d8aca940f007c41942879d2a0a1e71e82878d1e0a1e57a82869387389c41fce3d107f1a3c41fc96d107f1a7441fcaf9107d18ce50a8632937f2af44dfca3d137f22046ff473b8db21cee39d861a936711ac4d8c4751c9125fe2a0897f816a25fe15b897f817e25fe0a3897f80ea09724bac15f019922de2b3888291372b2c44dc6f70bb11f7e26a87df88fa12ea3dfca270f7f042456540eb95aa03ae56380eb92b203ae3e280eb8c3203ae07585b08e330ca451345618ac21c621f7c83107df20bc1f7472d80860f5a38cc45506211c5e2998a768d97115c340425984b22b42185c30b0d97339c365c2c50d970a9c365ccc10d9732fc365cb2119d116f62a58a7c87172b541c5c38b116d133e56584cf899e281a022cacb008b16f4022430580860c12354c74b13851a6e27a8b048c172a1c565405380a62b32215c3210855181e34d86a880b30164566458f94a62b1a294ca4b1595119e4bf8ad6829f053c566444393662b32214c6cb159905a60b48ad2884b25d4569441b8646163a1d6c443075903c60788ad686cb2b5c1b2c4670a290c6e18d8ad2869b0e445804315819e26c2049c0930f7d069e44d852883170c54721416f803a05be00c8206803f008c00fc01f040d054e15f823e825302cc094c4e902530ecc1f6408b958e022e0a9808b811604a2076c6070c1503ae5478a6481ab10a406ac42501ab0354075c0eb01db03b40b7cad702df13fc0b7c88315a1037e5898ad481bb3a540d340d595ae03561a680d581aa037656980dd81ba037e0c580df96be037e49780df81be05be214816f82de0d965688365884a0d964218365959e0d96517836481bb2b4c06ec42901bb062c06ecb5f01bb05bc06ecad101bb035406ec42501bb037420dc0d9083713fc20dc84308372b3c20dca2f08371b7c1b2c7e30b890d36243834d891216ca0c5cad30317250c0c5c843031721140c5ca21159d06265108ad281bf1c5c06fc7190c0103564a180d581be03560c580d58442035656980d5927e035656780d58f8603562fc80d58e0a035652680d5831203563ac80d5958e03520c5c18b069b10941a6c429069b2b5c1a6c515069b1504568418b869a062e567818b81be062e569818b83160d963a58a4c869b0d341b2c0df06cb2b4c1b2cacf06cb1f0c1b2c94306cb17e41b2c70506cb1834526434d958e0d3606e834d81b20d3627f8ad6834f38cc0d3c6ab034f0b241a640f381e6069e1f982a481bf24fc06fc0df034f2b1c0d3c1a706cb1f7c1b2c26b06cb29341b2c18906cb062c1b2c759159d07ce0f98365805226fa0d3c0df034f2b1c0d3c0eb034f03b40d3c095034f10940d3c92f034f24fc0d3c429034f106c0d3c847034f00040d3c1a706cb037c1b2cac706cb186456741a795aa069e58c81a7908a069e25a81a7962e069e17281a7878a069e28881a7834e0d96567836589960d9656383658c260d963ed83658e720d9636f83658e5a0d961b286ee834f069c58fc6f1163f062458fc759159d2c6e423890e963313fc56b4b17908e2942544cad315131bdc51041a7834e2a22106ce9504192a760d28a9c80cf01bc033c06704812c5617483c4862b391418ac4090629083674c820d9d4a0836273820c96270b941e24b118a22154a105c1fb0417082c1684b0f899223fa0abcad302af1f140abca2f0bf1014e24c805383e6014e0298156805307cc014c02905a9162e4be829a8637162c18dcb6106352c360d582d49617023c4884b0780e22c1e06383cc954b14ec5524b05959e2c162888b0589da2c162978b058f0e0912581c4890b2526464c882389603023c1ed4aff88be051a01dcad5007710fc01dc03b14392bee54f8ad28b0738f42c1c68f0b0725b42c1c69d0b07194c2c1c2cd0b0711642c1c58315f33af457ccead15f323ac57cc98d15eb11d4726415182a22b3a1c2cad5070b0e1457ac2e50795243e26584b48fc7144428b45e988c617a622b894889632b2c258c5bb096317a4258c5d909631f8c258463383d618ce20686338c660972483c907121f243c5714a71906229c641783ea85e720dc31342e185c20bca531c46314c725dc1f6457d8afa2b42210c9770841291e526876c8dd3067c374c1f30dd30264374465b812a196e32d85c4804b00dc012c025028d27fe13f89ff948e))))) (q (q (q (ReplayFast.packedGroup 6 0x1936566864d938207c201bc037112d005e49d8ad680272b5c009c3950c1d003e00b800f801e004e009864d95ae193627f8b788a632af4298c5310c9b295c3264893812a224e30887d19416037a26fcacd09bf016c26fc4df1125190657287d0881f3a54207ce99081f1a84207ca9f0c81102e207840b8816270251dc3291477159425f4a0d80b610da3fbc565095116d62da8a3c8a0b1fdc28249d1869a13fa4afc54b06c924e609089398ae20b3249acc65126b318c49ac967126b24e44e5476789961d9e264876795961d9e3ed876691b704ec4f548a3959a228e02d88da8aa32b3c2a8c7db0aa1143628688a389ea228a10dc21b1485241623e8b548b9b284c2e6c7e70b9b2a642e646ff91d61bfa106cea5041b1a7410648f180e223c603b88f189d6091203bc07711e301bc1e548b195aa22c645880da85770aec18848b185d213e2439c03f10e71324439c43510e70ca4061482d90722b020e9c08703a7074c416c8b114751646567859194da1642315c9010c551bee19486fa900b1594402c56b12951d4e28c87539686107224ecb6b093b2d0c40242a385462b12240c463090325f446b42ff89aa0bfe24082ff85fe1272374c5110a3919c65af8aca8cd72b34335c6e915a1164656785918e9a1d4a2acc82d146d133656584cd8b72144a20fc13d11350a5e14482978ab20a5e266829685e30e1c178c23905e3089c58540b98cd602e633880b994ae37da03fc07f0173314405cc2990173241405cc95f155d01fe03f80b9987602e619780b9920a02e64af8aae80ff283403fcad100ff0b1c03fc9fb00ff28fc03fcaa100ff2b4403fc21f00ff353403fcab100ff2b4c03fcacf00ff1f1403fcd0d00ff2c9403fcacb00ff2b3403fc2c700ff257c03fc2b700ff27ec03fcd1700ff0cbc03fc93500ff30e403fc07f0173087c05ccacd0173343405ccd1701730adc05cc05b0173136c5be407f80fe02e601880b980aa02e642380b996fa02e60fa80b9942a02e60fe80b9969602e634a80b98ba602e62c880b992fa02e620180b990de02e60be80b9906202e65b880b995aa02e63618b0080ff2e0403fc9d100ff2b2c03fcad100ff2b3403fc2c700ff27ec03fc4d700ff107c03fc07f017302e4178c05d05e3013c178c25d05e32e24178cb8305e3134417840b992fa02e656580b995a202e610f80b9964a02e656780b9959a02e66a680b9956202e668680b9858e02e668b80b9926a02e64fd80b989ae02e620f80b9856e02e656980b98f8a02e65be80b983ea02e650a80b983fa02e60ff80b98d7e02e65a580b98d2a02e62e980b985e202e642380b9817221ce43988f18b2223c631888f182fa23c620b88f0941b0b1c557407389b601ca478cb7115a90bc650a82f195a20bc659282f180fe0bc656582f189b20bc606282f18b220bc658b82f194ca0bc62ab88f0818b0bc4062ca0d018b03143184333865e0cca5c5c4c90fbd045e08b8148964f0884593c56b164f2c9c2fd4b89864e2e261968b808a5b14b42414b87899212e25c1c4c90971224e56688938352224a1f4c7e107d319dc1f4cdf707d311b41f4407f80fe2e0e5c18b87858e2e1e5578b8792be2e1e1978b8798722e1e5658b87959a2e1e0188b87801a09fa5c2c2ad01b527ee56889fb9a4627ee10f89fb9a1a27ee6a689fa9707121c5c0c6c715a12dfe66e8a3096fb0b545becd4d16fb2ac449acad1126b348c49ac23112692c7e54a8ad095e72b04579cb1f1a9924d669b8934955f2bcc557cab1155f2b44557c21f1a990e9e5578ad0863b15941d3401d8046007600e831c902f087c40b4a8d951a2b1a5bdc99911052de656b8b798aca2de636383a6904320845bcc809146d16a64ac85a896ef34bc6a24b75908e124a035c06b16eb01dc1f642fb94da0bea52fc74314bd2dce13786f496c71294206472985ca1ca213ac4ff162d09c656b8271959a09c613a827184e22d8e0728b6381c22d8e27f8b6296e325645b7c6190cd9286e56a8a1b882e286e50d8a1c8deb2b5437ac3cb0deb1bd420b4b6b89b62dae1918a2693a72b444e9c54113a512564cc8495942a125624a89e88937266424dc1ab0937126c4f143f1815a2b421b8c37107e10c7620b831d85ce0c7259ecad7167b220c59ecb3d06c92da632281d296cf1f2c5b3cacf16cf28bc5b3c6df16cf18342e24b65874e2b5a5a6c271169b09d45a6cb4d16cb2b345b2c0e516cb2b5c5b1cad116c32cdc1cf4b5f807a2d7e0fe81d496b72a941b24b5992aa2b8a5abc17710f12d5656b8b558a7e0d920bcc6e502f12cb651789a489c31cc43a242d180ba0b460d588da84231384188420b841608464e0821195c2084610882d086d70dac5964b5380ba2d4e50a82d4937726ec5a9cb5d136d251e4a4894796e6251a420c4db10812d4627f8ad6969b2b5c5a6c489169b121c0a64b0d961a261a5a5ca3f1697167c4854b4995aa2d2620b88a2968f186c5a3c6590c3d2d1629587749683285425d4a198b6e286228dc9670a371ed428dc51b040d0d3e01c834e80a7080c029458f8e5a163a4d2c60d134918b631682ac967f29b4075462d8c5a2b3a59dc82f167729e459dca1313d12ce65678b398f86054244dc1031137042c29cca4d0a7325dc43741ad835a14e60d885528a671b7c44d44c78a72131e29984c78e2e131e26383ac966f) (ReplayFast.packedGroup 6 0x3434558cab116d3348c55d4b3f8f92077a205cacd08170b54205c49908170ae4205c40b0d7d2bde1498b68952f144428c487d906e21f63bf887d8f1221f643e8ae2941f2094507c837152d273e2a589cf8a7e27a22fac9f30beb1bbc2fac3d90beb185c2fa40ff8a5203fe0cb80ff84c603fe37780fe80a7014c56649a3959a268e02d89a3856207aa443ca31110f200414c46a186ae1a82029c3f900a70fd4029475b95761d6e400864689bf0adc44342138526084e3cb852e83e70ca40f9c00103e710bc1c1418d9726063656b818d93320636566818d8eb60636566818d8426063626f818d831a07ce5c981f3816e07ce56b81f3933207ce0f989a3959a268e5c989a39332268e3e189a393462b2a0f9c9a303e72b2c0f9ca0f03e7159c0f9c56b03e717ec0f9c2bf03e713540f9cad103e729840f9c53f03e706a40f9cb2303e7141c0f9c4f103e71b1c0f9c24103e70b840f9cb3903e71f4c0f9475b95a61d6e2b3875a939b2cfc56a45f595aa17d653685f489bf2b4426fcad709bf137c4e6c399139b084c4e6c6f1139b09944e6cad7139b02dc4e6ca691599137e57b84df932e137e4e684df939e137e37884df89be2e565268b95972e2e565ca889a972f151c5cbc463172f2e544374af78de22bde1098af7816e2bda5cac05d029d2e4e56b8b9384262e4e05b8b93865a2e4e1938b9394d22b3257bc26515ef2b5c57bcacd14d32b44534c6c714c1288626a8b0291472b34451c2b11145137e56884de941f124c56b41038206283e5268a6891ab0ba44e247cb8a3e1f2e56787cb8a221f2e36f88d483df1f2c0f745e58bca2b2a486c82110712426127883c8c07180c484c90d121324241314657812a14ba299c0951439107e567841f8dbe107e4ca841f901a107e50686f08427107c109cad30427084c299cad70a67159c299c9990b25133e1998aba8577118415d441f883e133a27cc56509f315ac14d44cf8e922b3220fc41f15a10bde02d82f6883f2b3420fc221083f084c20fcad7083f089420fc21f083f088c20fcb23083f2b3c20fc6c7083f09fc20fc41f099f18d4267c47f15a9107e4cc841f9346107e565841f95ae107e4e7841f932e107e4e6841f932a107e378841f949a107e45a841f8ad6107e57b841f8a66107e20f84cf85fa133e5108ad4883f04f420fc41f099f21bc267c463099f0e5c2a3433b92ee0cee45689448427135456641cf908e073e19181cf92ee28f20ddcdd7037729740ddc9f9037720cc0ddcdf30377007c0ddca3f0377377c0ddc30313cd064e2568193895e064e0818193824a064e5678193945e064e59c81938c22064e0918193864e064e45081938c6a064e5c2819385d2064e19d8193832606ee1c381bb8d922b420c9cacf032729b40c9c4f90327073c0c9c5370327255c0c9c9530327064c0ddc263037706ec109c213099f133c32bc88d0caf195c507429985322e4e4ec8b9399aa29d249dc58712770c0c49dc93b197d20b6330882c970716745c1c8211707198c5c1c83917052c364cb8b0c93bb277456640d796f2035a4fcce0d13f128267068a088d0f3834343498b9c16282205cc98b01712e464c58df88fc31f8405c4b8f8fc237e24fbcd4313ed2ac66a18ab086170c2c68d4b6786163472005c30b00150b161628d1a90430b1468e459d858a002a1a9c3530b39191e1a986468b0f0d4c68c432f865e161a32ac32f0ca90a6614c858685ff208411e421b802a0bfa006c00d043528360818b6681d703ac5674419953e1062414ca4d1051275e4eb8ace902f2834566431d863a2b5a2b1c81715a50ad615a8562805f0394017c32d005d1d4e56b87538a821d4e112875387361d4a282c505158d0bd63a98ad6852f10f414b401d85ea00720bcc99702f1236e09888da971b25e45c6c31f12a10d0e2b283429703375c5be4533959614ce3e1853296af2d2c5184a1799aa285e1858a17858e285e5ab8a179a9a285e50b8b8197022b025c4c45715b520b6331882c97072b0450b482d905a285a5c0cd1d10712df65c08b7d8cd22df65be8b8399822e0e1538b83858a2e0e6868b839a362e0e163883897032df45c0ccc117030a9c5c0c2c51703002c5c0c6631703343468d4b7d96fa2e0666a830a96fb002c5becd0d16fb346c5bec66316fb10c45bec66916fb20e45be4ae595ca19525becd4d16fb2b3c5becad716fb33545becad116fb348c5becd2f16fb35145becb4b16fb28c45beccdd16fb0a9c5bec989197d2de614c865496972a845a5c16f16971d0c5a54b5f872e20ea5abc00b16af34743314b5598a22d563fc80d6964b068c0fa4b0b957a2c2e2988b0b90662c2e00f85848c6f37ac31bcdf3111d17fe26484b688cb18dc232c5e106110af60b885fe84230af4108c46504212c064b38b0195be2c062cf857286231364188c46106212b1626c83108d4b1a9c35242f980b60be23ecc52b068d1c0615f870185521c0230ec7d90c392abe4238aaf865225320f6cacd03db083c0f6cacd03db0adc0f641db85d2076a525c9791299290e71982c893633a544d8c8eb1363103c4d8c46b136339544d8c5651363292c4d8c47d0ee124164828ad680f7388c03dcad500f71a9c4d8407980f601e603c8a43934e2b3251ecb5710dd282e4cc859292770804566488f911e2af244bcad7112f0e5444bc5650a3d)) (q (ReplayFast.packedGroup 6 0x1e003823383fa08ce0fc82338d8608ce50e8233969208ce57b82338a1a08ce288823389da08ce17482338aa208ce4ad82339de208ce1638233942e08ce41c82339a2e08ce5608233966608ce5118233817208ce23682338d1208ce11983c383c2091a119cad5046711d4119ce2304671274119c7ff04673a54119c4c9046738cc119cdeb04671054119ca5d046738ec119ce4d04670d0420d400780ba001e15f80079786001e5e380078f8a001e15980078c1a001e3098007812a001e56b8007864a001e5a180079332001e2648007881a001e26c800789a2001e762800790aa001e15f800780ba001e0fa80078356001e21b8007881a001e50a800795b2001e6f580078f8a001e15980078c1a001e3098007812a001e66a80079a1a001e18580078992001e3d180079a9a001e71980079a72001e56a800788ea001e711800787f2001e0038233939608ce1e1823385d208ce778823384661c8e44b8723857e1c8e391891f8006247e20b891f8b5a2b4244bc2c7112f285c44bc839112f345c44bc677112f2b0444bcb33112f11b444bca23112f1a2444bc415112f297444bce3b112f037444bcabd112f37cc44bcdd71bbd215657b8855879221561198b108bdb1cc42f6c4f30cd9106e38c8bba84671b74119432580ba0c9615f832597860c960b58325978e0c9626483258f460c966a683259c660c9669c832595aa0c9623a83259c460c9666a83258f8a0c96686832585660c961858325812a0c9630983258c1a0c9637883259d2a0c9620d832580ba0c9615f832597860c960b58325978e0c963e2832585660c963068325812a0c96309832589920c9656a83258d860c960fa8325886e0c96206832583560c9650a832589b20c962688325800e0c961e1832585d20c9619285ed800617b620b85ed8b5a2b42192c6f1064b2b64192c3250bdb098c2f6c6ef0bdb152c2f6c22d0bdb1b742f6c95b0bdb27942f6c5ed10ab26dc42ac89710ab299c42aca6b10ab215c42ac86310ab06fc42ac21510ab2d644a4441b95ee106e1e4841b870a106e174841b85ce106e288841b8aa6106e2a8841b92b6106e0d0841b858e106e50b841b9072106e68b841b9582106e599841b9446106e05c841b88da106e344841b8466106e35f841b95aa106e291841b8a4a106e526841b923e106e20d885590da215642a8a3b89d628ee1f889ae923f3bc448fc1fb123f1ffc48fc4e7123f3a9448fc4c9123f38cc48fcad5123f11d448fce23123f0afc48fcdeb123f105448fca5d123f38ec48fce4d123f0d0448fc69d123f247c51dc1e114770fb453b491f89ce247e752891f9476247e72a891f931a247e475891f9d5a247e75e891f9d8a18ba1f6cad107db15041f6c0ad07db091c1f6c3ed123f1b1c48fc0c9123f00d448fc32d161d08ce322823382d608ce378823380ba08ce0fa8233886e08ce2068233835608ce50a8233906a08ce0b982338e3608ce0d0823383ae08ce11e8233949a08ce2fe82338c7a08ce48f8bb2800f05ac003c2b3000f1834003c6f1000f184c003c511000f1494003c553000f1544003c2a1000f1914003c1a1000f1b74003c0070467075c119c23d04672934119c835046720ac119c173046728f4119c9e5046717f4119c2330e612f262d68ad0978f0afc5e3c3d515a129f653e83c8978b11845e2c45113f92f0e5e18ad68d5b1ab40a44bc397862f162128a7f8f8a29fe02e8a7f891229fe2438a7f856629fe04a8a7f829a29fe3f98a7f844e29fe11c8a7f89ee2b42053c7f3014f029c11c472384c61c8e377872394fe1c8e39185ec97772eec1424bc395ae2f0e2128bc38ace2f0e4418ad095ef1f1457bc8c515ef0b0c57bc5110c45021610f8084853f2b3c14fca6d053f0acc14fc29f15ef2bdc3104bc18c8e2f065248bc19bae2f063278bc1940e0b623b0cd390ec31d845674ab788fa2ada53dc38d14f710bc53d4bbf8c9e2efe51f8bbf954228925dec15b16e12eee72a898c977338ec476c8ed0c5d2ede6958ab0976b38ec5dac68b176b393437fc96d0dff263437f4aa388ae2a8a452c6a7114b01ec452ce4f114b0d84452c3410dfd047e08f88a5824a22961a488a585d2229637888a4976720ac51e4bb19a9a2ec65668bb195962ec61008bb1858e2ec61818bb196662ac21e7c3cf15a123161e688c5918a2ec61e38bb1958e2ec604a8bb188822ec63e28600975f118c5d7c977175f02d405f496792ce081a316c62d01d52e3e6ef8b8e96df1f145b74ba18ad62e825d6c9951369275656889d58a6a27525d5c7a71289232e00088cb959a232e61c88cb81a2232e4658bab855a2eae56a8ba9869a2ea60a58238974f2b345d3cad1174f2c8c5344493866e124a5d2c333174b2aec5d2ca49174b37ac5d2c64f174b24d416c470f94921c3e5a5858487070e0c18245cb9bc216221c1c7090707172c387410f821e0e0a352c42f070501ee352807a97472a7c5d0c56512892e7e0e68b9f885e25325cec4b9173b2d0c25b42b58a8a0ad25cdc77917372e4c3434b9994ea2aea5cbca5f15752e567268b959c7627e652e89f993f22e4e52b8df296d31b7c5b4c7c316d32b5c5b4c55316d32a5c5b4c7e316d3121c3634a878dbe2a1e5358a87940627120aac155150d27661c389d9802e13ea46cc99911b10cbe19789d993b22da666a83329563) (q (ReplayFast.packedGroup 6 0x76656081d99872076623681d99446076619981d98d12076620a81d994ba076671d81d995a207660ec83ad8b5a0eb625783ad80ae105a0eccad903b32b540ecc3f503b322ec0eccd0d03b3348c0eccabb03b329240eccde103b318dc0ecc0dd1de1071616181c585d2071617381c592b6071641a81c5800607160bb81c595a207160e281d98a82076612a81d9816a07662788244838b2b440e2c541038b09540e2c0b5038b26bc0e2c245038b13d458b40df8366037e0b580df857e037e02e80df881a037e50a80df891e037e0fa80df8356037e00380df95aa037e1e280df8792037e06f81c585d207160e281d98c26076630681d98ed6076637881d995b207664ad81d984c6076600181d9969207662d68ad0838b05ac0e2c2bf038b01740e2c40d038b13440e2c4d9038b07d40e2c4c9038b1f140e2c3ad038b155c0e2c2a1038b07640e2c081038b071428ec6f10a3b099c28ec5b515a1071602e81c5857e071624781c585d2071654381c58f8a07160b581c583b207163d181c5881a071650a81c583ea07160d581c5837a07160e2851d84ce14762da8ad0875b05ac1d6c2bf075b01741d6c40d075b28541d6c48f075b07d41d6c1ab075b13241d6c7c5075b0eb428ec4c90a3b1c6c28ec8910a3b286c28ec33f0a3b1c0c56c43ad8b8a0eb653383ad94d60eb61d6851d93321476381851d8de2147628e857d865a15f6133857c875b05ac1d6c2bf075b01741d6c40d075b13441d6c4d9075b28541d6c1f5075b06ac1d6c48f075b13241d6c7c5075b0eb42eec7a30bbb05ac2eec2bf0bbb01742eec40d0bbb28542eec1f50bbb06ac2eec48f0bbb13242eec1bd0bbb1f142eec1d90bbb02042eec1c50bbb099c2eecad10bbb07d42eec5ad0bbb068c2eec46f0bbb08c42eec4170bbb0b3c2eec06113fd0eb615083ad875a17761eb85dd82e6177633985dd8332177618485dd924217762ef85dd845a17762ee85bc8fdf18e43f7c5bd0fdf17743f74897812a225e0d588978d8e225e11d88978fe6225e53888978202225e3e6889793ca225e3008897845a1cc203ec7c500fb2b5403ec4c900fb017403ec2bf00fb07d403ec09500fb17b403ec16b00fb103403ec3b100fb225c03ec6f100fb099c03ec07d11b312bc46cc05711b3105c46cc5ad15a1225e56a88978762225e3e288978992225e02e8897857e225e0fa88978356225e04a8897881a225e50a8897891e225e56c88979436225e44b88d9895e236602b88d99792105a44bcad5112f0ec444bc7c5112f025444bc2bf112f017444bc40d112f132444bcad1112f171444bc5ad112f1f8c44bc417112f12b402b407d933201f6381807d8a3a01f603e827e8bdb05ac2f6c37d0bdb19142f6c71b0bdb1b5c2f6c8910bdb286c2f6c1d70bdb1cb42f6c1330bdb19cc2f6c3090bdb15e42f6c70d0e1116d60fa85b58b5a16d60d185b584a216d620b85b5859e16d603089fe8afb01f411c41d9837a076604e81d9851e076630081d987ae07664aa81d982e6076633981d98332076635d81d9861207662f086c0838b0ba40e2c721038b128c0e2c9bb038b18f40e2c1c503b308b42f641b3857e06ce02e81b3881a06ce50a81b3891e06ce0fa81b3835606ce26481b395aa06ce3e281b3884a06ce2b381b38366076604a81d983b215f61be857d943615f6568857d96f62b620ecc56703b32b540eccad103b32a5423741b3857e06ce02e81b383ea06ce0d581b3891e06ce45b81b3884a06ce2b381b395aa06ce14b81b3881a06ce26881b389b206ce50a81b3886e06ce00381b38f8a06ce44b81b38a2206ce0d981d98c26076630681d9949a076648f81d983b215f6150857d850615f615f857d8f8a15f6138857d963e0a020ecc2c303b30ba40ecc95b03b320d40ecc5b503b308f40ecc57d176506ce56a81b38a2206ce14b81b3899206ce1be81b38366076632281d98dbe07660ec88d9912223660eb88d98506236639688d9854223660b988d9833223661e588d9906a236619f88d8912f109444bcad5112f159c44bc7c5112d286e3228a1b8dbe286e5ae8a1b9122286e0eb8a1b8e5a19c60b98422810319c4040491f96f62b423dcc2bf0f7327943dccad10f7306d43dcc5ad0f7122de4cb8986912f2b4442aca9508dd1c8e47987cc800f2b5c003c7c5000f2b54003c723000f1b0c003caf7000f29f4003c511000f001c42ac2b310ab154c42ac60d10ab1b5c42ac855112f05ac44bc31f112f18f411e48558f8a215656a88558e462156361885595ee2156173885594fa215628888558aa6215632288558776215635f885585ca215602e8855884a21565a6885594fe21563f98855844e2156053885583062b42391c0070e472b5c391c2bf0e470174391c4370e4725dc391c48f0e4720bc391c40d0e472854391c1f50e4706ac391c7c50e471f34391cad10e4723cc391c8f70e4716b4391c7590e471c8c42ac16b10ab1bc442ac87b10ab2b6442ac9f307851c8e212872394fe22da1e1c2b3078702541e1c6130787098c1e1c003078728f41e1cb49078729341e1c511078706842a943258af20c22119c8311435001e3e28007857e001e5e180078f46001e56b8007864a001e5a180079332001e6a680079c66001e69c800795aa001e23a80079c46001e66a80079a1a001e15980078616001e04a80078c26) (ReplayFast.packedGroup 6 0x11d4004ce2300130804004ccd500131f14004c00900fb025403ecef100fb01f406fc7a301bf1c7c06fcd4d01bf330406fc2c701bf285c06fc89101bf075406fc1df01bf2d9c06fc37d01bf343406fc61f01bf046c06fc83901bf06f406fcc3901bf2b0406fc33301bf2ec406fc0b901bf105406fc46d01bf076406fcad101bf348c06fce3301bf150406fcabb01bf1a2406fc2f501bf08c406fcd3701bf292406fcde101bf18dc06fc9f901bf290c06fce3b01bf2bd406fc36101bf0d8c06f407d801201f604a807d800e01f6021807d95aa01f63e2807d884a01f62b3807d80fa0446288811190aa2b4206fcec5136101f6264807d967e01f636f85c480130afc004c05d001307d4004c48f0013001c004c13d001305c4004c40d00132854004c00900fb1c7c03ec68500db238c18240098356002602180098f8a00262128009916e0026004806d8a2201b6036807d8c2601f6306807d8dde01f611e807d8de21e42036c4c900db2b54036c1df00db1cac036c6df00db2714036c37d162900262b3800995aa002642a8ad0800f2b5c003c07d000f001c004c1bd00132b54004c7c500130764004c1fd001307e4004c6c30013037c004c51100130714004c16b001301b4004c09500131834004c76900130b0c004ca1d00130ba4004ca55001306cc004406d82d601b656a806d8a2201b6361806d83f201b60fe806d899201b60de806d8f8a01b61be806d8c8a01b638d806d80da04420e2cad5038b001c0e2c1bd038b01f40e2c1d9038b037c0e2c6c3038b07e40e2c1fd038b1f140e2c425038b2d340e2c367038b02540e2c769038b0b0c0e2ca1d038b0ba40e243678a220d9e2648367857e0d9e02e836782560d9e0b983678ce60d9e211836782920d9e002836782be1afa088cad502232874088ca550221076615f81d98f8a076602e81d983ea076624781d9881a07660d581d9942a07664bb81d9905e076641381d98f9a076656881d991e6076653c81d991ee07660d181d98eb207660ec836782d60d9e378836790f60d9e56c83678e620d9e180836792a20d9e5578367900a0d9e4258367949a0d9e528836784e60d9e0d08367890e0d9e5358367836a0d9e2e981e683b310940ecc8b703b3159c0eccb7b03b329340ecc87b03b31cc44a8407d800e01f60de807d95aa01f63e2807d80fa076606f81d98a2207660ec836782d60d9e1b383ad812a0eb61be83ad8c8a0eb638d806c86cf07641b3c16b06cf2b541b3c07d06cf037c1b3c51106cf1b0c1b3c1f906cf07f41b3c4c906cf001c1b3c1bd06cf1f141b3ca1d06cf0f2c1b3ca5506cf0ba41b3c1b306cf04441b3c60d06cf1da4004406d864a01b6300806d87ae01b64aa806d82e601b6339806d833201b6211806d861201b6002806d8bb601b635f806d86ce01b603686ba864b046c455428f83f20a3e0fe828f978a25fa004c6f1001300244da4111836604463e2811186fa04461eb81118c8a044638d811182220a3e1f880cc83b32b540ecc07d03b3037c0ecc51103b313240ecc2bf03b31f140ecc05d03b310940ecc28f03b302540ecc1d902550a3e212828f95aa0a3e03e828f81be0a3e361828f83f20a3e0fe828f89920a3e003828f8f8a0a3e50e828f87960a3e52a828f85d20a3e0d9828f82560a3e3b481c483b305cc0ecc67303b3108c0ecc00503b31afc0ecc06d03b309c40a441c58a22071636181c594aa07160d981c58ace07160de81c5801207164da81c596f62b42004c0ab0013024c004c3ff001317f4004c9fd00130024398412b86fa04ae1eb812b8c8a04ae36f812a836725d405540df95aa037e36180df800e037e0de80df857e037e3e280df80ba037e1e480df879a037e3e080df812a037e17380df8c02037e1eb80df8d7e037e4aa80df82e6037e33980df8332037e0af80df8292037e35d80df84e2037e36080df884a037e2f080df82d60c2203ec4c900fb001c03ec1bd00fb2b5403ec2bf00fb1f1403ec05d00fb07d403ec48f00fb103403eca1500fb06cc03ec16b00fb037c03ec09500fb17b403ec07d038b15740e2c1c503b326640ecc99703b31bc40ecc26703b30764147c16b051f1914147c71b051f2244147ca1b051f075c147c709051f1cb4147c133051f1c34147c6730649076604a81d98356076602e81d995a207662a081d98346076620e81d9847207662e281d9847607663f981d994ce076653881d9820207663e681d987ae076611681d98ce61fba0e2cad5038b1f140e2c4c9038b01740e2c2bf038b07d40e2c095038b17b40e2c007038b01f40e2c55d038b10340e2ca15038b123c0e2c1bd038b2b440e2c541038b225c17a40df8366037e0b580df857e037e02e80df881a037e50a80df891e037e0fa80df8356037e21b80df8992037e00380df95aa037e3e280df81be071628881c58bda071630981c58c1a07163b481c58de207160e281d9942a07660d581d982d6076637881d995b2076666a81d995aa076668681d98616076629281d98a2207663d181d99a9a076626881d989b207666f581d98992076671981d988ea076671181d98402076615f81d98f8a076602e81d987f207661fa81d9875e076615081d98f7207664e581d99176076641581d98dee076676281d99982076616381d98102076650b81d99a2e076641c81d9851e076633b81d99666)))) (q (q (ReplayFast.packedGroup 6 0xc46531831194e20c4651e8311956e0c463098311848a0c463c382b284e70dd442d4257857e091a11dc17107ad08ce1118233844a08ce27a81d784fe29420d9c99913c90576762815d9c46057656a815d942a0576428815d8e320576700815d9caa057655e89c282032b54080c00702032b5c080c08102032a7c080c4c902031e84080c2bf02031f14080c05d02031034080c1f50203104c080c1ab020322dc080cad1020316b4080c5410203068c080c111020304040aec26502bb05b40aec5d102bb02d40aec15d0367184c0d9c6ef036706740d9c4b5036726640d9cab7036706cc0ebc82f03af27940ebc47d15ad06ce11981b380ae06ce29381b3875e26ba0cec327033b12b4364415d95aa05761be815d85660576322815d8dbe057650d815d91220576358815d83ae0576002815d8e5a057620b815d943a057612a81b282232e2c088c4c902230254088c37d02231914088c6df0223286c088c6b102230014088cad902230974088c99902230234088c27f14a104062a08101971604065b5810195aa040608081118c26044630681118de2044611e8111949a0446415811193ca04463778111800604465d98111882e044650e8111815a298a080c4c902032b54080c37d02031914080c6df02032244080c6b102031e4c080c4c9020300fc080c0350203010c080c33f02031804080c4b5020324a4080c4ff020318f45144081800e020654f808195ae0206264808195aa020615f8081810204060fe810183f204063618101969204061e6810185ce040635f8101811a0332040c00701032b5c040cad10103263c040c75301030674040c00701032a7c040c2bf01030174040c40d010307d4040c7a101032b5c040cb8b010306ac040c8b701032dac040c413010337ac040c4c901033bc4040c7a501033534040cec501032a4c040ca9901032b54040c7c50103263c040c541010311bc040c75301032664040c4ad010313fc040c23b010300d4040c7f301030d24040c08102030254080c10102230ec4088c2b3022329c4088c1bd02232794088c731022313cc1fe4081857e020602e8081881a020625680818992020627f8081806a02061a4808185d2020606180818fe602062438081933202062d6808183ea02060d58081882602065a480818792020600180818032020629380818102044630981118c1a04463f48ab681030afc040c05d010316b4040ca2501032b54040c3fb0103104c040c1f5010306ac040cad901033434040c1a30103375c040c4750103388c040c2b30103286c040c1bd01031714040ca6701030204088ccd502230c2c088ce950223139c088cea5022324c4088c95502231cc4088ce5502231bf4088c87b02230b1c088ce3306610206088808181020576395815d8dfa05764dd815d92de09ca040c305010302040aec5c702bb04140aec57902bb0ff40aec6730611044615f81118cda044630081118ce62772066cad1019b019c066c1a3019b0784066c27f096d01a603480cc81bf38f445240098a4a00260fd800983fe00260ae800993fa002638b80098abe0c42003cad5000f0024003c6c3000f001c06fc13d01bf0afc06fcad701bf037c088c2e902230b94088c2e702231afc088c11104af078412bc4d904af0d9c12bc9fd04af144412bcad504af132412bc7c504af2b4412bc54104af02b412bc24104af091c12bc257075b13c41d6c223075b2a541d6c225075b154c1d6c2b3075b09fc1d6c1a1075b18341d6c3ed075b1c0c41441118012044656a811181be044617381118d7e04463618111857e044602e811185aa044608883ad8a220eb61e483ad811a0eb656883ad95ae0eb626483ad83460eb613f83ad89720eb65a185fe82230024088cad50223037c088c2e702231afc088c26d0223001c088c17102231b0c088cad7022304441d6c6ef075b01741d6c12d075b0ba41d6c4c9075b04f41d6c3ad078b0eec1e2c3c507e318341f8c65907e31bc41f8c95b07e322cc1f8c9b507e3098c1f8c6d707e30c141f8c23d07e3171c1f8c82307e315e41f8c9e507e30c241f8c85d07e307141f8c329084d0f1615f83c580ba0f1616a83c589920f163e283c58c460f1652a8324875b00241d6cad5075b001c1d6c171075b1b0c1d6c13d075b1f141d6c3c9075b02541d6c5c5075b1c941d6c6d7075b2b441d6cad7075b15041d6c2f5075b0e0c54a415d815605760ae83ad88a2051a1b3c2bf06cf019c1e4432595a20c962a0832583460c96056832584860c962788325844a0c9628681d984fe12fa0e2c733038b2d0c25c4111857e044602e811187aa2b4206fcad501bf002406fc6c301bf2b5c06fc1fb01bf001c06fc04301bf0afc06fc3cd01bf0f2c06fc2c301bf149406fc52301bf037c088c1e1022329dc088c111038b0dd43ba411180ce1afa06fc7c501bf0df406fc72501bf191406fc32501bf05c406fc2bf01bf017406fc07d05a9019e56880678a82019a03ec51100fb188c03ec4c900fb2b4403ec54100fb068c03ec07d01bf2b4406fc54101bf02b406fca5501bf023406fc24301bf09fc06fc4f101bf13d425f407d8d7e01f6002807d8ce201f641b807d8b1e01f6193807d865a01f613f807d8d8e01f6059824480132b5c004c2bf00130174004c1f5001310dc004cdeb00131324004c0070013010c004cad50013) (q (ReplayFast.packedGroup 6 0x25fc066c63f09bd001e56a8007800e03361c38ad6800f2b54003c007019b10bc06641678d3a059e52e8bb881f72b5c07dc75301f713fc4c740cd99aa033600580cd8402033600380cd95aa033621f80cd9872033632a80cd99ba033651880cd96ce033633180cd887a033659580cd887203366eb80cd9caa033607d80cd83f603360ff80cd9c46033626480cd82ce033654f80cd8f4a033676280cd96d603366a680cd95ae033677880cd9bd6033621880cd8e2e03363ef80cd95a2033669180cd9072033606682599582096642382599096096668682598fc2096651a8259944e096670082599a2e0966236825989b2096652e82599a5609664958259867a0a1a066c2bf019b2b44066cad7019b2b54066c6c3019b052c066c0b5019b298c066ca71019b033412cc33113f9033656880cd8992033656b80cd96d6033656a80cd8d8603360fc80cd83fa03365a480cd918a03363a980cd80860336066825984fe096658782598a560966399887882cf001c0b3cad502cf10fc0b3c43d02cf2cac0b3c43902cf03ec0b3c6c302cf07e40b3c1fd02cf11040b3c7c502cf2b5c0b3c16704b305b412cc259067f157c19fc567067f27f419fc425067f2d2419fc8c5067f1c7c19fc095067f05c419fc3fd067f0c1419fc67311c509663e28259800e0966220825981f6096656a82598872096621e825982ce096219eca23080d0cc626c82ba84b3211c12cca2704b32b5412cc1fb04b307fc12ccad704b31c5c12ccad104b307e412cc1fd04b3078412cc4d904b327f412ccb4904b3025412cc2590169059e0fd816783fe059e56b81678e2e059e56a81678d86059e0b38ad0862305c403641b383660c3e43082739c0209ce6f5890282cf251c0b3c94902cf118c45e4117820e045a096c99914a103ee02e80fb857e03ee0b380fb953e03ee24780fb83ea03ee0d580fb881a03ee07d812d942a04b666a812d840204b6003812d95aa04b621f812d987204b632a812d99ba04b6518812d885e04b621e812d9bae04b6220812d886e04b6268812d9bd604b6762812d95ae04b6778812d8ace04b66a6812d95a204b666a812d801604b65b3812d8cc604b6218812d860204b6273812d9d4a04b672a812d95aa04b623a812d9c4604b615f812d80ba04b62d6812d8a8204b60968273909609ce42b82739c0209ce3e682738cee09ce479827388da09ce7198273907209ce3448273958209ce51a827394ba09ce71d82739c9a09ce4c6827386c609ce34e82738c5e09ce75e82739d5a09ce74a88ea8367212c0d9c84f1291059e66a81678402059e003816795aa059e21f81679872059e32a816799ba059e51881679bae059e15f816780ba059e21b816783ea059e2648167881a059e24781679bd6059e0d58167942a059e26c816789a2059e74a816782ce06ce3d281b39a9a06ce56881b399aa06ce00581b396ce06ce33181b3886206ce76281b39de206ce27381b39d4a06ce56a81b3885e06ce72a81b3887a06ce21c81b39c4606ce02e81b38b5a06ce49581b39a1a06ce41c81b39a2e06ce56081b38fc206ce51a81b388da06ce13981b39bfe06ce70081b3906606ce19e81b3909a06ce4f981b3836612d2139ca5d04e720fc139ce2704e7348c18742578d16095e726825792da095e4c6828482cf28540b3c4d902cf13440b3c4c902cf33540b3c20102cf001c0b3cad502cf10fc0b3cc3902cf19540b3ccdd02cf28c40b3c42f02cf10f40b3c43902cf11040b3cad102cf0c040b3cef102cf2b5c0b3ce9502cf33540b3c00b02cf2d9c0b3c66302cf39540b3cad502cf11d40b3ce2302cf0afc0b3c05d02cf16b40b3c92b02cf15040b3cd0d02cf04b40b3c83902cf345c0b3c84b02cf215c0b3c66902cf38040b3c7cd02cf19dc0b3c8f302cf11b40b3cd2302cf38cc0b3c68902cf34ac0b3c96d02cf24740b3c3e5050904b64a4812d816a04b62d0812d94c604b620b812d82c20a82080ca1b06f9020669180819c46020600580819a1a020618580818cc6020621880818cee0206236808195aa0206100808198a202060f3808182ce020613d808196f2020672a80819872020666e808186be020651880818606020624b8081957602065588081907202064fb8081882a02066ef808194ba02064df89c2800f2b44003cad5000f0404003c6c3000f07ec003c00701032b5c040c081025b148c096c525025b2a7c096c4c9025b2dac096cdd7025b3bc4096c7a5025b3534096c7a1025b1f14096c05d025b1504096c233025b1454096c999025b1224096c12d04af2b5412bc51104af2e2c12bcea504af2dac12bcdeb04af132412bcec504af0afc12bc05d04af285412bcb5304af071412bc85104af1c6412bcb0d04af09fc12bce0104af395412bc26704af095c139c09504e70eec139c08d04e7023c139c6bf04e70014139c07d04e719c411d425795aa095e361825783f2095e0fe825799aa095e68682578616095e74a82578a22095e273825788ea095e71182578016095e15f825780ba095e50e82578796095e13682579542095e004825785d2095e2ea82578ba6095e41482578dde095e71982579166095e47082d6825b04b412bc1e104af29dc12bc4ad04af095c139c2730d7d04b6244812d933204b62a0812d899204b615f812d825a0c4625b8311908e0c4613f83118166) (ReplayFast.packedGroup 6 0x22d408bcd4d022f395408bc0a5022f0a6408bcec5022f0a9c08bc463022f117c08bc945022f37ac08bc31f022f38cc0664107884a041e38281079bae041e66a81078016041e62881078532041e5b381078cc6041e6a681078862041e45a81079caa041e052810794ea041e762810795aa041e1c3810788ea041e7118107854e041e56881079a46041e4868107816a041e2a081079582041e3f0810788da041e77881079a1a041e68b81079a56041e05f8107863e041e4bb8944817f3a5405fce33017f202c05fc0bf020f1a24083c207020f25b4083cab1020f1dc4083cddf020f2634083cb911729033677880cd9bae033674a80cd95aa033623a80cd9c46033656880cd9a46033648680cd9582033668680cd8fc2033651a80cd9a2e033623680cd9a56033634480cd92da03363b880cd931a033672680cd9c7603360dd80cd93f203363cc8ab2814b11f42ca406d800e01b6565806d8c3201b63e2857a800f001c036c95900db0294036c01700db01b4066c683019b19f4066c605019b0334083c6a9149901b6052806d802e01b6003806d92b201b613a806d8c3201b63e2806d820e01b6423806d95ae01b61c3806d873601b649b806d953e01b658b806d944e01b64cc806d89fe01b6068806d94da01b603689d8820f0294083c017020f001c083c959020f09d4083c619020f1f14083c107022f2a7c08bcad7022f0e1c08bc39b022f29b408bc9d9022f052c08bc397022f09fc08bc0d1022f289c08bc12d00d9041e4618ad6819b005c066c94d019b0e5456b406d8ff601b6546806d916201b60cd806d80da111a052c05d014b001c052c0a5019b0334083c683020f2564083c673020f16c4083cb6f020f04f4083c117020f0474083c107028f2b440a3c339028f2b5c0a3c14702932a7c0a4c0fb02932c5c0a4c233029313dc27f4147886a051e09e8147933a051e15782ac822f201c08bc6a90559033605280cd800e03364ac80cd84ea033630c80cd857e03363e280cd80ba033608b80cd951a033609e80cd861203362ed80cd8822033618280cd8f8a275a036c13d00db1cac03640c392b2030e3e280c3977a1bb2052c007014b0294061c67d01871754061c2db01871b8c061c2af0479029605280c3953e030e56b80c39526030e54c80c38992030e3e280c3800e030e30c80c383fe030e4ac80c384ea030e15f80c380ba030e19580c3819a030e42380c382da030e58b80c38186051e1a481478612051e4cc8147890e051e244814785d2051e2ed8147828e052653681498822052659f8149860a05260fc81498dda05261df811a819b03340a4ca9f02932b5c0a4ccd502931e940a4cd4d02933bc40a4c7a102932a4c0a4ca9902931f140a4c007029318640a4c1ff029325640a4c2bf029301740a4c5a9029305240afc28702bf07f40afc1f902bf057c0efc32d03bf0c9c0efcad703bf25640efc7c503bf01740efc46303bf25340efc1df03f712b40fdc48903f72c340fdc2ad03f704f40fdc6ed03f72dc40fdc8fb11cd077e3648ad082bf25fc568414996d605262d481499c66052672a81499716052675281499bae0526005814984020526628814996f2052666e8149946205265b381499bd6052676281498992052630c81498f8a05261a5814986920526528814989860526399814985d205264cc814989ce052674a814994da05264ad8149828e0526660814983be052653a814983fa05260fc814983f605262d38149860605262028149906605262ad814984da0526550814985ae052671081498d8605260a4815f88c6057e228815f90f2057e412815f84c6057e469815f898e2a3a0a4c97f15a1046e47d8148814b1324052c7c5014b001c052c619014b07fc052c959014b0174052c0cd014b19cc052c683014b2dbc052c5b1014b2b44052c13d014b2b5c052c331014b211c052c33f014b0824052c6d5014b1094052c15f014b1c7c052c0b3014b0364052c225014b13a4052c0a50237046c385433f827a0cfe4ce833f855e0ab2198c95906632544198c2af055909d60b982748657115c195c32b0663038c198c4ff09510a1e1968287953e0a1e15f828780ba0a1e2068287833a2b4213ac17116dd051e53681478dbe051e4598147938a051e27981478e562dba066c2bf019b0174066c0cd028f051c13ac45704eb0cac13ac0e304eb057c56b4147819a051e42381478992051e3e28147800e051e30c814783fe051e15f814780ba051e0a38275800e09d6066827582da09d64ac827588c609d64a58275855e0ab20a3c275028f07e40a3c1470b4d09d60b68275800e09d6143833482bf159413a41478156051e46b814782be051a143c2ad050f2284143c4c9050f1f14143c619050f07fc143c2bf050f0174143c1f5050f06ac143ca6d050f1bc4143c485167d096626a8772819b001c066c959019b0afc066c05d019b17a4066cad7019b033412cc32b04b3038c12cc56504b313fc25440cd800e033656b80cd92b203362f480cd80ba03364a380cd819a09660fe825983f209664bf8ad0819b0afc066c05d019b1034066c0cd04b30c9c12cc32d04b312b412cc4af04b31b2456840cd800e033602e80cd857e03364ac80cd928e033656b80cd8bd2033626480cd8f8a033630c80cd819a2b420afc15f0ff507fe01f81ff80862a32066c5ad019b))) (q (ReplayFast.packedGroup 6 0x28d406ac4e701ab1de406ac0d503bf2b5c0efcad103bf15040efcd2303bf3bc40efc7c503bf25640efc92f03bf2b540efce2303bf041c0efce5503bf0df40efca5d03bf34ac0efc2f503bf160c0efce2703bf2af40efcdf303bf377c0efc19b13f5035618080d581aa2a120cdcb4b1561046608c872c80db01b456b4149940226e2036c06d0d09051e0e18bac81c71f14071c7e301c71f2c071c19701c71834071c6ef01c71bc407140e79332039e56580e78f8a039e2ec80e78bca039e4dc80e79376039e32c80e78cbe039e53380e785d2039e2c780e789562d8a05fca01017f02fc34c40e38b26038e04180e3865a067205fca01017f28e405fc9ad017f2b8c05fc495017f085c2a940838fc6020e39c84b480db1f14036c00700db038c036c7a100db2a7c036c06d01072b54041c38701072b44041cacb01071b7c041c083017f0ca405fc42f017f043c05fc487017f1f8c05fc90f017f107c05fc1dd017f065c39a40839caa020e0718083953e020e052808380da020e56a8083870e020e56880838a82020e3d280839a9a020e66a80838016020e0038083997e020e62880838532020e5b380838cc6020e6eb80838862020e53a80839d8a020e1538083817e020e4bb808380da020e04180e78f8a039e00380e78f42039e54f80e795aa039e1c380e795a2039e27280e78a82039e05a80e79596039e36f80e79526039e54c80e7857e039e02e80e78882039e4aa80e781ce051e31c81478fda051e3f8814789c6051e2f181478612051e1328147827a051e2668147901a051e07d814796d2051e42481478852051e500814786fa051e0db814795c6051e04a81478e8e051e3c48147841e051e1208147943a051e20b814783c20c92041c7c50107001c041c7a101072a7c041cad501070e1c041cad101071394041c541010702d4041ca9901072b2c041c2bf01070174041c94d010723bc041c8f30107051c041c8f3010723bc041c7c50107001c041c7a101072a7c041c06d01072b54041c38701072b44041c4e501071504041c0b501072b2c041c6df01072a64041c45101071184041c45f0107020c0a4c265029313340a4c80d029303ec0a4cb69029306fc0a4ca01029314940a4c523029306dc0a4c63902931fb40a4c4e3029325cc3a3414795b6051e26f8147828e05263e2814989ca0526565814980ba05261328149827a0526266814996d205260ca81498bfa05262148149836e05261318149800a181a0a3c31f028f020c0a3c4db161902fe69180bf95aa02fe56880bf9a1a02fe68b80bf9a5602fe71180bf9bae02fe48680bf958202fe3f080bf88da02fe05a80bf9de202fe23a80bf9c6602fe05f8147819a051e22f8dea810722b4041c2bf01070174041c30901070c7c041c6f10107176c041c5e3010722dc041c6cf01072c34041c2c101071fc4041c1ab01072854041c639010707d4041c879010727c4041c235010708dc041c083028f156c44640e7837a039e0df8b4681c701b4071cad501c70afc071c05d01c7038c073c5e901cf039c0a3c565028f251c0a3c15f15a1039e07180e78bd2039e15f80e780ba039e56880e78f5e039e5a680e79bae039e66a80e78016039e00380e7997e039e62880e78532039e5b380e78cc6039e15380e7921a039e33480e7814a039e07180e794ea039e76280e780da039e56a80e79596039e07381479a9a051e72a8147928e051e4a481479c66051e43581479bd6033208ec329023b10bc35e41079a1a345a073cad101cf0e1c073c32901cf10bc073c10f01cf121c073c1490b25038e00380e39596038e74a80e399aa038e65f80e398a2038e14c80e394ea038e03680e3854e038e15f80e380ba038e07180e78ace039e21280e78e0a039e6eb80e799aa039e00580e796ce039e33180e79a9a039e21880e7916a039e2b280e795aa039e71180e795a2039e69180e7921a039e0a780e79582039e75280e78fc2039e27380e788da039e07381078ace041e6a681079de2041e2b281079caa041e6eb81079d8a041e56a810788ea041e711810788c6041e22f81079746041e6f58107863e041e51a81079c66041e344810792da041e34e81078c5e041e75e81079d5a041e4758107931a041e72681079c76041e0dd810793f2041e3cc81079bbe041e08e89e681cf057c073c31f01cf25dc4a240e38882038e00380e39596038e03680e395aa038e1c380e3857e038e02e80e3820e038e22b80e381c6039e19480e78d7a039e36580e781ce051e27f81478292164a083c107028f051c0cdc7c50337001c0cdc10703371e8c0cdc4e5033702940cdcacb03371b7c0cdc06d03372b540cdc38703370afc0cdc05d03372c240cdc271022d057e26f815f8abe057e2ab815f870e057e0f2815f87ee057e1f9815f8406057e206815f83ea057e53b815f833e057e0b0897e82932b440a4c14b0293079c0a4c7e3029300040a4ca0d0945051e15f814780ba051e56881478f5e2d3208ecd0d1a2d045e56881178a82045e5bd8117843e045e4d3811788f2045e54b81178486045e0d58117832e045e2a981178dde045e5078117906e045e4f28117800a18ca083cdd7020f3354083c00b020f001c083ccbf020f3144083c299020f2d9c083c663020f29d4083c06d020f2b2c083cd4d020f10c4083c107022f109408bc705022f) (q (ReplayFast.packedGroup 6 0x9262bb82499d8a092670082498492160a127c36b049f37ac127c33f049f3804127ca25049f2134127c0ad049f0cf4127c243049f2664127c24f06e3116c41e436b86460dae2d6836b89920dae2a0836b89b60dae21b836b86e20dae1e4844e867f3a5419fcad5067f11d419fcb79067f388c19fce33067f3b140b3433d9c020cf6512833d90660cf6428833d848e0cf64f98542841b38cc106c4e7041b3434106ce95041b388c106cab1041b2aec106cddf041b077c106c9bf041b38ec106ca43041b1aac106424995920cf210ace55042b2b5410ac007042b139c10acd0d042b3a5410ac475042b0b0410accd5042b2de410accdd042b221c10ac79f042b353410acb83042b243410acac1042b375c10ac7e1042b388c10ac46d042b3a9410acef1042b348c10ac79d042b2b2c10accbf042b29d410acec5042b06f410acddf042b077c10ac583042b1a2c10ace27042b25b410ac339042b1a7410acdeb042b18bc10ac1ed042b3af410ace33122907ee53a81fb867e039e1e281fa81072b2c041ca0501071794041c1bf01071cc4041c08301cf2554073c95d01cf2b2c073c6df01cf0afc073c7c501cf2124073c5e501cf1944073c1bf01cf1cc407341ed864607b626d81ed90d607b643081ed90da07b641781ed95aa07b600381ed95ae07b656881ed8f3607b63ce81ed8e9a07b63a581ed844207b615f81ed8f8a07b602e81ed928e07b64a781ed928a07b622081ed92ba07b64aa81ed915207b618f81ed86d607b609e81ed8ba207b642481ed893a07b656581ed8dbe07b619581ed8c3607b610a81ed837e07b621481ed845a07b63e681ed835607b60f6824984ba092613682498152092612382498dde092612483e5939e0f963e983e593320f9627584bc845b08b454d43c98abe11721b5c32306d72afc1b5c36b0793010c42443c59a560dd21d8c73b15950c3e425830e84e72144139c86d04e50eb62c183ad8672389a1accd2306b334ac1acc11713ed0c86217832186420d621baca2306eb2d2c55841bd9a4606f60de8ad08673375c19c43679bbe077a1a5cd2306972b441a5cdd7069728d41a5c1bb069727e41a5c7b506972ac46ef433f86060cfe28d858686730ce419fc9bf067f1ed455d43399bae0ce66f98339937e0ce655e8339940e2aea0b3ccd502cf002c0b3cb6702cf198c0b3c43102cf19dc0b3c46d02cf1a240b3c96d02cf2b440b3c90d02cf0f540b3cac102cf3a940b3ca3502cf139c0b3414986062eda08cc6df0233052408cc907023310cc08cc6ef023326d408cc2e902330d2408cc2c3023304641e543318606125a0a4c9ed02910cae565832b8dee22fa11acd2b046906ce71181b39bae06ce32281b38dba06ce35881b3906606ce56481b394ba06ce27781b2817f2b2c05fc999017f1f1405fc0bf01cd0c96068823a862329cc255423b82e608ea182c175060b05c42f342fb89b61efa160cc510d0908d655d8234850f00fc396423788ae08de5688237829608de2d987ae841b2634106c46b041b23ac10642359c4608d655882359bbe08d60ef8235937e041a107c2551661082609e831083f7388c0fdcddf03f737cc0fdc1df03f7041c0fdc88f03f72c2c0fdc7b50b09077e5c889f8837b34340dec75f00d906ce6ef81b39be606ce55e810683371a74476416d9a4605b6695816d95a205b648e816d93ee05b65a581179a1a2aea06ac2550c3d001e003868480db2ac4036cb4b1445001e3e28007800e01b606a806d8f4601b656b806d80da045e2b3811789ca045e56581178dbe045e5ba81178f4a045e15f811780ba045e49b811784e2045e5688117816a045a06ac06d01ab05b406ac7c501ab001c06ac0d503371e840cdcad703372a7c0cdc4e503370c240cdc5e303371fc40cdcd4d033733540cdccbf033731440cdc2990337375c0cdcacb03371b7c0cdce950337250c0cdce5503372a640cdca7503373bc40cdcec503370a9c0cdc8610337212c0cdcdeb033738040cdcb750337139c0cdcea5033733540cdc00b03372d9c0cdc663033710c40cdc6770337348c0cdc90d033718e40cdcac1033706f40cdc803033728d40cdcd3903370c0c0cdc779033734ac0cdca230337377c0cdcdf303372af40cdc98b03370bec083cad5020f388c4e140d59a9a035603680d599aa035600580d5800e035665f80d598a2035614c80d596ce035633180d594ea035677880d595ae035676280d582da035656580d58f8a035621280d58e0a035674a80d58dbe035643080d59096035652680d5926e035606a81079bae041e6f581079c02041e3068107927e041e1568107863e041e49381078862041e72a810795aa041e7118107820e066e719819b8cee066e23a819b86fa066e102819b88da066e560819b8d12066e0d9819b92da066e71d819b9c9a066e4c6819b91d6066e207819b88d6066e521819b957a066e6f9819b9bbe066e568819b8a82066e17a819b9a46066e4fd819b9a56066a06ac00701ab2b2c06accbf01ab01b406ace9501ab335406acc5101ab0a6406aca7501ab3b1406ac2a701ab0afc06ac05d01ab218406ac84b01ab37ac06ace0101ab335406ac00b01ab2d9c06ac66301ab375c06ac43101ab19dc06ac70501ab293406ac60d01ab2b5c06ac93701ab1b7c06acad101ab243406ac14f01ab2b0406acea501ab) (ReplayFast.packedGroup 6 0x45655b81158a960456309811585ea045615b8115815e1a6a065c78b083502763d6809d8f5202760b5809d855202762b3809d843e02765a6809d85020276417809d92ee02763e2809d80ba027618f809d928a0276423809d90ba0276526809d8c1a02763ac809d81da02764d2809d816e0276245809d8f1e027604e80cb822a032e065824f8476093e377824f91ba093e4cc824f96b61c0a0aecddf02bb37cc0ae42498ace09263e682498a9609264af8249952e09264cc8215832e2ada05fc2a9017f159c05fc977017f2b5405fc7c5017f017405fc499017f16bc05fc1eb017f0b5405fc593017f06ac05fc999017f121c05fc6d3017f02fc10ac847042b0cb410ac27f042b0de410ac249042b1eac10ac947042b251410ac95d042b255410ac31f042b133410ac73f042b08542464249908e09263e2824989ca092656a82498dbe09265a682498106092602e82498f76092654c824995260926124824f9402093e1278269827a09a62ea82698fba09a60578269801a09a62458269812a09a62e2826987ae09a653384d2849f099c127c847049f20bc127c977049f0c7c127ca37049f0bfc127caaf049f26b4127c197049f1714127c263049f19641d8424984ce09264bb824995aa09263e28249901a09262ec82498f6209261958249863e092617f82498086092631e8249973e092613182498eea09265538b06817f159c05fc593017f0b5405fc1ab017f266405fc6d3017f1b7c05fcb4d017f20bc05fc977017f1f1405fc4b7017f28e405fc849017f179405fc80d017f010c05fc73f017f0c7c05fc02d017f13fc05fc267017f293405fc945017f253405fc7ab017f2a6405fca93017f255405fc651017f1cc405f421594f20c420f6c6ef0e71024e56a80939462024e1978093840e024e61c809380ee024a02fc0b500bf0aa402fc7af00bf25fc02fc26900bd0466181835881070174041c2bf01072b44041c3d50107001c041cad701072b44041c79d01071d34041c74b01070884041c2bf01070174041c083023304640f6c31d03db121c0f6c23703db17540f6c6e3145d046602e8119866a04664ac8119949a046615681199292046609e8119816a046606185a08107001c041c2c101073354041cb7901073374041c88701071e7c041cd4d01072e0c041c90d01072b04041cdd701071f84041cad70107348c041cad101071e74041c74d01071d2c041c22101070afc041c05d01072b54041ce23010711b4041c541010724dc041c47501070bd4041cd0d0107148c041c525010707b4041c31d01072664041c487010708dc041c7e701071f94041c6830107174c041c5d5010728bc041c82b0107020c08cc5ad02330cf408cc119042b132410ac565042b0ca410ac733042b20ac10ac05d042b0afc10ac487042b08dc10ac5d5042b1a0c10ac999042b2b5410ac42f042b0854124c82b04932934124cb8d04930c7c124c87904932574124c95504931cc4124c63d049327a4124c3510493222411641199c6604661b581198d1204666f58119946a046652e81199c76046656a811995ae046649b81198a460466292811986d604666f58119899204662b28119865204663998119885e046666a811996f2046666e8119910e046668b81199a5604666eb81199de20466526811990f2046629381199592046651181199bbe04666f98119957a046676280dc81070174041c2bf0107001c041cad7010707b4041cad101070884041c31d0107121c041c23701072074041c00f01071594041cad501073434041c47501070b04041ccd501072de4041ccdd0107221c041c79f01073534041cb8301072434041cac10107375c041c7e10107388c041c46d01073bc4041cd2301072b2c041ccbf010729d4041c1bd0107377c041c1df01071a2c041cec50107093c041c00701071d2c041c74d01071e74041cad501072b44041cad701070884041cacb01071b7c041c05d01070afc041c1ed01070c74041c487010708dc041c5d5010728bc041c82b0107174c041c67d01071a0c041c67301072664041c42f01070ca4041c565010724dc041c54101070bd4041c51101071e6c041cacb01071f94041c7e701071f14041ca4d01072e34041c73101070c7c041c95d01072554041c083023326e408cc11904932804124424f9c66093e71d824f81ba093e19c824f9bd6093e52b824f8856093e55e824f9872093e2c4824f8c8e1c3a083c339020d092611688f8842b017410ac237042b175410ac86d042b218410ac4db042b0b5410acb8d042b1cc42a141ed800e07b656b81ed95aa07b63ce81ed926e07b611081ed95a207b62a081ed85ea07b629281ed8a4607b66eb81ed8f3e07b66a681ed9de207b616081ed99aa07b65bc81ed99ba07b644381ed857e07b602e81ed9caa07b610a81ed8b5a07b612781ed842a07b600381ed8e9607b63a681ed949a07b672a81ed9a4607b616081ed99aa07b65bc81ed99ba07b644381ed844207b656a81ed95a207b668681ed9a2e07b669581ed95ae07b627381ed9d2a07b62a081ed8f3e07b66a681ed970607b648681ed958207b66eb81ed8fc207b671181ed88da07b675281ed9de207b63ce81ed857e07b641781ed83da09264bb82499bd609264a28249863e092647982498ba209262d28249835609263e68249942a0926428824984e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc44004c00900cb1744032c1cf00cb28f4032ca2700cb2944032c84300cb28bc08840098622002656a80098072002668680098cc2002666a80098616002633180099d2a002624e80099bd600267628009905e00264bb80098a8200261c380099c46002672a80099bae002604180098f8a002602e8009823e00264238009864e00261968009955e00264a28009973e002643c80098d9200263638009833a002627f800981f600261158009953200264d080099332002624c8009816600260fc80098d8600260fe8009848600266918009959200265bb80098cd2002613080099466002656080098fc2002651a800988da002604780098baa002615b800985760026004806593fa019650e806588a2019603287ae811f1d2c047c1f9011f099c047c977011f2b54047cb9f011f3354047cd0d011f3bc4047c4e7011f1324047c201011f3a94047c7c5011f28bc047c2ff011f0454047c63d011f153c047ccc1011f0b1c047c2c3011f0f2c047cd17011f14bc047c08f036734ac0d9c32b03650986059826180ba098624c8261870e09862e08261855209865a682618d6e098616a826184c213a208fc311023f335408fcad5023f00e408fcef1023f139c08fce95023f127408fcdeb023f3b1408fc82f023f25dc08fc541023f0e1c08fcdd7023f3a9408fc083023f1f1408fc05d023f289c08fca51023f130c08fc12d023f136408fc487023f122408fc111023f088408fc74b023f1d3408fc2f5023f293408fc523023f149408fc945023f2e7c08fc879023f28cc08fc359023f132408fc541023f2b5408fc387023f18f408fc11f06a30d441b8c03506e30dec1b8c4ff06e30a941b8c0b306e316b41b8c24306e301dc2954359945e0d662ea835981020d6615b83598bae0cf2195cc39099d044624481118a8204461c3811180ba04462e081118552044610f8111969a04462d6811185ea04463f9811189fe04460598111875604462748111835604460f0811086232b54188c03906231324188c97706230e1c188c7c506230174188ca1506232174188c49f06231ccc188cb0306232514188cb9f062307e4188c1fd06230cb4188c27f062303ec188c2c1062325dc188c85d06232514188c54106232b54188c387062300e4188c4c906232d04188c48706231ccc188c32d06231b1c188c9a106232854188cb03062309fc188c0b30623099c188c0fb06230174188c49f062307f4188c6c306232664188cd0d06233354188c30b06233bc4188c4e706233a54188c49d062337ac188c20106233a94188c08306232b24188c089062328cc188cd2306230574188c2c7062328c4188c11506233374188c5d515c90b062e982c1856e0b061a682c180120b06299823a82bb21440aece0102bb19840aec66302bb388c0aecdd702bb20e40aecd1702bb19a40aec67702bb11b40aecac102bb34ac0aec27302bb288c0ae40898166022650a8089870e022604180898f8a02262e08089855202265a6808981120b065a982c189d2098604a8261877601f208ac977022b2e7c08ac7c5022b1b7c08ac1cb022b0454130c5c104c31d2c130ca2f04c30bfc130c63d04c30b0c130c2790a5d04561548115969a0a0201ccad500732b2c01cc6df007320bc01cc38700731f1401cc11500732b2c01cc9770073150401ccad500730e1c01cc08300731f1401cc05d0073285401cca130073217401ccb03007302fc01cc9450073253401cc5c100732a4c01cc9550073088401cc73700732a5c01cc4e50073098401cc32d007309fc01cc49f007302cc01cc243007300e4160c13d05831334160c3b1058312ac160ca73058327bc160c7890c05098656a826190ba09863e28261870e098627282618e6e09864cc82618a8209861108261952e09864bb8261929a09865cf8261942a098656582618dbe098613082c194722032130c2610583090c05a4115858204561938115865a04560e781158d920456363811589fe045608a83118356269a160cad505832b2c160c6df058320bc160c97705831504160c3870583020c160c7c505831394160c24905830884160c74b05831d34160c73705832a5c160ca4d05832664160cb9f05832534160c31105830994160c4ff05830b0408a43118e960c463a68311949a0c46110831184c20c4612180b4858306ac2d242498dbe09264178249870e09263e282498b82092610f824984920b060d589d28073266401cc74d00731d2c01ccacb00731b7c01cc7c500730bfc01cc03904d320dc32b42618e9a09863a582618f8a0986517826185fe098631e8261906e09862978261812a098630982618cb20986131826196e61762127c74d049f29345d540c792ee031e54f80c78ef6031e2fd80c782d6031e38280c78e9a031e18f80c7949a2e8a04fcacb013f05dc04fc175013f05c404fc305013f1d9c04fc90f013f210404fc71d013f21e404fca4d013f099c04fc60d013f0c9427f40998532059a01cc99900731d2c01cc74d0073293401cc22100732b5401ccacb00731b7c01cc97700731f1401cca2f00730c7c01cc2ff007320a401cc63d00732e7c01cc94d0073226401cc3cb0073144401cc4ed0073148c01cc2430073026401cc09f007301dc01cc8370073096c01cc0c7007314bc01cc26100731dd401cc65d0073011c01cc039008904564cc81158f9a) (ReplayFast.packedGroup 6 0x23e02e808f893a023e0ae808f811e029e00180a7839e029e51e80a7856e029e52880a78b5a029e24380a78912029e20b80a7814e02fe36380bf8a1a02fe04a8324814f05c4053c173014f000c053cad5014f020c053c7c5014f0174053c27b014f08ec053c505014f0254053c441014f24b4053ca1d014f17ec053cb4d014d023e004808f99aa023e005808f95aa023e686808f8616023e331808f9de2023e273808f9d2a023e04e808f893a023e6f5808f9d8a023e088808f8402023e0b5808f870e023e72a808f9bae023e752808f8106023e3e2808f817e023e660808f858e023e41c808f9a2e023e334808f811e065610f8195846606561118195844a065603f819595e606566a681958bf606564c7819584fe065627f81959bbe065605c8195882a06565cd81959a4606565458234811f0024047ccd5011f002c047cad5011f3434047c30b011f198c047cdd7011f05ac047c111011f02fc047c2c7011f20e4047c669011f345c047ccc1011f3bc4047c4e7011f3a54047c09d011f1274047cdeb011f3b14047c201011f20bc047c977011f1504047c387011f388c047ce55011f3a94047c7c5011f1454047ca97011f2664047c08f032b348c0cac115032b25140cac7ad032b35340cacac1032b1f840cac46d032b08d40cac333032b047c61c415d8e96093a08fc0d113a104564cc8115908604565268115953a04560d0821482230274088c4c902230024088c16b022320bc088c54102232b54088c38702233a94088c08302231f14088c05d02232854088c49f02231c74088cb030223282c088c32702230cb4088c27f02231b1c088c26702231d4c088c4e702232a5c088c111022b23cc08ac8a9022b0c7c08aca9d022b28bc08ac1a1022b261408ac9e3022b0df408ac1b5022b025408ac173022b05c408ac911022b0f6c08ac505022b24a42fd411195aa04461c381118a82044626481118e3a04461938111865a04463638111952e044642e8111942a0446581811184fe04463a981118166044613381119de2044674a811183fa04460fc8111941604464bb81118f8a044602e8111928a04465cf8111975604463d681119a9a044616081119592044666a81119a1a0446185811190da04466f5811190ba04460b581119a460446121811182ba044616381118e0a04462a8811185fe20da04ec009013b05ac04ec82f013b25dc04ec7c5013b2b2c04ec6df013b1c1404ec31f013b093c04ec111013b375c04ecad5013b002404ecacb013b1c1404ec09d022b353408accd5022b002c08acd0d022b0c2c08ac663022b10c408ac7c5022b020c08ac977022b05ac08ac31f022b093c08ac5fb022b2a4c08aca99022b3bc408ac4e7022b3a5408accbf022b0a9c08accdd022b3b1408ac6df022b20bc08ace23022b395408acea5022b017408aca15022b214408ac86d022b217408acb03022b380408acdeb022b253408ac677022b11b408ac115023f04c408fc133023f174c08fc743023f027c08fc573023f314408fca31023f09fc08fc839023f0d3408fcac1023f30e408fcd2303f504564aa8115942a04562c98115890e045650581159606045624f811595aa045677881159d8a045638281158a8204561c381158f8a045608a811f99aa047e686811f8616047e273811f9d2a047e153811f99ba047e36f811f9bae047e752811f8072047e54b811f94ce047e4b5811f8956047e518811f8ece047e41c811f9a2e047e32f811f95e6047e61c811f8666047e6918234822b1c7408ac32d022b09fc08ac6c7022b2da408ac267022b02cc08ac2ff04f1044605f8111839e027a05fcad5017f1c1405fc31f017f1b7c05fc82f017f25dc05fc541017f0e1c05fc7c5017f038c05fc999017f022405fc4f5017f023c05fc6f7017f293405fc829017f18f405fc667017f2e7c05fc899017f0f3405fc095017f0f7405fc61f017f171405fc837017f26a405fc87b017f0adc4de408f8eb2023e076808f91ee2bc2044c70501131f14044c2f501132a5c044c37d01131544044c19701131834044ca5b01131bdc044ca4d061900e60cb81ec801320bc004cad50013020c004c7c500130174004c009007323cc01cc039011302fc044c4c9011322a4044c8f30113237c044c8f501130174044ca1501131ccc044cb03011309fc044c75301130224047c5d1011f0adc047c31f011f28bc5864089899202263998089942a0226581808984fe02260598089968202262438089865a022636380899332022602e8089893e02265098089905e02262a080898f8a0226044808f945e023e032808f8486023e09e808f8356023e24d808f930a023e377808f869a023e41b808f8c26023e2fb808f811e065205fc7cd017f06ac05fc065017f170405fc2a9017f087c05fcb3d017f044416a403995aa00e6004803991e600e64178039810600e63e28039959600e62728039822a00e656a8039870e00e60048039959600e6454803991e600e641780398a8200e604180398f8a00e650a8039942600e605f8039863600e62e08039952600e64948039844200e639b8039945e00e61328039827a00e627f8039869a00e601c83ce822b1f3408ac1ab022b0194124408f92ba13ca032c221134d00e62fe803989e6126a004cad5001300e4004c49d001320bc004c9770013020c004c7c50013)) (q (ReplayFast.packedGroup 6 0x3434047c661011f3354047c30b011f198c047c86d011f37ac047cec5011f1504047c387011f0bd4047c511011f1cdc047c489011f121c047c999011f1d34047c74b011f2934047cef1011f348c047c475011f388c047ce55011f375c047cacb011f32fc047c2a7011f3374047c081011f28cc047c09d011f10c4047cb4b011f242c047ca31011f2904047c0cd011f070c047ca75011f28bc047c5d518a10206330808199aa020618580818cc6020643680819bd6020642880819c020206762808190ce020650880819426020674a808188ea020672a80819bae020602e8081863602064a4808192ba02064aa8081872602065bb80818cd2020633b808188da0206344808192da02063b88081931a020672680819c7602061398081923a020669580819a2e020619780819872020600882f080fb150403ecad500fb0e1c03ec08300fb1f1403ec05d00fb170403ec7bb00fb029c03ec2a900fb087c03ec49f00fb24a403eca1500fb0bd403ec51500fb09c403ecb0300fb07ac03ec99900fb0a0403ec08f00fb1b7c03ec6dd00fb1e5c03ecacb00fb0a3c03ec1fd00fb289c03ec73d00fb09fc03ec26300fb13dc03ec00500fb023412e4025801200962a0802595aa00961c380258106009603e8025804a0206001808182ee020605a80818256020611080818e9602063a680818bae02065268af8804b01f4012c009004b1504012cad5004b0e1c012c05d004b029c012c221004b0bd4012c523004b0204012c463004b25f4012cbaf004b137c012c075004b02d4012c2b7004b175c012c1e5004b0974012cac5004b0fcc012c3af004b0ea4012ca59004b00940b0c161032b14241a3408180fa020605380818e9a02063a58081949a020656a8081870e020639b8081933202061108081832a020627380818a82020617a80818a4a020629180818a22020674a80818912020624380819de2020600480819bae0206752808180ba02064a28081973e02064a68081946602067628081835e020624e80819bd602060d08081906202064268081905602067008081945e020613280818baa020627f808199aa0206147808187ce02062308081893202062688081895a02020d7c90b035f2b540d7c0a7035f08840d7cd0d035f19840d7c4e7035f15040d7c387035f0bd40d7c511035f3a540d7cef1035f1cdc0d7c009035f38cc0d7c475035f388c0d7ce55035f375c0d7cea5035f1f140d7cacb035f32fc0d7c6df035f0a9c0d7c111035f0b140d7c84d035f21940d7c82b033904ae3e2812b82e204ae424812b82e604ae2a0812b870e04ae02e812b8b8204ae10f812b85ea04ae28a812b825606be24381af891206be27281af812a06be0a681af8fe60e8a0d0cdd7034334340d0c6610343348c0d0c90b034319940d0c43103433a540d0c999034300240d0ce33034315040d0cad5034311d40d0ce23034339540d0c7c5034301740d0c0bf034306840d7ccc1035f0a9c0d7c2c5035f2ddc0d7cac1035f1f840d7ca35035f11b40d7c689035f25b40d7c771035f26340d7ce4d035f38ec0d7ca5d035f25840d7c965035f0a940d7c5ad067906864cc81a195aa06861c381a18dbe068629781a1812a068630981a18dde068613181a1956e06864dc81a1936a068613781a18356068617481a18dea068616181a1895a06861fc840a833b38040cecdeb033b28bc0cec2d7033b17540cec6411a2d065656c819583560192088c99902231504088c0bf022314bc088c61302231964088c26302232adc088c1af0a2502fe41b80bf848602d2053c541014f2b54053c387014f020c053c7c5014f1704053c7bb014f0aa4053c21f014f0bd4053c515014f2684053c487014f1224053c14d014f2664053c541014f2b54053c387014f1f14053c05d014f029c05fcacb017f1fcc05fc4ff017f02cc05fc4f7017f025405fc3b3017f0acc05fca71017f0eac05fc243017f06ac05fc787156d029e24480a79332029e56a80a78a4a029e2a080a7870e029e02e80a78dbe029e2a880a786fa029e01c80a7832e029e04a80a78dde029e27b80a79372029e4da80a784fe029e27f80a785d2029e25b80a7805a029e02580a789b2029e26880a7922e029e21480a7836e029e37a80a7906a029e13180a78872029e0d580a7800a093203ec00900fb38cc03ec54100fb2b5403ec47500fb0e1c03ece2300fb395403ecdd700fb020c03ec7c500fb017403eca1300fb284403ec86700fb217403eccd500fb251403ec94d00fb2a4c03ec95500fb3bc403ecd0d00fb0c2c03ec39300fb027403ec5c100fb01f4053c21f014f127c053c5d3014f1394053c28f05e901f61c3807d942a01f6581807d8a8201f602e807d8b8201f6154807d843e01f6138807d96f601f624f807d96a601f617a807d850201f6047807d8dbe01f63cb807d959601f6513807d84fe01f627b807d812a01f61dd807c813b335404ec00b013b198c04ece95013b21b404ecdeb013b214404ece01013b3b1404eca33013b348c04ec431013b2ddc04ec677013b2b0404ec46d013b09cc577408f870e023e2a0808f952e023e1be808f8072023e04a808f8e66023e27b827e801320bc004c009011f0444047c08f013b22b404ec8f3013b22a404eca9d0f99023e088808f813a023e004808f905e023e4bb808f95aa023e1c3808f8f8a) (q (ReplayFast.packedGroup 6 0x26670080999bd6026609a80988223087c088cd4d02233354088c00b02233434088c30b0223198c088c43102233bc4088c2a702233374088ce95022338cc088ce550223348c088c0a702232534088c955022325ac088ca31022320e4088cd1702232bcc088cd2b02231f84088c46d02231a24088c96d02231dc4088c98d02233934088ce3b02230d9c088c9fb022301b4088cd3702232b24088c90b02230e4c088ca75022308c4088c22f022300a4088c825022321fc088cc510223136c4e440cd94ce03362a880cd832e033610b80cd8f0203364f88262814f2664053c857014f2934053c60d014f1d64053c61f014f0644053ca5b014f1bbc053cab7014f27a4053c5f3014f16f4053c6a31505022656a80898dbe02263e280898a8202261c38089952e022607180898b8a02264cc80898c1a022604480a790561bda040c02501033354040c00b01030024040ce3301031504040cad5010311d4040c3870103388c040ce550103375c040cea501030174040ca150103219c040c851010321b4040c85d0103127c040cb030103282c040c59301033b14040ce01010337ac040c48701033a54040c4e7010301f4040c081014f289c053c1f9014f1b0c053c1fd014f0cb4053c27f014f2b24053c6c7014f02cc053c3eb014f3bc4053c753014f3434053c30b014f0274053c2c7014f345c053c2d7014f3534053c2a9014f1eb4053c271014f2524053c281014f13dc053c441014f0724053c08d014f0eec053c50b0ee9020674a808190da02066f5808190a2020670080819d8a020650a80819416020666a8081801602062a0808188ea02061c380819bae02065658081997e020636f8081854e020666e80819de2020668680818616020633180818102029e10f80a79a9a029e69180a78862029e33b80a788da029e34480a792da029e3b880a7931a029e72680a79c76029e13980a79582029e41c80a796ae2dda04ec6df01031f14040c2f501032a5c040c37d0103065c040c60d01031bbc040c6f70103070c4da407d9d2a01f6436807d9bd601f6428807d9c0201f6762807d90ba01f6433807d942201f6509807d99aa01f6005807d88ea01f672a807d928a01f64a6807d8f5a01f6549807d92aa01f66a6807d9de201f61c9807d9a1a01f6185807d8cc601f6218807d8cee01f6236807d8d1201f64b6807d8ee201f64c6807d9c9a01f671d807d84e601f6560807d9a462dda012c009004b1504012cad5004b0e1c012c083004b1f14012c05d004b009403ec00300fb05dc03ec5d300fb02d403ec2b700fb04ac03ec22100fb1d2c03ec74d00fb0bd403ec5d700fb293403ec41700fb139403ec9af00fb0a3c2094025804a01f6004807d95aa01f61c3807d810601f602e807d80fa020639b8081890e0206244808181020276231809d92fa0276499809d8636027605a809c81030204053cad5014f0024053c025014f01f4053c221014f3434053c661014f1504053c387014f0bd4053c525014f148c053c511014f3a54053c74d014f1d2c053ca4d014f3bc4053cd23014f1cdc053ce33014f11d4053ce23014f3954053cdd7014f020c053c05d014f029c066c4c9019b0334088c64502231b7c088c6dd02231d94088c76102233304088c6b102231994088c2a702230b14088cb77022319a4088c11102c328cc0b0cec502c312740b0cac102c337ac0b0c7e102c328d40b0c46d02c31a240b0c96d02c31dc40b0c98d02c339340b0ce3b02c329740b0cdff02c338040b0c88102c31c9c0b0c84d02c30d140d04111899204464cc81118a8204461c381118f8a044618d811192920446154811184e2044622081118fe6044627f8111816604461d5811189ee04460d58111833e04460468111876604461dd8111906a044612e8111935e04461bb8111868e044614381118d261ab2066c541019b2b54066c387019b0884066c2f5019b1444066c74d019b0174066c08f019b20c4066c825019b20ac066c38b019b28bc066c065019b22e4066c5d5019b067c066c575019b0a3c066c813019b18c4066c499019b2714066c3af019b0ea4066c417019b12b412940a78102029e56a80a78012029e01280a780fa029e11080a79a1a029e33080a789ce029e2a080a7870e029e17a80a78a22029e74a80a79de2029e39b80a79c66029e23a80a79c46029e72a80a79bae029e75280a79596029e65f80a78dbe029e15380a79d8a029e16280a7814e033651980cd811e033641280cd909a033643280cd90560336485819c814f1504053c387014f0884053c2f5014f1444053c74d014f1d2c053ca4d014f020c053c7c5014f0c6c053c949014f09c4053c0a7019b20c4066c82b019b28bc066c265019b13fc066c4f7019b0ecc31840a78552029e4cc80a78222029e56c80a78a9a029e1688878813b05343c7408f8442023e2a0808f8f8a023e047809d82720276309809d817e14ba047c999011f2adc047c1ab00c9020656a808180120206012808180fa020611080819a1a02061c380818e6e02062448081890e02063a680818e96020652680819de2020669180819c66020623a80819c46020672a80819bae0206041808180ba020666a8081861602060478081893e02060fe80819592020604e80818636020604080a78552029e13880a79982029e0e58280811f2b54047c221011f) (ReplayFast.packedGroup 6 0x314402fc2b700bf2de402fccdd00bf28c402fc05f00c3087c030c22300c30894030cd4d00c309fc030cec500c33bc4030c4b700c3136c030cdeb02cd017e019805f8ba6017e15b805f816a017e0ba805f82e2017e3b3805f8006017e099805f8262017e3e2805f95aa017e012805f8012017e2a0805f870e017e02e805f80c2017e56a805f870e017e3e2805f8106017e012805f8a82017e54b805f8066017e15b805f816a017e0ba805f82e2017e3b3805f82ee017e0b9805f8006017e004805f9c66017e711805f9bae017e36f805f8e0a017e28a805f8aa2017e2e2805f8912017e04a805f8c1a017e526805f80be019e4d7806780fa019e38e806784fe019e4c98067869a019e2fd8067925217f2030cacb00c316b4030c41700c325fc030c8d100c329c4030ca6300c31144030c2f500c3148c030c52500c30a3c030c49f00c30404030c49900c31834030ca7700c30f0c030c2510485017e1fa805f882e017e12a824a80671f14019c08300672b54019c02500673a54019ccd50067002c019c16b00670024019ce33006711d4019ce2300673954019cdd700670174019c0810067017c019c0610067087c019cd4d006717ec019cd0d00672a64019ca93006724f4019c929006724cc019cec500673bc4019c30b0067198c019c431006701fc019cef10067088c019c225006709fc019c7c500672b54019c54100670e1c019c6df0067038c019c999006713fc019c03300cf32fc033c4c900cf1c7c033c72100cf019c034c61300d31834034c6ef00d31bdc034c1c3136d019e30080678cda019e492806789e62052019c225006713fc019c4f50067375c019c21f00673534019ccd50067002c019cd0d00670c2c019c663006710c4019cec50067088c019c27f00672b54019ce95006711d4019ce23006701a4019c83900672bcc019c7e1006711b4019c689006725b4019c77100672634019ce4d006738ec019c367006727ec019cd37006728fc019c90b006708bc019c82500670a9c019cad5006711d4019ce230067375c019c075006706ac019c2d50067136c019c4a5006737ac019c8790067019c019ca25006714ac019c167006723fc019c32f006700cc61c407f858e01fe03f808990720226579808986ce02263f080899c76022623682ea80c3017c030c08300c32b54030c02500c33a54030ccd500c3002c030c00900c338cc030c54100c311d4030c38700c3388c030ce5500c3375c030c05d00c30184044cacb01133304044c2c701130a9c044c8210113198c044cef101130bd4044c5150113148c044c52501132664044c839011319a4044c089011b1eb4046cec5011b1274046cd4d011b37ac046cac1011b1f84046ca35011b11b4046c689011b25b4046c771011b2634046ce4d011b38ec046ca5d011b3804046c961011b2594046c84d011b0a94046c5ad0679022656580898f8a02262fd80898dd602262d680899596022626480898a8202261c380898f8a022613880898fe6022627f808989ee022604a8089811a02261be80898566022632280898d6202262cf80be80d32ca419740678a82019e56a8067870e019e056806787f2019e03380698fa601a203ac99900eb2adc03ac9e500eb184c03ac4f300eb25a406840618a8201861c380618a2a01864cc809c80bf020402fc7c500bf020c02fcad500bf009402fce9500bf335402fc00b00bf002402fce3300bf150402fc47500bf0e1c02fce2300bf395402fcdd700bf017402fc09900bf017c030c21f00c3088c030c22500c33534030c5fb00c33434030c27f00c32a64030ca9300c33b14030c49d00c308cc030cef100c30c2c030ca5100c304b4030cdeb00c303ec030c66300c300d4030c43100c32c3c030c08900c3118c030c97d00c32ebc030c4df00c301d4030c061014f294c12e40898112029e26480a78f8a029e36f80a78e0a029e39080a78e2a029e06680a7814e04565cf8115929a04561a4811592aa045617481159376045608886fc81130b1c044c07f011320e4044cddf01132bcc044cb910113077c044cdf301131f84044ce3b01131a1c175405f8132017e040805f95aa017e012805f9d2a017e66a805f8016017e0b5805f8012017e719805f8a82017e23a805f870e017e711805f9caa017e6eb805f952e017e044805f9982017e163805f854e017e410805f8cc6017e778805f85ea017e28a805f8a46017e292805f9072017e334805f80be04563d681159d8a045624e81159a9a04566f58115958204563f08115946a045623681158d1204564b681158ee204564c681159c9a045671d8115861e045652e81159bfe04567008115909e04564268115910204565cf81a080bf132402fc08300bf1f1402fc05d00bf17ec02fc6eb00bf16b402fc05f022b215c08ac115025709c4095c26702571fcc58c41118dde044627981118efa187202fc94500bf1db402fc46300bd026604080998f8a0266041809995aa026601280999d2a02660b580998012026671980998a82026623a8099870e026671180999caa02666eb809980ba02665658099997e026636f80998e0a026615380999d8a02660448099843e026611280999a9a02662fd80999532026654980999de2026607180999332026627f8099819a0266088809988c602664be8099909e0266435809989be0266555809998a2)))) (q (q (ReplayFast.packedGroup 6 0xb6517802d8b8200b6154802d843e00b6138802d850200b614689cc804b2a7c012c009004b2b5c012c395004b020c012c7c5004b170408e401395a2004e56b80138012004e04180138f8a004e02e80138f76004e18d8013952a004e51780138ad2004e15480138002004e5b28013872a004e2a080138652004e11b80138026009654b802584e2009637180258ada009656a802581f2009621780258a46009634080258892009622a8025804a00b6041802d8f8a00b63dd802d8ba600b6415802d95a200b602e802d8dbe00b6047802d942a00b624f802d9472082a012cacb004b289c012c28314ed00260048ad6801705cc005c66f0017063c005c4650be1002604180098f8a0026004800b8016009654f80258ace00963bd80258bf600960b580258e960096156833480170024005c025001725f4005c8670017218c005c97b0017118c005c959001709d4005c6190017020c005c7c500170174005cad10017052c005c4df00170adc005c0c300171ebc005c13d00171b8c005ca2f001700b4005c5c1001717ec005c05f00172a4c005c123001500b62a0802d829a00b610f802d873200b62438514804b0024012c025005b05ac016c959005b09d4016c619005b1f14016c6e3005b28bc016c02d006700cc030c12300c30b6c030c67f00bf05ac02fc30900bf15e402fc70d00bf15ec3844033855e2932016c959005b2534016c2af0559009630c80258f8a009602e802595a200963718025804a00b6110802d945e00b6032802d84ca00b609e802d8baa00b658e802d834600b65b8802d951a00b61cf802d82b600b6243811a804b2564012cad1004b29b4012c619004b020c012c7c5004b1704012c271004b0aa4012c21f004b0a04012c28d004b2a34012c13d004b0094016c619005b1f14016ca6d005b020c016c5c1005b2b44016c21f005b0aa4016c281005b0a34016ca8d005b010c016c541005b0174016c847005b00b4019c03300bf099c02fc83b00bf0e5c0a540338d522932012c94d004b1aa4156400b8f8a002e378800b8dee002e54e800b8412002e4f2800b89e62dc2004cad100132b54004c08300131f14004c05d00130e1c004c54100130024005ca9f00172c9c005cb430017159c005c77b00171074005c5fb001705ac005c51100171d2c005c74d001728bc005c6f100172934005c0250017031c005c0330017002c02fc00300bf05cc02fc17700bf05d402fc5d300bf070c02fc8b300bf02d402fc2b700bf175c02fc24300bf057c02fc41700bf0b7402fc5e900bf26bc02fca130e6100ce2b38033810600ce3e280338ef600ce0b58033953e00ce2fd8033945e00ce3a68033964e00ce37880338e9600ce2a08033870e00ce5a18033883a00ce288803380ba00ce36f8033818e00ce0058033838600ce4ad8033948200ce13180338c2600ce29780be804b1f14012c009004b2a7c012c083004b159c012c5fb004b1d34012c74b004b1dec012c16b004b2b54012cb27004b1bc4012ca2f004b1504012c387004b2d0c012c41d004b148c012c511004b3534012cef1004b155c012cdd7004b0174012cacb004b3304012c2c7004b0094019c8a90067070c019c95b00670adc019ce5500673a54019ce230067375c019cd0d00671984019ccd500670c2c019c663006710c4019c83900672b04019c7e1006711b4019cad5006711d4019ce3300671a24019c96d0067348c019cd17006734ac019c20100670e1c019c5ad00670dac019c833006737ac019c20d006701a419f40258e9a00963a58025949a00965d1802592ee0182005ca4d00172a7c005cba30017291c005c46300170adc0af40098a82002656a8009870e002672a80099bae002602e80098012002e012800b99aa002e019800b8442002e3d4800b9de2002e6a6800b8016017e001805f8ba6017e4ed805f98a2017e05a805f856e017e2eb805f96f2017e20b805f99ba017e468805f910e017e6f5833e8017388c005cad5001711d4005c009001738cc005c025001700cc005c22100173bc4005c05f00172b2c005c7a900173534005ccd500173434005c30b00170b1c005c83900172b04005ce5500173a54005cdd70017002c033c66300cf10c4033c7e100cf11b4033c68900cf25b4033c06700eb3a9403ac4e700eb1a7403acd2300eb345c03acd2b00eb080403accc100eb150403ac38700eb0bd403ac51100eb05ac03aca2f00eb20ac03ac73700eb1e9c03ac74b00eb023c03ac76100eb288c03acddf00eb2e4403ac49100eb292403acabb00eb29d4034c33300d3314446540678992019e6eb8067942a019e13980ca80c30b1c030c7a900c33534030c74d00c31d2c030cef100c31e9c030ce5500c30174030c15d00c3291c030c84f00c321ac030cc5100c33804030cdeb00c30adc19f405f8a82017e019805f8442017e56a805f870e017e17a805f8a22017e012805f82d6017e517805f9056017e39b805f9332017e041805f8dbe017e047805f8e9a017e3a5805f949a017e0b5805f945e017e3d3805f9426017e433805f9756017e4a4805f8386017e4ae805f92aa017e4e2805f936a017e225805f8e260442019ccd500670024019ce3300672b54019c4750067388c019ce550067375c019c05d00673a54019c03300bf05d402fc17100bf174c02fc9db00bf33a402fc76700bf) (ReplayFast.packedGroup 6 0xfc03fcad100ff150403fce9500ff11f403fcea500ff122403fc4e700ff3b1403fc29300ff1f2403fc08700ff01fc063c4e7018f211c063c329018f3954063c58b018f0c4c063c795018f05e4419407f944e01fe0f0807f83c601fe123807f875601fe512807f80fe039a032c065018f3bc4063cad1018f211c063c329018f09fc063ce55018f162c063c0b3018f0c4c063ca93018f2a64063c243018f041c700406582220196710806586ce019671d80658d1e019608a80659caa01960ed811a804b2b2c012c7c3004b1b7c012c615004b03e4012c23d004b009436940119876004656380118186004606f801180ca004665f8011865e004656580118dbe00463e1801195a2004637180118baa0046517801189ce004653680119bae004602e80118a82004606380119c42004607c80118de2004611e80118dee004613580118da600460d58011823a00461cf80118a2a00461f08011802204ae0a985c0823b1b3c08ec21d023b09ac08ec7c3023b2b4408ec0e3023b37ac08ecec5023b30ec08ec655023b2b1c08ec05d023b029408ecea5023b3bc408ec31d023b0e7c08ece55023b004408ece95023b185408ecd4d023b17e408ec5c1023b004c08ec263023b2a4c08eca99023b1f9408ec673023b19f408ec6250e81046e0da89b4822b3a5408acea5022b0c4c08ac96d022b37fc08ace01022b1dc408ac381158504462378111877a227a083c54f0c4d0406264810194da040613381018c22040631a810184fe040605b8101944e040607d8101967e04063e481018dbe03e207dc1e115b903e6308876e80cb2d3c032c5d500cb2944032c59300cb0cb4032cb1700cb2b44032c6e300cb0e7c032c26b00cb060c032c23d00cb1914032c63500cb1644032c19300cb02dc032ca0f00c9037e56380df81a2037e56880df8186037e53680df966e037e2a080df816a037e1cb80df8486037e07c80df95a2037e56380df8e92037e75280df81a2037e59b80df872e037e4d380df833e037e61d80df8caa037e5aa80df98a2037e44380df921a037e15b80df9a46037e06180df81c6037e6f580df89ce037e76280df9702037e6eb80df8402037e04f80df9a9a037e56080df8fc2037e51a80df873e037e05380df890e037e27f80df9d2a037e71080df91f6037e18a80df88da037e0aa80df9a1a037e51280df8c86037e56480df99aa037e52e80df8d6a037e34580df80c6037e55d80df9bbe037e4df80df9492037e71380df8c9e037e77880de81f32b2c07cc7c301f31b7c07cc0fb01f313fc07cc3c101f303e41ed40fb95a20e7a07cc9eb0cad039e72a831281c70c8c17d40cd89fe033624480cd819e0336048835c8197098c065c617053d031e2a0836481872b54061cac701872b44061c11f018715041b2400b9a46002e0de800b9bbe002a05fccbf017f0ccc05fc32f017f2b2c05fcdd7017f161c07340a781a20b4a04fc2710d6d027629a852081332254525408f9596023e65f808f8f6a2e62046c783011b1b642974089814a0022040c0a5001101fe27f807f866e1b5203ece3b00fb1a3c03ec6ab0dfd01e65408eac80eb125c5584069869a09fa033c5311c4d019650a806589b621e2031cd23029101862c3806190020c0a02fc079030500ce5bc8033921a00ce08c8033840200ce5658033997e00ce2c3816c80272434009cb8300272b041f4400b86ce041a004cad700130024005c013001705ac005c56500170ca4005c00b00672b54019c61900672564019ca6d006700cc02fcad500bf1b8c02fca6d00bf283437b4033959600ce5138033916200ce15782ac80170024005cad70017002c019c7f700672b5c019c48700670ca4019c565006710bc019cad1021d002e004800b95ae002e1c6800b8aca002e009800b82d6002e568800b8106002e3e2800b80ba002e565800b8066002e2a0800b80be002e133800b824a002e3a6800b8c1a002e506800b8f96002e54b800b89fe002e10f800b8dce002e2fd800b9282002e498800b8eb2002e005896880bf004c02fcad700bf2b4402fc00900bf2b2c02fc70500bf10bc02fc32900bf159402fc16b00bf08f402fc001021d00ce56b8033801200ce56580338dbe00ce00980338e0a00ce1c68033865200ce2b2803382d600ce5688033810600ce3e2803380ba00ce4bb8033905e00ce18f8033813e00ce019805f84ce017e3a6805f8c1a017e3ab805f8eb2017e076805f86fa017e05b805f8dde017e28b805f856e017e4cc805f8912017e243805f89fe017e2d9805f8d72017e373805f8b56017e238805f8086017e396805f889a017e0b2805f8c02017e498805f8bf6017e10f805f8c1e017e46e805f954a1cca019c00900672b5c019cad10067004c019cacb00671c14019c56500670ca4019c16b006708f4019c001006710bc087402d80c60d3a012c1ad004b065c131401395a2004e00480138106004e3e2801380ba004e0098025827a00962ea8025856e009601680258f8a009656b8025804a00ce1948033909200ce25a8033962600ce24380338b661b2a016cad5005b1864016caa3151900962b4877a80272b44009cad700270024009c08300271f14009c013004b2a7c012c941004b00b4012c009004b004c012cad1004b003c012ca9f004b0094019ca2f03e500b656a802d8c3200b6536802d8dc6)) (q (ReplayFast.packedGroup 6 0x15ac0afc32302bf12dc0afc4c502b505760a9815d8212057656a815d870e0576568815d8a8205760ae815f8442057e17a815f8a4a056a0aec32302bb2b1c0aec15302bb04240aecad502bb0e1c0aecad102bb15040aec4db02bb1f140aec6eb02bb2e740aec3c902bb13140aec05311c9056e2a0815b870e056e26d815b856e056e472815b8792014a0a9cad702a7127456540ad847202b627f80ad830a060a035c0ad00d701ac12141499c66052634681498d12052671d814988ea05267108366828b262c0a2cb93141104f6632813d8d66318a03fcd2300ff343403fcd1700ff34ac03fcdd700ff2b5403fc47500ff388c03fcdeb00ff38cc03fc1bd00ff0d2c03fcddf00ff38ec03fc33900ff393403f413b944604d605c813580da04d62368bb480ff263403f4019803204d601081359306288a08dcdeb0237377c08dcdf3023738cc08dc7e1023728d408dc06d023711b408dce3b02373a5408dce3302371a3408dc96d0237046c18941319a4604c66f581319c6604c60318131957604c66ef8131937e04c66f98131941204c671d86aa810f37ac043cdf3010f348c043cdd7010f26fc043cabd010f24d4043412b9d2a04ae6f5812b9c6604ae6ef812b80da04ae6f9812b9c7604ae3fe812b8d1a04ae55e812b92da046e74a811b8032046e083811b8f8e046a08ec675023b17bc08ec67b10dd046e321819a822b02b408ac3f911a1044653885c8821b3784086cdf3111d008e69c802391b634da010c023004300845124107825e041e09887fe803704e400dc13b0ffd006600c801b80362892080c9bf004901ce51a807386ce01ce6ef80739c7601ce6f980738d1e0452036cdd706cd004656b801195a20046008806d80da01ce1128073844601ce039810189fe040656380d081cf3a54073ce3301cf11d4073ce3b04ad01b6008806d80da039e56880e78ba6039e2ea80e799aa039e05280e781be039e56a80e79bd6039e56380e7823e039e61d80e78caa039e66e80e78196039e11280e78446039e13f80e79d8a039e52880e79596039e65f80e78666039e07381019de2040671181019876040632a81019a1a04061628101843e04066a68101905a040641c810195e604066eb81018fc2040623681019d2a040627381019d4a040672a800a81cf2b1c37d400b9bae002e711800b9a1a002a06fc22301bf089406fc22101bf2b1c06fc27f01bf037c073c4ff01a1037e53680df94a2037e25a80df9596037e3e180df8dbe037e59c80df8de200e2065caed065d01b6563806d95a201b6575806d802201b6568806d958e01b602e806d819601b603680df9596037e56d80c795aa031e1c380c78dbe031e11180c7844a031e11080c781a2031e13f80c7823e031e21f80c78d8e031e37080c78fc6031e17280c787a2031e32d83ca80db0294036cdeb00db0044036cc5100db30ec036cac700db1954036cb5500db221c036c82100db2b44036cd0d00db20e4036caf300db0884036c21f00db031c036c0cb00db2b2c036cd4d00db1fe4036cd1700db32fc036c35300db01b406fc41501bf20b406fc0b901bf088c06fc22501bf017406fcb3901bf1b8c06fc6f701bf335406fcd2301bf191c06fc70f01bf378406fc63701bf2e6c06fcdf301bf282406fcef101bf037c073cacb01cf1b7c073c7c301cf29b4073c19701cf0344073c27f01cf2d44073c4b501cf132c073c1e901cf0c14073c5290b01037e76280df9712037e72a878c81970044065cad101972b1c065c2230197089406140c79876031e56380c799aa1ad2061c0d1018713fc0eb40879a1a191a03fcef100ff290c03fc46b00ff0d5c20740658c52019630485c2804b11b4012c367004b1a2c012c96d0d5d004600880258ba60096008802582ea00960b88025818600960128065958e019600880658186019602e806581a201962e880658dc60196517806595a2019615b80658b5a0196032807f84ce01fe067807f828a01fe057807f8de201fe11e807f88e201fe231807f877e01fe439807f8dae01fe067807f94da01fe4d3807f873601fe47e807f835601fe086807f812201fe4c3807f94ca01fe3ca829a80cb13fc032ca5100cb052c13f4025959600963e180258a2600960b580258e0a00963718025847a00965178b388023030c008c05d0023037c008c5d500233354008c011004b2664012c6e3004b28bc012ca6d004b0094032cad100cb1504032c48900cb2664032c6e300cb28bc032ca6d00cb2b1c032c03f00cb0404032c23d00cb1b5c032c3c100cb019403fc7c300ff1bdc03fc6cf00ff098c03fc6170edd019636b80658782019661d80658caa019666e8065840201965188065921a0196563806595a2019604f80659a9a019656080658992019601f80658a820196244806593320196660806586660196031806580ca01fe719807f912a01fe03f808784fe021e04380c795a2031e13f80c7965e031e05980c78f2a031e12180c782f2031e41b80ca810f02cc043c2f3048501fe536807f944e01fe088807f81b601fe174807f8bea26d2032cef100cb038c032cdeb00cb375c032cddf00cb37cc032cac700cb2e04032c7e100cb28d4032cb9b00cb1b5c032c3c100cb2b44032c54100cb3a54032c47d00cb3a94032c48900cb2664032c4e700cb3b14032ca6d00cb019403fc4c900ff) (q (ReplayFast.packedGroup 6 0x35340b4c59d02d320840b4c66302d310c40b4cec502d3139c0b4ce9502d338cc0b4c5bb02d316e40b4c65102d328bc0b4c6f102d331940b4c00102d305a40b5c76d02d7070c0b5ca4102d727ac0b5c243016905a632a8169921a05a6560816999aa05a6628816982c205a61af81699d4a05a60de8134828f0f5c0a3c199028f05940a3c695028f1db40a3c6ef028f051c0b4c6f71551059661c81658caa059666e8165819605964868165958205965688165958e0596719816598a205963a481659d4a059609a816586ea0596511816586be059656f813d827a2b22087c153021f01cc087cdd7021f0224087c13f021f3954087c4e7021f2b1c087c7c5021f1b7c087c37d021f2b44087ce95021f11d4087ce33021f388c087cd4d021f30e4087c655021f1674087ccd5021f3374087c0cb021f2084087c663021f10c4087c90d021f2b04087c7e1021f11b4087c689021f25b4087cdeb021f28d4087c541021f3b14087c937021f3bc4087c2f5021f043c0b2c61f02cb0f5c0b2c19902cb01e40b2cea502cb11fc0b04079826a01e634e807993f601e63178079804601e675e80798ffe01e20aecad102bb15040aece5502bb3b140aecac702bb24dc0aec7c502bb0c040aec60102bb07bc0aecef102bb043c0aec22102bb1d2c0aec74d02bb28bc0aec2f502bb29340aec6f102bb070c0aec51102bb25240aeca8702bb22cc0aec96f02bb25ec3eb410f9a1a043e74a810f88ea043e719810f9c46043e6a6810f9872043e32a810f8b3a043e410810f8cc6043e218810f921a043e560810f8fc2043e236810f8d12043e4b6810f9bd6043e51a810f9a46043e568810f8dbe043e563810f8f8a043e0b4810f8b8a043e38f810f8e22043e65f810f99d2043e199810f80c6043e55d810f8262043e6ef810f937e043e4c6810f859226c2044c07301132b44044cac701131594044c089021f10bc087c329021f0574087c60d021f0594087c001021d057623a815d9c6605766a6815d9872057632a815d8b3a057666a815d99ba0576065815d90420576331815d80e605766eb815d88620576486815d958205763f0815d82a6057609f815d9c460576236815d8d120576762815d958e05763e2815d82ba05ae65f816b866605120b3cc3902cf0ccc0b3ccbf02b9059654481658dee05964228918828b388c0a2cd23028b2b440a2c565028b11d40a2cdd7028b1b7c0a2ce95028b37ac0a2ce33028b3bc40a2cd0d028b345c0a2cd2b028b0d2c0a2c1bd028b38ec0a2cddf028b39340a2c339028b0d040a2c2c9028b03740a2c361028b26c40a2c4690b8904fe563813f92b204fe30c813f94da04fe371813f83de04fe5068a88823b22745444073987201ce32a80738b3a01ce66a807399ba01ce0658073904201ce331807382a601ce6f58073958e01ce3e280739a9a01ce7198073959601ce6608073840201ce1998073860601ce1028073958201ce1aa80739bae01ce26480738fc201ce09f807395aa01ce710807392b201ce3fd80738c3201ce2368073951e01ce08e80738ad601ce54c8073952601ce77880739d8a01ce3ef807388e601ce5368073828a01ce72a807380c601ca08ec13f023b2b5408ec153023b353408ecc39023b335408eccc1023b0ccc08ec655023b337408ec0cb023b2b2c08ec201023b018c08ec4e7023b208408ec303023b081408ec59d023b198c08ecac1023b0d5408ecdd7023b1f8408ece21023b11b408ec4c9023b3bc408ec165023b054c08ecacb023b2b4408ec541023b2b5408eca6d023b2b1c08ec937023b1f1408ec619023b1fec08ec959023b132408ec565023b0ca408ec00f023b1ccc08ec7f7023b1c6408ec487023b22c408ec1e7023b24fc08e41659caa0596762816582560596752816584b205961938160828b15ac0a2cacb028b25040a2c8b10e3104fe61c813f8caa04fe66a813f99ba04fe065813f904204fe565813f840204fe660813f866604fe181813f840a04fe2ce813f8cc604fe6a6813f958204fe1aa813f9bae04fe3f0813f82a604fe6f5813f946a04fe264813f827e05162b581459de2051603a81459d8a05163ef81459bbe05165cd81459a4605166868145957605164df8145828a05963c681659caa057209fc475027f38cc09fcc39027f195409fccd5027f337409fc0cb027f208409fcacb027f080409fccc1027f0ccc09fc303027f081409fc59d027f198c09fcd4d027f2b0409fc355027f375c09fc7e1027f04fc0b2ce2302cb11b40b2c68902cb3a540b2c15302cb37ac0b2c06302cb01b40b2ce3b02cb39340b2c34102cb377c0b2cd2302cb34ac0b2c4c902cb3bc40b2cd0d02cb2aec0b2c9bf02cb0b240b2c36102cb05940b3ce5502cf159414241659a46059661c816599aa059619981659bd60596106816588fe05865688161816a2e9a0afc64f02bf008c0afca3f10650576264815c827f2b4409fc541027f2b1c09fc959027f1f1409fc619027f2a3c09fcacb027f07fc09fc6ed027f0e1c09fc4c9027f0abc09fc13f02bf10940afca9502bf1d340afc2f502bf29340afc3b502bf0ef40afc3b902bf0d240afc32902bf0a6c0afc0b514c504fe09f838280eb343403a415d8aca0576194815d962605763fb815d890e1a920a9cad702a72b440a9c15302bb04240aecad502bb136c0aec15d02bf) (ReplayFast.packedGroup 6 0xa9c03ec2c700fb208403ecd0d00fb20e403ecac100fb1f8403ecacb00fb00fc03eca6d00fb139c03ec20100fb256c03ec07d025737ac095cd4d02570a9c095c82102573434095c83902572b04095ca3502573a54095ce3302570ab4095c2af02573354095cc3b02570ccc095c063025704c4095cddf02572634095cb9b02572a44556407d860201f619a807d8ade01f6691807d998201f6153807d904201f641c807d958201f63f0807d9bd601f651a807d959601f6264807d840201f6719807d80c601f655d807d9bbe01f609a807d937e01f65cd807d9c4201f603e812b919a04ae419812b83f22cfa078cacb01e3127456b40818102004203fcacb00ff2b5c03fc00700ff2b4403fc14b00ff01fc078cad501e3034406e40e78102004203fc00700ff2b4403fcaeb00ff37ac03fcd4d00ff330403fc2a700ff314403fc29900ff02d403fc2b700ff2b5c03fc54100ff052c03fc07f01cf3954073cea501cf2b2c073cef101cf38cc073ce9501cf139c073cec501cf039c078c0d101e3030c078c39701e30d34078c0cf01e30894078c78501e33884078c15501e3175c078ca2501e31014078cdd70025039e76280e789ce039e00380e795a2039e57580e79a9a039e66080e7854e039e62880e78532039e48680e79582039e56b80e78296039e5c180e780fe039e72a80e79d4a039e56580e78402039e77880e78ad6039e06880e79bae039e3f080e781ba039e71080e788da039e09580e780c6039e66a8a7481bb0d3406ec43f01bb09fc06ec729047101f6719807d931601f203fc00700ff0d0c56b401998a20066086801980322af2030c65500c33374030c0cb00c30d7c030c061078901d62a28ac480e73bc4039cad500e7388c039c47500e701d409a4007800e2b5a00cc9350b09001e563800780e6001e09f80079a9a001e0a9800799aa001e0398007800e006674a8019958e00662b580199d8a006677880199872006632a801999ba006606580199bd60066719801988ea00666918019921a00665c180199582006668680199a2e00666958019803201fe30c807f8c2601fe711807f80fe037656380dd8ad6037600c80dd8c32037671180dd9a46037661c80dd8caa037666e80dd8196037656880dd9a1a037668b80dd9a56037648680dd958203765c180dd870e037676280dd9de203766f580dd9c66037600780dd9bae03760b380dd8fc203761a580dd837a037623680dd9c7603766ef80dd8292037619c80dd81ba039e078849280ff395403fcdd700ff1f8403fca3500ff11b403fc68900ff25b403fc07f01cf0ccc073ccbf01cf1324073c0e7028b01b40a2ca5d028b288c0a2c0230ffd04fe56a813f8c32043a00ccd23003330e400cc6550033337400cc0cb00332b4400ccd0d0033345c00ccd2b0033243400ccac100332e0c00cc47500333a5400ccec500333bc400ccdeb003338cc00ccdd700331f8400cca350033043c00cce23003311b400cc6890033006409fc475027f38cc09fcc39027f195409fccdd027f032c09fcb83027f243409fcac1027f375c09fc7e1027f388c09fc46d027f1a2409fcec5027f2b1c09fc7c5027f059c0a240199caa00664b6801980fe00661998019997e0066264801981ce0066036801980322972087cac7021f1f14087c959021f1b8c044c9d7011307bc5174079847a01e637b8918800f01cc003cac7000f1f14003c147000f3534003cc39000f1954003c59d000f3354003ccdd000f032c003c821000f198c003c073000f375c003c431000f3b14003c4e7000f3a54003ce33000f11d4003c089000f3954003cd23000f2434003cac1000f04fc003ce23000f043c003c00700f3088403cc76300f33bc403ccd0d00f334e403ccd1700f334ac03cca2300f304d403ccea50e91001e5638007821e001e30680078c26001e74a80078112001e72a800788ea001e719800782a6001e0398007827e001e71180079a9a001e61c80078caa001e2ce800799aa001e66e80078196001e41080078cc6001e6eb80078862001e48680079582001e3f0800788da001e344800792da001e6f58007946a001e69180079d8a001e27380078dbe001e3e28007916a001e2fd8007800e01e625180798de201e60008079908601e641580799de201e668680799a2e01e6695807980f205764be815d884e0576362815d8eda05763f3815d83ee05764aa815d92ba05760e1869880f330e403cc65500f3335403cccdd00f3032c03cc90d00f32b0403cce3300f3059403cc16100f33a9403c414795aa051e4ac81478c32051e53681478dc6051e0f78147945e18b2087c073021f2b44087c541021f04fc087ce23021f348c087c089021f3954087c475021f3534087cc39021f1954087c59d021f3354087ccdd021f032c087c821021f198c087cdd7021f10c4087cec5021f139c087c6df021f3a54087cac7021f24dc087c7c5021f043c0a3c221028f1d2c0a3c74d028f3bc40a3c2f5028f29340a3cd0d028f14440a3cd17028f14bc0a3cd2b028f051c0aecac702bb1f140aec07302bb1b7c0aec10f02bb2b440aec22102bb054c0aec93702bb15040aec2f502bb14440aec52f02bb1d2c0aec74d02bb29340aecef102bb33540aecc3902bb19540aeccdd02bb032c0aecdd702bb02240aec13f02bb05740b4ce2302d339540b4c47502d3))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae56b806b8abe01ae5a1806b802601ae36f806b8f8601ae003806b81a201ae568806b8a8201ae15b806b816a01ae0a5806b872e01ae07b806b95ae01ae568806b800e01ae068806b829601ae1cb806b816a01ae15b806b8a8201ae2b5806a81ef2b5407bc43f01ef0d3407bc04901ef08e407bc2e301ef1b8407bc2e501ef03dc07dc22101f7119c07dc5d701f7091407dc8f101f7144407dc52301f7097407dc04f01f7055407dcadb01f7114407dc3d101f70e1407dc09501f703f407dc52f01f7094428440f795aa03de17280f7887e03de05a80f7856e03de2a080f78dbe03de3e180f781ee03ee28880fb89e203ee32d80fb8bae03ee47880fb870a03ee1df80fb84ba03ee1e880f081ef2b5407bc43f01ef02d407bc2b701ef1f4407bc55d01ef025407bc3d101ef0acc07bcadb01ef013c07bc20f082d03c602784de81df348c077cd0d067101ae077806b844201ae3a5806b8e9a01ae2eb806b949a01ae27c806b88c601ae5d7806a81df004c077c6e301df1f0c077c8b501df0544544406b890201ae03588a681bf2e5c524407f919201fe08e833480272b5c009c01300ff11f403fc4d500ff164c03fc01300ff2b5c03fcacb00ff135403fc00700ff034403fcad100ff02d403fc2b700ff06a403fc53d00ff157c03fc55700ff1d2403fca6900ff206c03fc50700ff151c03fc21b00ff114403fc0f70c9901f6628807d99aa29d2034cad700d30e1c034c0d100d3047c034ca5100d30c9c364401395ae004e009806995aa01a65658069800e01a6568806981a201a60a580dc8093052c034403192c200c64b2864a802701fc009cacb00272b5c009c007002729b4009c03f00271324009c0f100270124009c081002725f4009c07d00272a64009cad10027004c018c2e9006300c406fc01301bf203c06fc2e901bf2b5c06fcad101bf150406fc07d01bf2a4c06fca9901bf001c06fcacb01bf01fc06fc4c901bf03c406fc04901bf020406fc97d01bf00fc06fc7bd01bf211c06fc32701bf0cb406fc40301bf1b1c06fc0df01df1224077c4ff01df0e5c077c75301df02cc077c24301df153c077c54101df02cc077c24301df03d4077c5d701df047c077c31501df14ac077c25b01df0d1c077c25f01df111429640df95ae037e25d80df873a036a018c7330063289c018c59700630d24018c4d90063036c018c43b00631114018c93d00632304018c403006321bc018c88b00632214018c72700632224018c28b00631714018c52f006302d4018c221141d004e003801395ae004e56580138092004e568801381be004e4238013962e004e096801394da004e4ad8013890e004e01880138d8e004a06fcad101bf001c06fcacb01bf01fc06fc4c901bf03c406fcad701bf012406fc08101bf25f406fc0df01df2b5c077c04901df2b44077c32701df0cb4077c6c701df03bc07dc99901f70e7c0a540ef95ae03be19680ef81de03ee1cb814a81df29b4077c95b01df2b44077c32701df2b5c077c32d01df1b1c077c04901df1b2400940df8e66037e43780df9062037e56580df944e037e26c80df95ae037e52880df8912037e24380df8986037e2a080df8992037e01f80df856e037e05a80df8062037e06180df87ce037e36380df8ea6037e22880df81f6037e12280df960a0752009cad700272b44009c5410027001c009c0f100270124009c0ef0027375c009cec500273954009cdeb0027139c009ce9500273a94009ccc100270a9c009cef100273534009ce330027175c009c11f002722bc009c83300273884009c2c7002501f6003807d959601f603f807d899201f6078807d95ae01f6024807d81de01f66eb807d9d8a01f6371807d92fa01f672a807d9bd601f601f807d8f7a01f6536807d89ce01f674a807d9d4a01f6660807d854e01f6778807d9a9a01f6719807d853601f6423807d908a01f6513807d898601f6517807d95a201f626c807d858e01f603e80df85d2037e34b80df8692037e06d80df970a037e71080df8876037e22280df9182037e36b80df95c2037e20080df967e037e31080df855e037e0f080df83c6037e00980df93aa037e08380de80fb01fc03ec0f100fb03bc03ec97d00fb0a6c03ecacb00fb001c03ec03f00fb132403ec04900fb211c03eca2700fb335403ec4d900fb3bc403ecdd700fb130c03ec12d00fb1ef403eca6d00fb01f4095cacb0257390c095ce4502571024095c40102570a440e940ef800e03be56b8342809303c4024cacb009301fc024cef100932b5c024c56b00931594024cb430093157c024c5570093162c024c84700932e1c024cad100931504024cacb0093001c024c03f00931324024c58b00932114024c6e3009328bc024ccd50093375c024cec500932b44024c7bd00931344024c40100933304024c2a700930b1c024c8210093211c024cb81009329b4024c4e700933a54024cea500933534024ce3300933434024c8390093345c024cac10093348c024cd2b00930124077ce5501df0ba4077c69701df03bc095ce210257135c09d404980fa01264cb80498de2012615680498832012630880498c6a012659f8049853e012605b804983f201260f0804983c6012602485a680fb3a9403ece9500fb395403ecec500fb162c03ec84500fb1b8c03eca2f00fb001c03ecb8100fb353403eccc100fb) (ReplayFast.packedGroup 6 0xb63d588c280270ae42b0401180120042003cad7000f004c003cad5000f00b4003c007007711fc07d401395a2004e0168013802600ee56b803b800e00ee15b803b816a00ee01d80578a1e015e0a580578442015a01dcad1007702d401dc2b7007700b401dc1a900772b5c01dc53d0077004c01dc0070077034401dc50f0077052c01dca690077141c01dc225007709fc01dc21b00771b3401dc2e900771b7c01dca6d0077063401dc9f5136900b6003802d807600b656a802d95ae00b61c3802d805a01ce0398075844201d639b80a680e72b44039cad700e700ec039cad500e7001c039c11f00e72b44039cad700e700ec039cad500e7004c039c00700e70e1c039c54100e700b4039c6df00e71454039c7e300e7088c039c22500e709fc039c4b500e71d44039c2e900e701cc03ac03b00eb2b5403ac47500eb38cc03ace2300eb2b4403ac02d00eb004c03ac6df00eb2b5c03ac38700eb150403ac51500eb088c03ac22500eb09fc03ac4b500eb001c03acb8100eb1f8c03ac7cb00eb025403ac43f00eb1d4403ac2e900eb0f2c03acd4d00eb343403accd500eb0c2c03ac51700eb08cc03accbf00eb0a9c03accdd00eb0fd403ac09300eb20e403acac100eb149403ac4c100eb03cc03ac3f300eb3b1403ac4e700eb3a5403acea500eb3bc403ac3d100eb01d403bc92b00ef27ec03bc13500ef39541a1407393220342035c22100d729b4035cad700d71504035c73700d72664035c3c100d713fc035c0b300d7090c035c83700d714bc035c09500d7185c035c4f700d7098c035c0d900d7256c035c8c700d723044a6406982a201a60cb80698dee01a6378860a807700ec034c01300d30424034c97d00d31b8c034ca6d00d32b5c034cad100d31504034c02d00d31b7c034c7c300d3001c034c34300d30344034c2b700d302d4034c14b00d303dc034c39700d32a64034ca9300d3015c034c22100d31d2c034c74d00d31cdc034ca2f00d30914034ca4d00d30f04034c4ff00d31754034c40300d3153c034c65707b5015e56b805781a2015e1cb80578dc6015e53680578dbe015e3e1805782a2015e2bd8057832e015e37b8057812a015e1ed805789fe015e13f805783ae015e25a80578996015e3a8805782f6015e2948810807700b401dc4e70077004c01dc6df00773a5401dc00700772e0401dcea500771f0c01dcad70077353401dce330077314401dc3430077034401dcb790077395401dcad10077150401dc2b700773b1401dc03b00af001c02bcad100af02d402bc2b700af2b5c02bc54100af034402bc02d00af004c02bc6df00af1f0c02bca6d00af1b8c02bc14b00af0e5c02bc05700d30884034c74b00d31d34034c73700d328bc034c24500d32934034c6f700d30f04034c4ff00d316dc034c26907b5015e56b8057800e015e06880578296015e1cb80579a46015e0098057805a015e56880578686015e575805780ae01a6536806981a201a636f80698f8601a656b8069870e01a608f80698e6e01a62bd80698d9201a64678069864e01a63a884b480af388402bcdd700af3b1402bce5500af314402bcb7900af139c02bcb8100af3a9402bc7c300af3bc402bcd4d00af343402bc9d700af15ec02bcc3b00af025402bcb5500af0f6c02bc88700af13fc02bc1d700af243402bcd1700af32fc02bcac100af34ac02bc31700af0dd408d403b95aa00ee1c3803b887e00ee08f803b80d200ee3f1803b9a1a00ee364803b8a2a00ee28f803b8e6e00ee65f803b858a00ee193803b818a00ee172803b818e00ee292803b8a4600ee32d803b8aa600ee14c803b896a00ee1e5803b80ea00ee405803b907200ee68b803b898200ee101803b854200ee103803b958200ee42c803b84a200ee167803b80e600ee48d803b820a0c5a016c013005b2b5c016c007005b15ac016c565005b2d0c016c06b005b2b44016c541005b03dc016cad5005b0e1c016c43f005b00ec016c221005b0adc016c0b5005b0124016c5d7005b03ec016c245005b0314016c2e5005b01dc016c25d005b013c016c02d00af129c02b40fb95a203ee0688ba880772b5c01dc56b0077004c01dc7c3007701ac01dcad10077159401dc6eb0077001c01dc541007703dc01dcad5007710fc01dc3870077157c01dc6df0077034401dc14b007702d401dc34d0077012401dc23900770b9401dc0fb0077144401dc4f10077148c01dc65b0077154c01dc5d70077091401dc8f100770e1401dc03b01fb094407ec3f315f903ee56b80fb802603ee2b580fb8aca03ee03580fb95a203ee2a080fb81ee03ee56a80fb968603ee1c380fb800e03ee02480fb869a03ee06880fb829603ee11c80fb8f8603ee2fc80fb800203ee37b80fb85ca03ee06280fb8aae03ee0ad80fb9bd603ee59080fb9d8a03ee3f380fb8d8a03ee66a80fb9a1a03ee18580fb887e03ee23a80fb9c4603ee72a80fb89ce03ee36f80fb9d2a03ee5c080fb9d4a03ee77880fb9a9a03ee71980fb8fa203ee44980fb8cb603ee15980fb843203ee53580fb8e8203ee33b80fb88da03ee34480fb92da03ee34e80fb8c5e03ee75e80fb9d5a03ee47580fb931a03ee72680fb9c7603ee52e80fb9bae03ee06e80fb946a03ee65f80fb958203ee15380fb907203ee66e809281ef1f0c07bc6e301ef162c07bc84501ef28bc07bc1511511)) (q (ReplayFast.packedGroup 6 0xae369802b949a00ae015802d84ce00b637b802d8f2e00b6149802d812a00b6048802d842600b6517802d8b9e20da015c39b09ed009e0038027802e009e56b8027890e009e24480278a02009e5688027843e009e5a180278d6e009e56580278dc6009e15480278502009e3cb80278526009e2a0802781a2009e0178027816a009e1d38027872e009e3a580278e9a009e3d48027945e009e013802b949a00ae2db802b88c601aa00ec017003b13fc0684003807a000e36f8003958e000e3e28003806e000e003800384e2000e0158003802e000e56b8003807a000e4cc8003800e000e5a180038102000e5688003843e000e2a08003870e000e54b800388de000e56380038dbe000e3e280038552000e001801d92fa007600e802d805a0116133804587560116059804589ee01160d580458486011604a8045876601163698045811a011634d804586fa0116297804594e2011652680458f5201163bf80458f1201162018045822201160fb80458a9a01162aa804594260116571804584c6011650184b0805b2b5c016cad1005b001c016c21f005b005c016cb43005b11bc016c2a9005b0a04016c525005b148c016c489005b13fc016c27f005b012c016c387005b2b44016c541005b087c016c057005b02d4016c3a7005b090c016c417005b026c016c1e5005b1144016c509005900de56a803794da00de371803792b200de30c803783de00de517803781f200de354823c805b29dc25b401d92fa007600b801d800e0076568801d8552007610f801d96860076140801d810200762a0801d870e0076292801d8a460076244801d89920076141801d83a2007600e802d908e00b613f802d880600b61d5802d816600b627b802d833e00b6121802d80de00b61db802d87761f6200ec4c9003b0e1c00eca2d003b130c00ec733003b2c3c00ec4d9003b29dc00ec2a1003b0dec00ec0c9003b0fbc0494003802e000e5a18003800e000e5688003843e000e2a08003870e000e54b80038dbe000e3e280038552000e24380038912000e4cc800389b6000e19180039082000e08a80039372000e4fa8003803a000e001802d95a200b6154866a80070974001c003005b0134016c6ef005b08e4016c613005b02cc34d402b802e00ae56b802b800e00ae5a1802b810200ae568802b843e00ae2a0802b870e00ae237802b8a4a00ae291802b855200ae243802b891200ae016802b829a00ae2df802b80ae00ae05a802b848600ae04d802b806e00ae003802b95a200ae10f802b802e00ae243802b891200ae5a1802b8b7e00ae2a0802b816a00ae121802b813600ae0a6802b870e00ae292802b80ea00ae11c802b80560d7201bc295006f0a7401bc047006f0c1c01bc0bb006f118c01bc451006f142401bcae1006f29dc01bc4b7006f211c01bc32d006f09fc01bc403006f0d7401bc37f006f0edc01bc3bb006f0d1c01bc037008900f6565803d80e600f6003803d95ae00f6568803d8a8200f610f803d802e00f65a1803d890e00f6244803d829a00f62df803d816a00f6144803d848600f603a803d847200f61ae803d8ea600f6037803d81ea00f601e8077802e01de2448077890e01de0038077829a01de03a8077847201de10f8077872e01de5a180778b7e01de1448077854601de02b80778a8201de094807788a201de0a18077938201de53b849880e7001c039cacb00e72b5c039cad100e71504039c21f00e7005c039cb4300e7121c039c48900e70534039c5bf00e702d4039c2a300e70a24039c24300e701d4039c23900e70e5c039c35d00e71d4c039c06f00e703d4039c02b007b120c01ec0a1012d00ae568802b816a00ae121802b81ea00ae037802b899200ae003802b874e00ae02b802b855200ae094802b876e00ae1d9802b877600ae228802b87d600ae4e0802b95c200ae53b802b80e600ae12e802b805600f601e877480e7030405e402f890e00be244802f81a200be178802f844e00be56a802f94da0332016c487005b1224016c14d005b0ac4016c4db005b0c8c016c2f7005b117c016c05b005b02ac016c0b1005b13fc016c02f005b268c1b4401795ae005e03b8017800e005e053801795aa005e371801795a2005e10f8017802e00b6517802d84ca2d8200bc017005b029c016cad5005b00b4039c6e300e729b4039c6df00e71f0c039c07700e72ce4039c6f700e70314039cb1b00e7211403940c5802e031605380c595aa031600380c595ae031656880c59672031636f80c594da03163e180c5832e031631380c580ee031644180c58736031610f80c5805a031606280c78de2031e13280c7873e052a062c017018b1b8c062c6f7018b001c062c2a9018b29b4062c6df018b1f0c062c077018b0e94062c60b018b243c062c27f018b09ac062c1a3018b286411e40738de201ca016c007005b01dc016cad7005b00b4062ca51018b0c9c062c32d01a5029e56b80a780ee029e00380a7870e029e4418ad0812721c4049cb6d10e900b6563802d805a024e56a80938c32024e0878016805b01dc016c007005b2b5c016c387005b220c568401780ee005e5658017962e005e003801795ae005e56880179106005e10f80179312005e1c38017802e00b6374802c80ef001c03bc56715ad01d602a87f280e705ec07f405789b20ad201dc707123100b6563802d81d6) (q (ReplayFast.packedGroup 6 0x2e36f800b8006002e417800b92ee002e56b800b8022002e005802d807e00b6264802d805a00f63a5803d8e9a00f6526803d95a200f6397803d90ee00f6581803d944e00f62c9803d864e00f613f803d856e00f608f803d91f600f6221803d95aa00f6536803d912a00f6371803d8c9200f65d5803d900e00f6517803d811600f6165803d8a5600f6395803d91aa0d1a016cad1005b002c016c011005b000c016c82f005b25dc016cad7005b00b401ec00b007b004401ec6df007b1f0c01ec003007b20bc01ec977007b2b5c01eca6d007b00f4022ca6d008b1b7c022cad7008b2c5c022c0d1008b0adc022403d8e5e00f6513803d8b2600f6193803d865a00f636380cc805b2b54016c02d007b1cbc01ec593023d00b656b802d962e047a005c0110017000c005c82f001725dc005cad70017002c016c74b005b1d34016ca4d005b2b44016c72f005b00f4016ccbf005b00b4023cc3b008f0044023c003008f20bc023c977008f002c023c74b008f1d34023ca4d008f3354023c333008f1cbc023cad1008f0cbc023c2a7008f2084023c839008f348c023cea5008f3b14023cef1008f139c023cdd7008f2df4023ce55008f168c023c2ed008f28cc023c037008f3884023c0470097343468b40479a56011e74a8046807b2b5401ec11f0b2500de56b8037960600de08f8037869a00de13f84b280172b44005c003001725dc005c037001720bc005c01100172114005c72f001732fc005c02d0017002c01ec317007b30ec01ec6df007b139c01ec03d00972b54025ca6d0097000c025cad50097168c025ce2100972b5c025ccbf00973144025cea500973bc4025ce5500973a540254037997e00de0168037801600de18b803798a200de61d8037802200de7528037800600de417803792ee00de026803795a200de56b8037908e00de421803781a200de36f80378f8600de15b803780d200de56b8037805a00de61d80378ff200de005803798a200de6eb803796fa00de08f8037806e01ae10f8b3c806f1f0c01bc847006f12d401bc03700d7388c035ce9500d732fc035c2a700d70cbc035c82100d7161c035c20500d73a94035cec500d737ac035cef100d7139c035cdd700d73954035cd4d00d72b04035c7e100d711b4035ccd500d7348c05f406995aa01a65368069808a01a625a8069940a01a2026c72f009b2b44026ccbf009b00f4026cad5009b3884026c003009b168c026ca6d009b2b5c026c6df009b3bc4026c4e7009b3954026ce9500970cbc025c7f90097161c025cd23009734ac025c2a700972084025c20500970344025cec500971f0c025cdd700972df4025c04700973534025c21f009703342c940479bd6011e6eb80479582011e3f0804786ea011e6ef804781de0092022c843008b1f0c022c999008b13fc022c267008b2934022c6f7008b17ac022c1ab008d00de36f803794da00de3a88037919e15ea005c0110017000c005c82f001725dc005c00b006f1c1c01bc845006f173c01bc72f006f00dc022c003008b1b7c022c7c3008b29b4022c099008b164c022c57b008b065c022c8c7008b1bbc026403795aa00de01e8ad08017000c005c0d100170044005c6df00171f0c005c82f001725dc005cad70017012c005c00b006f2b4401bcad7006f047c01bc21f1679002e008800b808a002e65f800b854e002e016800b9876002e197800b9042002e6eb800b96fa002e66a800b8666002e01b800b8de2002e001800b9356002e6a6800a806f2b4401bc003006f2b5c01bc847006f210c01bccbf006f00b401bcc3b006f335401bc333006f353401bc2a7006f0cbc01bc821006f375c01bcb7d006f047c01bc4b5006f00dc005404b95aa012e536804b8dc6012e4d5804b8742012e378804b8dee012e2f5804b95a2012e0d5804b856e012e023804b809601ae3978592809b26644da404b8006012e4d5804b8de2012e371804b908e012e01b84b4808f121c023c4ff008f1b1c023c0af008f0244023c23f008f13f431d404580060116417804592ee0116397804595a200f656b803d823e164a005ce2300173a54005cea500173b14005cdeb00173bc4005c4e70017375c005ce55001720e4005cac100171f84005c46d001500de50280378dbe00de3e18037905e00de5368037912a00de4d58037874200de4ef80378c2a00de37b80378bd600de4e380378c5606e2016c011005b1f0c016c003005b00b401bcad5006f1b8c01bc5a9006f211401bca2f13ad00b6568802d95ae00b608f802d95a200b6001802d905e00b64bb802d95ae00b62c9802d942a00b6397802d90e200b644d802d908e00b6421802d945e00b625a802d870e00b2017c1870bcd00b63e1802d8fc600b6506802d8dee07a2015c04f03e9009e66a802795ce009e2c280279a6e009e69c80278046009e32780278f0e1ffa00ecdeb003b314400ec15f1749005e3a480178a06005e42986c6800f14ec1084003802e000e001800788fa2b5a001c0070007005c001cad70007121c001c4890007000c00ec501003b2b4400ec21f003b2d0c00ec6b7003b2b2c00ec2a9003b0a0400ec541003b266400ec01d004f001c013c003004f005c013cad7004f2b44013c389004f13fc068401d95aa0076536801d8dc6007630a801d804e007600e802b84ce00ae1d5802b816600ae0d5802b8486) (ReplayFast.packedGroup 6 0x9e69180278402009e03d80279a1a009a012c00b004b2b2c012cad70065005e56880179d4a005e00180178b46005e00580179596005e10080179982005e778801795ae005e27380179caa005e54f80179d8a005e00b802598a200964c4802581a2009614c80259a9a009601980259c42009601b80258006009656b802580160096565802595a2009600b8025806600967108025931200966a68025998200966288025853200960688025953e009676280259d4a00962d1802594da009610080259de2009627380259caa009613580258186009666a8025819e009653a8025805a009603180258b52009661d8024806f00dc01ec5a9007b30ec01ec317007b018c012403786b62c5a012ce95004b375c012cddf004b3304012c2a7004b1674012c32f004b2084012c663004b10c4012c90d004b2b04012c7e1004b3144012c087004900ce0688033823e00ce01e80dc802f3b1400bca9f002f348c00bcad1002f3a9400bc6e3002f000c00bc5a3002f002c00bccc1002f0a9c00bcacb002f132400bc201002f20bc00bcdeb002f3bc400bcad7002f139c00bcdd7002f2df400bce55002f069c00bc01700673884019c033006f2b4401bc017006f388401bc00b006f2b2c01bc003006f2b5c01bca9f006f3b1401bcd23006f3a9401bc5a3006f29b401bccc1006f0a9c01bc201006f37ac01bcef1006f139c01bcdd7006f2df401bce55006f09ac01bccd5006f0b1c01bc821006f20e401bc989006f034401bc0c3006f353401bc0cf006f2b0401bc7e1006f00b401bc5a9006f30ec01bc333006f343401bc063006f2aec01bce95006f377c0804033874200ce526803384ca00ce53780338b5200ce66a8033858e00ce5a08033987600ce4108033907200ce2438033866600ce36380339d2a00ce1818033823200ce04f80339a5600ce3f080339a9a00ce55880339bbe00ce0128033822e26fa016cad1005b0894016c26b005b2254016cacb005b211c016c92d005b289c016c8b1005b02541ae40178006005e0d3801795ae005e54f801781ce005e417801792ee005e01680178016005e565801795ae005e1358016805b2934016c72f006d005e06880dc8017000c005cad70017002c00bc56b002f005c016c74b005b1d34016c2ed005b2b54016c43f005b2b44016c221005b2d0c016c2b7005b00b4019c049006703ec019c38700671504019c0b50067175c019c2e500671b84019c2e3006723c4019c3bf00670974019c3e301e100b600b802d95a200b6001802d801600b6110802d8e9600b63a6802d95ae00b62b5802d85da00b615b802d95aa00b621f802d949a00b62b3802d905e00b64bb802d8eda00b6023802d929e00b6454802d8e0e00b62ea802d955200b643b802d808200b607d802d8a8200b605a802d8bae00b6172802d91e22d1200bc033002f2b5400bc02d002f000c00bcad7002f002c00bc567002f15ac00bc8b5002f2d0c00bc03f002f00cc00bc02d002f2b5c00bc00b002f2b5400bcad1002f034400bc847002d00fe19d803f95a200fe1a6803f81a200fe01f804b84d6012e11c804b84fe214a01fc23d007f000407d403395ae00ce00580338ace00ce2b58033916a00ce3718033806600fe3e18150806708f4019cad70067002c019c56b0067159c019c6e3006722d4019c123151100b6001802d95ae00b6005802d8ad600b62b3802d916a00b60168033806600fe56a803f867600fe025803f806600fe56a803f95ae00fe568803f81a200fe752803f824e00fe135803f81ba00fe65f803e809708f4025c00101f5011e19d80478eda01164548a888067000c019cad70067002c019c567006715ac019c8b5006700b4019c33b00671bc4019cea500673534019cec500671b7c019c7c3006725dc019cdeb00673bc4019c4e70067375c019cb7d00673954019ca6d00672254019c6e3006701fc019c58b00672534019c23d00671bdc019cad10067348c019cc3b00673144019c5eb00671b94019ccd500671954019cb5500671ad4019c7f90067032c019c033008b0184022ca35008b0114023ce21008f06ec023ce95008f375c023c7e1008f37ac023ca35008f377c023cb9b008f03bc3fe4045919a1dba016cea5005b0114016cad7005b002c016c567005b15ac016c843005b1f0c016c02d008f054437b4045908e0116421804581a2011656a8045887e011656b8045801601162b58045968601163e1804595a201163758045869a011601f8045997e011644f804594ca011606e804585ca01160d18045844601160c18045815a01160e38045964a0116027804584ba01162a08246807f0a9c01fcad7007f002c01fc56b007f388c01fc567007f353401fcec5007f3bc401fc4e7007f375c01fcb7d007f395401fce95007f00fc022c2a7008b000c022cad7008b002c022c567008b15ac022c8b5008b3534022cec5008b2a24022ccd5008b2694022ccdd008b30ec022c0cb008b0ccc022c821008b20e4022cac1008900fe628803f80fa00fe14c803f904200fe41c803f958200fe3f0803f88da00fa022ce23008b375c022cb7d008b1f84022c46d008b3bc4022c4e7008b3954022ce95007f348c01fce23007f2b5401fcdeb007f375c01fcd0d007f06f401fcddf007f0d9c1d6403d8446017a016c7c30bf1002e56b800b814a002a008c7b51781)))) (q (q (ReplayFast.packedGroup 6 0x2b4204bc0c9012f2b3404bcacf012f000c04bcad3012f0ac404bc567012f01fc04bc777012f039404bc4ff012f09f404bc387012f2b4404bc14b012f150404bc0b5012f015c04bc09d012f1b4404bc243012f149404bc09b012f037c04bc4c1012f025c28440df870e037e56680df959e037e00180df95a6037e2b380df95a2037e0a580df8a82037e05a80df80ae037e04e80df83b2037e53b80df89a2025a064c0c901bf2b3c06fcac701bf1f6c06fcacd01bf000c06fcad501bf275c06fc22101b32b4c06cc56701b32b4406cc47701b30aa406cc54101b3052c06cc0e501b301fc5af40c9959e032656680c98006032656980c98ace032606c80c9864e032206ccacf01b32b3406cc00301b32b4c06cc56701b3036406fc4870191036656580d9959e036656680d98006036656980d98ace2942064cad301932b44064c21f0193052c06440a980da02a606c80a881132b3c044cac701131f6c044cad50113037c044c95901131864044400f801e1a92081ca6d116101be4b6806f931a01ba03dc08516cd01be527806f80f601ba080c3311561034e35380d38182034a07fc60d01ff22b42e140fd838226ea07dc2bd0fd503865a58a4881bb08ec06ec87101bb05f404f407f95a601fe114807f81c209da016cc39005b3354016c085005b2b1c016c02d00ff146c198400599aa001661c8005997e00161998005800a2b32019cdeb006730e4019c65500670cbc019c821006701fc019c67700672b04019c935006502862bf80a18142037207cc77d0e61026604c80f996960042043c133010d01862e58066803f348c00fcad1003f30e400fc085003f2b1c00fc063003f007c03040a79bd6029a040c0210103006c59a406f81e601be0378080806f11d401b40f7931a03de1b180f78d3a03de03880f7927203d652780f581e601aa042c655010b0214566406f9d7a01ba079cebd15d103c66f08b9080e33b1403840b18ef21a2a01bc6870d1500ce0198204802b15a4058400d802a0032016c02d006f335401bc35f006f24ec01bc037159903be1aa807e81d72b04075c82d00fd00de24b8037900200da074c31f01cf25dc073ca4d1289035e06b8ac681bf2b5406fca6d01bf22744cd402b80562b3203cca4d00f100466f58010813337ac04cc58501332efc04c40118022026206ec13d1491035e2dc8754805b00b4566407581ca01d2047cd23011b2b34046ccd501ad00160478005800a023206cca3f1445007e00f80d98f6a2c0206bc201099d034e23a859a81a33a5452740a198a202860b780a0819f00cc69540cd8c1a0f5a065c7db01971b7c3b740c995a603260a680c9856209da063c523018f14d417a409d8a460272062c4870a2d030e35389b2818311d44b140bf95a602fe0a6842c80271364009409788a2287a047ccbf011f30e4047cac7011f023c04b402b83fa00aa05ec57115f502ee162807281670ba4059c0950167233c1e3405180a202ce0b18afe816303a453d40ad840e1632055ca9f08a502a66f580a9958202a651a80a980da02a652e80a9944602a60118832814f043471340a195be15fa04fc18107ad02666eb82d8812f15cc323408b9176037a005c00b0117022c568409189821b6a042c085065d023655d808d92ce1d6a045cad30117087c40c402f82fa00ba043c87d010f21fc41b408590022dfa040c06b024100b614c802d900200b203bce9900ed01fe6eb87e080fb0d5c34f407b91d61a7a03bc8eb1d5d01ce2ce866280e33bc4329406f9de211ea035cef108b100e601c8ace80d3266455b405f8ab208f2027ca150389004e2a28012809b06f4567404b810a2b42024ca2b15a5011e0858102801b03840064041824a283201fc1ef158d00f62a282ba806f0d4c019c32f0b0d00b606b8a30804f11b4345400b95ae002e1a1800a804b2b44012c1a907a5006650284b88017002c00ccad70033127400cc00b00332b5c00ccacb0033042400ccad500332b4400cc34d00330adc00cc11f0033016c00cc0d1003310fc00cc3230033136c00cc4b30033260400cc1eb00330de400cc23900330b9400cc2df0033207c00cc25d003302a400cc071003313c447840178ab62c3a005c01700172b54005c00b00332b2c00ccad700332b4400cc0d10033052c06e40178016005e56580178992005e001801792ee005e56b8017912a005e00b801989aa006623e8598802f000c00bc895002f29b400bc00b002f2b2c00bcad1002f005c00cc025003300b400ccad10033005c00cc0250033388400ccdd700332df400cc00b0033330400cc2a70033000c00cc89500330cd400ccc3b00330cbc00cc821003320e400ccacb00332b5c00cc9890033353400ccac100331f8400cc46d00331fe400ccd230033168c00cc201003337ac00ccef10033395400cccd500330ccc00cc0630033377c00cc367003337cc00cc68b00330064013c6d7004f265c013c74b004f002c013c017004f2b2c013cad1004f000c013cad7004f2624013c895004f29b4013c977004f1734013cb2f004f252c013c6c5004f044c013c953004f255c013c44b004f0ba44da401998a2006600c80279c4e009e71e80279c9a009e4c680278d22009e013803388d600ce76286a0805b0bb4016c301005b1d34016c611005b0cec016c2db005b211c016c113005b0ba4016c8e90a6d) (q (ReplayFast.packedGroup 6 0x2b32017c00d005f0c8c017c74f1599008e56580238b761d72006cad1001b037c006cacf001b023c006c0d9001b00bc006c2ab001b121c006c489001b02fc006c27f001b0cb4006c379001b3354006cc39001b2664006c47d001b211c006c329001b12b4006c21f001b16fc006c14d001b028c006c04b001b32fc006c333001b375c006c655001b3434006c0bb001b0b14006c085001b20e4006c669001b3954006cea5001b37ac006c4e7001b3a54006c07f001b388c006cd23001b006c006c75f001b0034011c1370047008c02ec7b500bb272c02ec91d00bb2aec02eca3500bb13bc02eca5d00e90036047800d81be0036567800d958e00363ed800d81b2003636f800d805e0036155800d890e0036244800d817e003613f800d815e0036196800d86f20036006805d812a01764cc805d88fa0176423805d843e0176001805d92ee0176566805d80120176201805d80ba026e237809b8a22026e34d87ce80eb1edc07d405d958e01762dd809e80972b1c025c003009725dc025c1d10097072c025c5770097110c025c04b00bb07c402ec25d00bb100c02ec03b00bb06ac02ec2e700bb0ddc02ec6d300bb244c02ec31f1299012e566804b80ba012e004804b8932012e0e58562805f2b3c017c21f005f037c017c489005f023c017c6df005f012c017cacd005f2b1c017c487005f02fc017c075005f2854017ca39005f11f4017c009005f00bc04dc7330137024404dc5bf0137036404dcacf01371b7c04dc9990137015c04dc9f3013726e404dc5111569022e6f5808b86ea022e3db808a80af131402bc2a900af036402bcacf00af1b7c02bcac700af1f6c02bc99900af087c02bc0b500af015c04dc387013711bc04dc5410137090c04dc5110137026c058cb0501631d44058c1dd01630a84058c43901630ba4058c26301630b0c34d402f958e00be3ed802f800600be4bb802f905e00be2dd802f82f600be01780b18bce02c638280b190ee02c60bf80b1819a293203acacf00eb037c03ac47d00eb2b1c03ac00900eb023c03ac00300eb0aa403ac6df00eb087c03ac97700eb20bc03ac09300eb226c03ac86f00eb210c03aca2f00eb01d4058cac701631f6c058c5bb01630374058c18701631c1430d407580ea02c637b80b18a7202c645b80b18356269a00dc67700371f8400dc0210037006c058ca5f023101d60018075905e01d656780758a820392025c08f0097037c025c4890097121c025c47d0097087c025c003009720bc025c0d900972b3c025cac700971324025c29700971ccc025ca2d00972b34025ca4500970534025c5bf009701d4025c00900970a8c025c1d1009713fc025c3790097024c025c0af0097028c025cb0f009714ac025c37b0097012c058c53514ed023e06f808f88fa023e752808f8912023e243808f843e023e001808f92ee023e6f5808f89ce023e74a808f80fe023e711808f81b2023e61c808f8caa023e686808f8176023e162808f959e023e563808f9596023e660808f865e023e41c808f81c2023e423808f8652023e196808f895a023e13f808f9caa023e1bc808f959a023e66a808f81ae023e154808f8402023e199808f8886023e198808f8232023e077808f948a023e0a6808f8aee023e006808f8012023e051808f8316023e04a808f8806023e12e808f8a56023e512808f85ce023e6eb808f946a023e52e808f8162023e07b808f92c6023e55c808f88de023e3db808f876e023e3ba808f850e023e0c0808f9592023e04784ee81c32b1c070c21f01c32b2c070c4c901c3037c070c48901c3121c070c47d01c3000c070c97701c320bc070c0d901c32b3c070c73301c328b4070c0e102072b34081ca45020701d4081c009020713fc081c3790207226c081c72f0207099c081c00d0207210c081c53902070254081ca2f02071b5c081c37d0207150428c40fb806e03ee55c80fb818203da06ec00301bb25dc06ec82f01bb2b1c06eca3d01bb037407dc60d1499039600180e5958e039607f80e58a920396314806881c32b1c070c0d71599037e10f80df81b22cf203fc07f01bf159c56b407f95ae01fe567807f81c201fe06f807f815201fe563807f8c3201fe568807f8fb601fe06c807f855601fe2bd807f844201fe371807f945e01fe216807f80fe039607280fb89fe03ee2a0836481c32b1c070c00301c3211c070c3290b51037e56580df81be03865b58acc81bf2b2c06fc4c901bf2b3c06fca6d01bf000c06fc89501bf2b1c06fc95901bf186406fc82f01bf25dc06fc73301bf12dc06fc4b501bf036c06fc99901bf121c06fc48901bf0ba406fc14d01bf0c6406fc95b01bf0f6406fc0fb01bf0a4c06fc7c501bf137456640d995ae036656880d9843e036656680d981be036604480d881bf159c06fcac701bf2b3c06fcad501bf186406fc00301bf2b2c06fc95901bf225406fc97701bf2abc06fc103144d035e14980d78f8a158a068c0d101e5007e628801f99aa007e61c801f997e007e199801f9596007e566801f803e2b3a064cacf0193038405040a9958e02a64ac80d68117029c045cab901170084045c01b011502666eb809881433144050cd0d01432b3c050cc39014302845634031957200c601880a6813b2b04054400380062b5a04bc4c90e65000e5678003812e000e566800380060276569809d843e) (ReplayFast.packedGroup 6 0x1e0068006802b039c00ac8a900f1001e6a680078646001e566800789b6001e25b8007959a001e15b8007958e001e02d80079596001e36f80078f8a001e2658007800e00560118436800f2b5c003cacd000f1bbc003c003000f001c00ac2b7002b0c8c00ac159002b0054021c4870087023c021ce55008711f4021c9990087016c021c4db00872b2c021c4cb00871314021c739008726ec021c2d500871444021c2e9008706ac021c87b00871b4c021c04300a71c1c029c31f0159010e566804395ae010e0038043898a010e0018043856e010e26580439596010e36f8043958e010e4068043863e02b200ac3230e9d004e009801595ae005624e8acc802702f4009c00d00272b4c009c09b00272b44009c00d00272b4c009c013002b375c00acacd002b024400ac0bd002b038c00ace23002b2a6400acd4d002b0054021c7a700872b34021c4db0087016c021c26d00870adc021c1eb00870db4021ca0b00872b1c021c61300872b2c021c6df00871f6c021c61f00871df4021c199008725a4021c72d00871cc40294015801a005656980158026005656580158dbe00565638015812200562658015901a005604a8015802600561368015959a005602d8015856e005605e8015812200562658015801a005656980158bca0056214801586da00565638015959600563ed80159092005602180158dbe005640680159bae0056309801581c6005671180159532005654980159a9a0056001801580a600562798015802a017e4b4805f9352017e494805f925a017e398805f80ca017e02f809f837e027e3a585c081372b5404dc0e3159902560018095958e02564ca8095932e02563788095945e025618f80ec80a72b2c029cc3900a732fc029c32f00a73354029c33300a70134029cd0d00a71954029c82100a701cc029c43100a720e4029cac100a71f84029cd2300a72b5c029cacd00a70294029cea500a704bc029c13900a7242c029c4cb00a7139c029ce9500a70c8c029c15900a72b1c029c7db00a70dcc029c73900a726ec029c51100a70ba4029c09b00a7244c029ce5500a71cf4029c06100a73144029c0051491004e56880138122004e2658013959a004e56580138dbe004e56380138fb6004e15b80138026014e0118816802702f4009cad700272b34009c6ef00270034009cad300270294009c00700270adc009c05b00270244009c4c50027132c009c0e30027136c009c32300270564009cacb00271b7c009cd4d00272b1c009c7db0027000c009c01300a71e9c029c70500a712cc029c70700a7282c029c2d500a700e4029c31f00a7121c029c9bb00a706ac029c51100a7023c029c2e900a721ec029ce5500a7375c0564013801a004e6a680139872004e32a8013997e004e19780139042004e68680139072004e5608013905a004e05e801395ae004e5668013958e004e6eb80138fc2004e56580138122004e05280139d4a004e66a80138666004e3ed80139a46004e02680138026014e05880539596014e36f8053958e014e04880538996014e4068053801a014e56980538006014e04f8053801a014e05e805395ae014e5668053958e014e04880539596014e3ed80538dde014e5698053800e014e15b8053898a014e265805381c6014e26d80538e72014e4dd80538a22014e1c38053812a014e2378053839a014e11080538b82014e02980b38cf202ce05983fc8163314405140ad9a1a02b661c80ad997e02b666a80ad866602b619780ad959602b602680ad987202b632a80ad904202b641680ad907202b656080ad817202b656b80ad959a02b605280ad9d4a02b627380ad9c4602b674a80ad89b602b61b980ad971e02b603380ad8f6e02b61c380ad80a602b643480ad879a02b642f8b9e81470014064409f932a027e59686f081370e3404dc0c5011d004e05e801395a6004e566801381c6004e711801395ae004e27380139d2a004e191801386e6004e03080139caa004e1c68013885e004e009809b812a026e4cc86f2812b2b5c04ac541012b1bbc04ac4c5012b132c04acacd012b136c04ac739012b26ec04ac511012b268404ac2e9012b088404ac3cd012b170404ac2bf00a5024605e8091959a024626d8091864612da047c38d064101fe74a807f8f6601fa030c0f100c32974030c5cb00c30184040c037010303040404075868201d2043c593010f12dc043c32d09fd01d634e80758b3601d2040c96d0103263403fc69d00eb293c03ac07100eb03cc03ac06b00df0484037c0bd0599019e52e80679572019e01b8067818201ba02ec0c715ad015e56a80579c46015e55c80d28097021c2a7400b80162b32010cab90043019c010c021015900be55c802f81020182005c00b15ad0036006802f8ace2b5a00acacf002b2b1c00ac613002b0ff400ac0f90a5d003656b800d805e0036244800d890e0036006801595a200560a6801580ba00565688015843e00560178015891200562438015959a0056491801580960056006801589b6005602d80158646005625b801581b200565638015959600564208015959e00563ed80158dbe00561558015902e00560118015829a00563ea80159332005645180158356005636980158122005600a80578006015e02b807587be01d64cf80758f5a01d63838075934a03a202ec2f91599012e006804b893a))) (q (ReplayFast.packedGroup 6 0x2602680098ebe002604580098f6e002603680098182002601b8009803200261a08009931a002603f87fe80032b2c000cad300032b1c000cad700030004004c619001302a4004ca6d00131b8c004ca2f019500060008ad0800b2b1c002c0a50011000665f8001800e00066a680019872000632a8001865e0006410800180e6000656980019bae0006218800180020016628800580660016001800589ce001674a80059c46001666a8005866600165668005958e001656580059bd600166868005907200160168005958200161ba8005813a001651a80058f6e001601b8005800a003e09b800f825e003e136800f8272003e309800f8ae6003e250800f9216003e691800f8042003e008800f8182003e353800f80ea003e752800f88fa0142002c001000b001c002cdeb000b375c002cd4d000b30e4002c655000b32fc002c32f000b2084002cd0d000b20e4002cac1000b28d4002ce23000b3354002c333000b2b2c002cc51000b00b4002c09d000b01cc002c431000b00cc002c375000b1edc002c037000b139c002ce95000b2b34002cd23000b0014007c08b001f007c007c0c9001f0304007c935001f193c007c6a7001f004c007c0151d4900060118001959a000600a800195a600066eb800189ce000674a80019596000636f80019872000665f800199aa00061998001959a00066a68001958e00063ed80019d4a00060048001801e00060008039871e00e61938039808600e63f18039896a00e60208039899600e603c803982f600e63a58039932e00e2028c90500a314fc028ca2100a32c8c028c22100a30de43e54015944200560128014804730e4011ccbf00473354011c333004711f4011cea50047121c011cdd70047139c011ce9500473534007c007001f37ac007cc39001f1954007ccbf001f0cbc007c821001f3434007c839001f2b04007ca35001f03ac007ce23001f2b2c007cd23001f0134007c75f001f01b4007c7b7001f022c007c037001f0304007c341001f1a74007c071001f01bc007c06b001f03cc007ca4f001f2634007ce55001f0ca4007401f9872007e65f801f819e007e6eb801f89ce007e74a801f9596007e711801f99aa007e199801f959a007e6a6801f800e007e686801f8116007e04c801f8182007e353801f8026007e0528ea4802b09fc37c40138682004e03a80138d3a004e204801380e2004e4e5801380de004e02b80f4800f001c009c00d15a5001e0098007958e001e00380158c260056001801595aa0056480801592b2005644a84fa80272b5c009c013002b1274566401395a2004e566801395ae004e009801585fa00564c08015856e005601280588027004c00acad7002b007c00ac003002b001c00ac023002b159c00acacb002b00fc00acac7002b001c00acacd002b002400acad7002b007c00acacb002b159400ac003002b008c00ac013002900fe085803f824e2a2200fcad7003f007c01fc49d1599007e006801f95a2007e001801f95ae007e566801f89b6007e00f803f959600fe36f803f800e00fe563803f804600fe309803f84da00fe3e2803f864600fe01f8051839a01460298051856e014602d805180be014613280518e0e01464068051899a01462dc8051940a01464b88051885201461eb8051957e014627f805184ba0146057805080bf001c02fcacb00bf2b1c02fc00300bf008c02fc01f00bf2b3402fcad700bf029402fc00900bf004c02fca8900bf049c00a4053958e014e30980538026014e00180538d26014e1eb80538b72014e5448053824e03a201fc003007f007c01fc007007f2b2c01fcac7007f008c01fc613007f004c01fc03f00a7251c029c8431511007e565801f959a007e001801f958e007e003801f8046007e56b801f8646007e0ac801f803e014e37c8008804722b4032401f958e007e009801f95ae007e011801f925e007e01d801e80472b1c011c0070047184c011c01300472b5c011c03f003f2a2400fc001011d001e003801f95ae007e24e8acc8033297400ccab90101001e5658007800e006656a801982122b32003cacb000f001c00cc1091599001e56880079c46001e61c80078caa001e65f8007865e001e410800780e6001e56b8007800e00662b380199a9a00666eb8019886200662738019959a006626d801999aa006656580198dbe00662b280199caa00665a18019958e00663e28019864600661b980199d2a006602d8019856e0066029801987aa006600c801f902e007e752801f8046007e377801f803e017e001805f8e0a017e383805f863e017e4bc805f9742017e021805f932a03f200fcc51003f348c00fc839003f007c02fcac100bf02e402fc06100bf34340514053959a014e56b8053800e014e2b3805389b6014e56580538dbe014e5a18053958e014e00980538646014e21280538e9a014e029805f8de2017e00c880c80a72b5c029c00700a72b1c029c7c500a72b34029c2b700a7016c029c4db00a72d0c029cacb00a70c8c029c01900a72b5c029c56700a7004c029c4db00a72b2c029c6df00a72b1c029c80d00a705ec029c18900a71bbc029c9bb00a72024029c3df04c500565638015802a000a021c7070087000c021cac7008728bc021c9a50ded001e5658007800e010e56a804382122b32003cacb000f001c021c1091599001e56880079bae) (q (ReplayFast.packedGroup 6 0x46074801182ae00463788011945e00461358011834a00462fd80118d8a0046342801190de00460fb8011809e0046116801184fe0046012848c80130284004c01d0013030c004c07d001301c4004c06f001301ac004c0f300133a5403b400595ae0016006800595a20016686800595a60016566800589ce001674a8005958e00163e280059a9a00160008005899200160038005800600164bb8005905e00160088005824600161338005915a0016306800580ca00163a68005856600160028009810e002600480138e5e004e049801381ba004e4238013962e004e034801389fe004e0d88013806a004e5298016802330e4008ccd500233434008c00100230044009ccc100270ccc009cd2300270234009c0150027001c009cd4d002730e4009ccd5002701ec009c085002720e4009cac100270004009cacd00270804009c1010027000c009c8950027388c009c06d002722a4009c0eb00272b4c009c4c9002725dc009c82f00272b1c009c7df00270014009c01b00272b4c009cacd00270014009c2b70027000c009c8950027388c009ce9500272b1c009c7c500273534009c00100271324009c007002725dc009c82f00272854009c0970027284c009cb410027021c009c719002715dc009c4430027211c009c225002702bc009ce550027062c009c4030027009c009c96d0027004c00fc963003f029c00fc541003f23cc00fc9a7003f292400fc243003f126c00fcd39003f2b2400fc77f09c1006e437801b9136006e29c801b927a006e517801b884a006e0d28722802b353400acc39002b335400ac07b002b021400acd0d002b20e400acac1002b001c00acdeb002b000400acacd002b080400ac011002b330400ac333002b040400ac415002b348c00ac08d002b03ac00acad3002b139c00ace95002b2b1c00ac4c9002b000c00ac977002b20bc00ac7df002b001400acea5002b002400ac86f002b226c00ac539002b211c00acb17002b1bc400acdd7002b09ac00ac2af002b0bbc00ac487002b1edc00ace23002b06ec00ac037002b00bc00ac0c1002b0d0400ac69d002b01c400ac06f002b01ac00ac0f3002b293c00ac98d002b1a9472a401389ce004e74a80138002004e26480138006004e4bb8013905e004e3ef8013800a004e75280138d3a004e038801380de004e035801381e6004e5278013931a004e72a80138e32004e49f872e80232b4c008cacd00232b1c008c7c500230004008c4c90023001c008c003002325dc008c82f00231b7c008c7df00230014008c0110027048c009c267002722b4009c60d00270194009c0ff00271d34009c0410027021c009c61f002702dc009ca6b00272854009c72f00270adc009c09300270374009c84700272c5c009c06900271bbc009c12d002706ac009cb3b0027273c009c04b048100460008011959a0046264801195a600460028011958e00463e28011800600464bb8011905e004600880139152004e03c80138dee004e3a58013932e004e2428013807e004e2e080138356004e49e8013857e004e3978013810e004e11283aa80230004008cacd00231324008c7df00233a94008cad300230014008cd0d002330e4008ccd500230214008cd2300231d7c008cd4d002301ec008c83900232b04008c007002303ac008c4e700233a54008cac700231f14008c003002325dc008c82f002337ac008c2b700230024008c86f0023024c008c89b00231084008c53900232c5c008c6f100232a24008ca2f00231bdc008cdd700230abc008c48500231b3c008c4870023250c008c92d002328d4008ce23002306ac008ce5500231d14008c02b00232b24008ca2300231edc008c54100231694008c06700231b1c008ca53106500265668009856e00260008009899200263ef80099d4a002661c800999aa002604280099a4600263af800980f6002641c800995820026003800981d60026001800992ee00266f58009958e002650a8009812e002650980099422002604380098e3200262218009908e00265578009872200261128009815e002672a80098b5200264ae800992aa002602e80099bae002671180098726002651a8009944600263db80098a8200263a98009807a0026033800984860026292800992122892000c00d00032b4c000c00300032b1c000c00100130024008c0ab15ad002656b80099c4600260008009817a00265658009959a00265698009958e002600180098dbe00260078009908600264228009951200265178009915a0026076800995a200260048011959a004626a80118352004629f80119686004605e801195a6004656380118fb600460018011908e00464218011908a004651780119512004638080118c1a004607f801187aa00460148011816e004602a801194c20046534801184820046283801185c20352004c007001337ac004c0010013375c004cd4d001330e4004c655001332fc004c32f00132434004cac100132b2c004c821001301cc004c43100133354004c3330013006c004c4e700131594004ce5500133a94004400f8aca003e05e800f95a6003e001800f92ee003e563800f9742003e19d800f801e004645480118dee00460418048801f1594007c0bd001f2b4c007c003001f25dc007cac7001f2e84007c33b001f00ec02240099bd6002651a80099a46002674a80099a1a) (ReplayFast.packedGroup 5 0xacf0003002c000cad700030004001c00d15a5000600180018002001656a8005958e001644a800592b200164bb8005900a00165578005958e0016000800595aa0016001800592b2001644a80058fea0016002800780020222002cacb000b036c513400195ae0006568800189ce000661c800199aa0006042800180f600060008005959a00160018005958e00160028007817a001e003800992ee00262b2800986de002671180099bae00262b3800995a600263e280099caa00266a68009968600262648009905e00266f580099a1a002641c800981d600265608009946a0026004800f8246003e456800f8c1a003e032800f81fe003e3a6800f8676003e20c800f8b32003e691800f8566003e2fd800f908e003e50a800f89aa003e3af800f8106003e06e800f8126003e377800f8a4e003e564800f9446003e3db800f9d2a003e752800f8032003e3ff800f91ee003e0d889e08013001c004cdeb00132b1c004c003001325dc004c005001302f4004c5650013375c004c56700133534004cc3900133354004c07b00130214004cd0d001320e4004cac1001328d4004c0eb0013139c004c00100132b34004c20100130dbc004ce2300133954004c55f0013155c004c4c90013348c004c75f00130274004c009001f211c007c843001f2114007c259001f2a24007cea5001f3304007c333001f0234007c063001f1edc007c037001f00c4007c0c1001f2634007c363001f1a74007c071001f01bc007c06b001f03cc007ce95149d00260018009958e00260028009817a0026003800992ee00262b2800986de002671180099bae002661c800999aa002603d8009810a00266868009907200262b380099a9a002669180098ebe002604e80099bd600265608009946a0026075800989ce00260008009959a002610080099caa00262af80098aae00260078009998200261998009811a002603180098f6e002601b8009806200260608009931a00261b180098012004600280118abe00462b380119a9a00462ab8011800e00460018011958e004605e801192ee00462b2801186de004671180119872004666a8011810a00460008011959a00461008011801e004666080118666004603180119bd600466eb80118f6e004601880118182004672a8011931a00461b18011928e00464aa801192ba00465d0801191520046273801195a600463e280118992004641780118022004e0008013959a004e2648013800e004e001801392ee004e417801384ca004e0238013809e004e1938013802600567528015829e00560a08a6880271a74009c071002701bc009c0d100d5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404a008009000004040000400000000000810008020000010040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404a008009000004040000400000000000810008020000010040080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404a008009000004040000400000000000810008020000010040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 52, 77, 87, 100, 107, 154, 174, 182, 204, 207, 219, 229, 231, 234, 242] 0x404a008009000004040000400000000000810008020000010040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
