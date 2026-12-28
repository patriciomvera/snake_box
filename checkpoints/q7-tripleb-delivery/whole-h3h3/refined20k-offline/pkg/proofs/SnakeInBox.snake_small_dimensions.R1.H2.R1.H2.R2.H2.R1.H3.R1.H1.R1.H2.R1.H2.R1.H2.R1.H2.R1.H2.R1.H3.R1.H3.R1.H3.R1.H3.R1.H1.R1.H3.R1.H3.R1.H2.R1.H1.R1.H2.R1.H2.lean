import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d432835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1722a452889) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1181c7)) (.fork (leaf 0xe21b435865) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1962ac45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x102a03) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1622bc5582f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233464851)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1101a1) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a22c448889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16a2944a835) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba15429845) (leaf 0x6a054)) (.fork (leaf 0x15a2ac5282d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844f899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xda1ac32863)) (.fork (leaf 0x16a2cc52895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xf61b43582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2023c4768d1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646a859)) (.fork (leaf 0x18624c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e4748d9)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1aa25449815) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f460881)) (.fork (leaf 0x15e2b45588b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3584f) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x19631c61883)) (.fork (leaf 0xf21a432829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744681d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23646b859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a625c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62744d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1021e434859) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2944682d) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61d439833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d452835) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca33462845)) (.fork (leaf 0xf61ac2582b) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2844f88f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c698cb)) (.fork (leaf 0x11e23445883) (leaf 0x130830))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc54831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfa1d439865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10f195) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1ba36c668cb)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca19422825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc7e881)) (.fork (leaf 0x1d22e454889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d232463889)) (.fork (leaf 0x1da1b435865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x10813f) (leaf 0x1e638c59873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19a2744688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xea1942a845)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d21a433849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23646b899)) (.fork (leaf 0x1021f43d85d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1e234466851)) (.fork (leaf 0x1e61dc39833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce394718c3)) (.fork (leaf 0x16625449883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1722dc53897) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2c45688d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1da374688cd)) (.fork (leaf 0x1021c434851) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x11018f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x2023e440879)) (.fork (leaf 0x17a2e45a895) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca334648c5)) (.fork (leaf 0xf61bc3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1101d9)) (.fork (leaf 0x19224444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16e2bc548a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da39452865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13683c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ba354668c5)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de39c63867)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1dc39837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7)) (.fork (leaf 0x1762bc558a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1b23542c855)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c634c61883)) (.fork (leaf 0xde1b435863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2744a81d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23646a859)) (.fork (leaf 0x12622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca29451825) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ea39471865)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219c32829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be35c4b857)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61d439863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227448821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1121df)) (.fork (leaf 0x16224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d452835) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63dc79873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f636c698cb)) (.fork (leaf 0x15623c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc48831) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea35469855)) (.fork (leaf 0xea1cc32835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15229c52889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e27c4c897) (leaf 0x13783e))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1be36c6b8d3)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca1d436865) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc778df)) (.fork (leaf 0x1722c454889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b435865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1f63cc59873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19a2444688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2d459893) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045f8a1)) (.fork (leaf 0xf21a433829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a899)) (.fork (leaf 0x10a17b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2c45782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234466851)) (.fork (leaf 0x1e61dc39863) (leaf 0x12689c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15629451883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023846f8a1)) (.fork (leaf 0x12e25449883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x73066)) (.fork (leaf 0x1da2b45582d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3346588d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e27c4780f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10615d) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2d459835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x13224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578ad) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1aa2744c895) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1422644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5)) (.fork (leaf 0x1762b45588b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a432849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e23bc738af)) (.fork (leaf 0x17a2744a88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe618c29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a2644a893) (leaf 0x13583a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xf21a433865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23a473869)) (.fork (leaf 0x1762744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e42c839) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11620c05803)) (.fork (leaf 0x17a2b44682d) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc31853) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844e891) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x10d1df)) (.fork (leaf 0x1a224447889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15623445883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c457831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e2644b893) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1ba36c6a8d3)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee39c71867)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc70881)) (.fork (leaf 0x15e2b4558a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b43282d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xde19c27847)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a631461883)) (.fork (leaf 0x1d21c434865) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235c64859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1e61ec39863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ce39471863)) (.fork (leaf 0x13625c49883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1da394568a5)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021e43b839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2b45288d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3746688d)) (.fork (leaf 0xf61dc3a873) (leaf 0x12581a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844f821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11718f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2e45a835) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4d897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3746d89b)) (.fork (leaf 0x19226444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1a433827) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x4e01c)) (.fork (leaf 0x1762bc5582b) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1ac2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15e2444788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac3184b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235464859)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1722dc5a8b3)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21a433849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e23a472869)) (.fork (leaf 0x17627c4d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1f61ec3986b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5588f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61dc39853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844e821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1181df)) (.fork (leaf 0x16228448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10aa13) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2d44a835) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13e26c4b81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f636c6589b)) (.fork (leaf 0x15626c45883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b454831) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ba3646a895)) (.fork (leaf 0xea1cc2a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22a453889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1d239c728e3)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1ca1a432825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1d432835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d22a452889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19231c62889)) (.fork (leaf 0xe21b43582d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x118a2f)) (.fork (leaf 0xf21a433849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239464869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x104a07) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x19222424809)) (.fork (leaf 0x1622bc4782f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc31833) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14e29451883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023846f8d1)) (.fork (leaf 0x340580a012223846010) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2d452835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce19c23827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2744d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x72064)) (.fork (leaf 0x17a2b45582d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19a32c6288d)) (.fork (leaf 0xde19c2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3546685d)) (.fork (leaf 0x13e23c4580f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10315d) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca334628c3)) (.fork (leaf 0xf61bc35863) (leaf 0x120810))) (.fork (.fork (leaf 0x102139) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b23544c859)) (.fork (leaf 0x18628c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f1a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3a472865)) (.fork (leaf 0x16a2744c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc33857) (leaf 0x12a824))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023c460881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc3582f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb215c2a853)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21e434865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3345686d)) (.fork (leaf 0x17a2844e81d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1de39c578a7)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a433865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be35c63897)) (.fork (leaf 0x1021e434839) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f45688d) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744c821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x16224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d44a835) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae324638c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4781f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13623445883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee19c1b827)) (.fork (leaf 0x1822c457891) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x10f1d3)) (.fork (leaf 0xfa1d439855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2644b893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de39c71867)) (.fork (leaf 0x111197) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1d432835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc78881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e634c59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44688b) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xbe15c27847)) (.fork (leaf 0x1762d459893) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21a433829) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422744d895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b859)) (.fork (leaf 0x1021f43d83d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc31833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c62ac51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a625449883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae34c63897)) (.fork (leaf 0x106a0b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2c45682d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3346288d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227c48821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x11318f) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61bc3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15226444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635c69853)) (.fork (leaf 0xf21d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa2744a815) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1da394668c5)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd219c23827) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c63867)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xee1cc33857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x87)) (.fork (leaf 0x1762bc5588b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844f89d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x10f18d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf61bc3686b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x114a27)) (.fork (leaf 0x17a2744681d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12789e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ca38c62865)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x17e2ec578ab)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a433865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4d893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc558a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61d439853) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1822844e821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1141df)) (.fork (leaf 0x1a224446889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ae31c61847)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1be27c4d897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1b634c6589b)) (.fork (leaf 0x19623c45883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c457831) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ea1d439865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1722a453889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1f63cc6d8d3)) (leaf 0x1f62f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda19422825) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c63867)) (.fork (leaf 0x16e27c4b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3544a855)) (.fork (leaf 0xea1942a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22c454889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac3282d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10413f) (leaf 0x1e638c69873)) (.fork (leaf 0x1be27c4781f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15a2744688b) (leaf 0x131832))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x20230440841)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d21e434867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43d875) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0x1e61dc39853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16629451883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e639c728e3)) (.fork (leaf 0x13625449883) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0xee19c2b837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x79072)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba344668c5)) (.fork (leaf 0x108a0f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10815d) (leaf 0x2023c440871)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3182b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10e1d9)) (.fork (leaf 0x15224444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56891) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da39462865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x115623444))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1f63cc5d8b3)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc39857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615429843) (leaf 0x85)) (.fork (leaf 0x1762b45582b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4e899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2744680d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762dc59833) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21a432829) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13a2544681d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043c871) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd212422809) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1622bc568ab)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219c32849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62744d81b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12620c09803)) (.fork (leaf 0x1da2f45682d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1cc31833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1101df)) (.fork (leaf 0x14224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2d452895) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1be2844f81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be36c6589b)) (.fork (leaf 0x19623445883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c457891) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea35469895)) (.fork (leaf 0xea1cc32855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc53827) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39857) (leaf 0xeadce252))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc568ab) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1c631461883)) (.fork (leaf 0xf21a432849) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3946686d)) (.fork (leaf 0x1422744a81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b899)) (.fork (leaf 0x1021fc3d877) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x10e1d1)) (.fork (leaf 0xf61cc29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e6394718c3)) (.fork (leaf 0x16625c49883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43a859) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb215422815) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b45282d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61d439853) (leaf 0x12589a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12223c46889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d452895) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1aa33462845)) (.fork (leaf 0xd618c2582b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1be2844f897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1922a444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xea1941a825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439835) (leaf 0x128820))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1ee39c6b8c7)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce19c31827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3646b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x4f01e)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da344668cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd219c32863)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca324628c3)) (.fork (leaf 0xf61b43584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23646a899)) (.fork (leaf 0x14624c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b635469853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114621440))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x17a2ec5a8b3)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21a433829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c4578ab) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61dc39833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023846f8dd)) (.fork (leaf 0x1a228448889) (leaf 0x134838))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ea2f45a835) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1131c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19626c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x720dc1a833)) (.fork (leaf 0x1622b448831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d439835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1622a452889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd56087811104ad0d4e26e8351863a0c6c127434f86320c5c127434d9f823f42158c2b11c410d2e1588e1e86770ac470e43398562386a146c28d1a790cde1468d3a864b0a3469c4323851a34da190c28d1a690a461488d2e863f0a4469642fd852234aa177c2911a510bb61488d26852f0a5c68842eb852e343a174c2971a190b9e14b8d0a85cb0a5c68442dd8016340216dc2ab19510b661558ca685af0aac65242d58556328a169c299190d0a8e1518c7685a30a8c63a42a5854a31a2156c2a518cd0a5662c82ad052a312a167c2ad188d02a658c80a8809f2c6402742cd892a0b1c17842cb8d4e1aa459942c5964621a451789f2857b21a45178896816302c412742b584c6177c46e85d2856738cc1648e34856338540008e16854f1f7c3f087e30fca096c46188c716650a76042807c853731fc6408092852f34141348d068523348c37b8d24851f344c5b68d14851b34c413f8d32828333c46778cc316ca3312078ccd901e1002e0058ceb19b20a2c00582a9055633ac0a08c99195232ec00582ab053233ac0a08ced19a2334c6618cc5196e329c1588c96851732b45b18cae828333646478b5b1921002e1598141055632ac1548c9d054e32341518c7d051e0a34148829705360a2c0058fcf1f9a3032005c00b18350a2e1458c2885370a6c6194297852e3102148c29118a10a361468c60851f0a74637414185560aa414c82a3054a32fc6608caf1952326464d8c91191231dc63482b5052a0a3c6248c4b188a30e40a08c36856b316462a867885670aac154829919aa335c6618cc5055e32ec6548c9b0563321c63f8b5319010abe6628cc3195a2d8465742ad855a30d41308c36855b0a3c61c42ab993e09e465042a985320a9c645429985520aac14c8295051e316c62e8c551892312c6228c39027e30da155c2a518d50aa61518c78854f0a9c152829d18d90a9e1518c7a854b318c0018c64854731c41318c72853b0a3414c8c5e851b0a441468c4e85230a5c1488c3e852f0a6c14b8c3085370a6c14e8fcd1f96302a14ec00b18310a6e1458c2685330a3414a8c4c851b0a441468c3c85230a5c1488c2e852f0a5c14c8fcb1f92302214cc00b182d0a5e1458c24852b0a341478c3a851b0a441468c2c85230a4414a8fc91f8e301a14ac00b18290a461458c22851f0a34615828f05223f147e18c028523002c608428f8516307a146c28d051e3f1c7e28c04851f002c609428d98420a2e58c8c1c80172c54607400980122eb4005428980122eac005428780122ea4005428580122e9c005428180122e74005400780122e1c0054005800a2d0c003427f800a2d040034279800a2cfc0034003800a2cf4003400180022cec001426980022ce4001426380022cdc001426180022cd4001425b96362c5c597425796322c545964251962e2c6c595424f962a2c64594424d80162c4c004424180162c44004423d80162c3c004423b80162c34004423980162c2c004423780162c2400442359606002a118cafb001508be56f800a845b2b74005422b95b6002a114ca650015089e531800a844b271400542239386002a0fec9c1001507ee4df800a83f3225400341f79126001a0f4c891000d075e445800683ab222400341cf910e001a0e5c885000d072642b80028377215400141af90a6000a0d1c8510005066e424800a832b211c00541938e12001a0c8c705000d063e3808006831b1bfc003418b8dfa001a0c4c6cb0005061e3628002830b187400341838c2a001a0c0c611000d05fe307800682fb1834003417b8b92000a0bcc5c5000505de2e0800682eb16fc00341738b7a001a0b4c5bb000d05962dc800682c316dc003415f8b6a001a0adc5b3000d05662d8800682af16bc00341538b02000a0a7c57b0005052e2bc8002828715d400141418ae6000a09fc571000504f6003856f000904ee003856d000904e6003856b000904de0038569000904be0038567000904a600385650009049e00185630001049600185610001048e001855f00010486001855d0001047e001855b0001047600185590001046e29a800882330f1c004410d87820022085c2dd0009042616d8004820f0b64002410585ae0012081c2d500090406169800481fb0b3c00240f9859a001207ac2cb000903be14e800081db0a6c00040db8532000206cc2970001035e14a800081a30a3400440cb83260012064c18f000902fe0c68004817b062c00240bb830e001205cc185000902de0c18004816b060400240b382860002058c141000102be09f8000815b04f400040a78276000204cc1390001024609b8000810302fc002407b817a001203cc0bb000901de05c800480eb02dc0024073816a0012038c0b3000901be058800480db02bc002406b815a0012034c07b0001019e03c800080cb01dc000406380ea0002030c0730001017e038800080bb0194002405b80c6001202cc0610009015e02f800480ab0174002405380b60012026c0590009010602a8004807f014c002402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x30613c80c089cb139459344dd89ba2c9a273c4e7164d10962128b248b03001c425457f8002216a2bec28514cd15ee4f88b228af32884592457794522c922baca23164915ce1438ae28ae3001444b456f943e2c922a6ca2716490a26144854c81cb039458e456d8cc22c722b5c663163915a613c86208153181c054429f80020a7a2b3c0030b850516134814487930a041e4456584fe1c2a2b1c26300f9037e06f8b1c81d303a458e40e181c22c72071c0e31639039e0738b1c806309840184561884e2c92217c42f164912ae14284aa8abf09a43674293800e0a4a2aec9f31645156e4fa8b228ab327dc591455785122bf22aaca95164d154e0048b068aa32a34593454f93da2c8a29bca97164d137e5498b2688872a3c593443d89be2c9a174c2630ba50b5e0048554854b10f42218b30818f0ba40638cf919f633c46778141054a031c67c8cef19e21a7a152cb1d022e336466f8cc9054a0a2e6568643195d031e29b82d719b20a2c16b8cd90a9e14dc06382a5199632c416a84ff05360b441568519059e310c5a38c448a9f0b5c66c8537163a331466480c705490a2e6618cc905160a92063ccad018e32ba2a5c80717b6202a2a4c2df05c2093a2a3cb1d103617a41b1454592fe2fc44c245439ae21dac6b943a5874a2c8a2a0c95712be2cca29fc2f105ea0aec02d82568a33146462b42d785ae338a283c5071f2914f62838f928a6f0b5c672429b8536320a27fc4ff192514d66df87e71b8114ce76b89471db114c66df87ed1b8114be4cd84351302226c128452d916e165c01c8b1c8a570b8c4c045258ef207cc12d800504ad148e6fd88391bf1147e6e68dbf170a370225ecb1d01c22d7c06f43f5906a201216ec64110090b66163842e85a7162c45842af8c0a1a2a155c3f5164d0aa637a8754853305840ba88ae852f128c25e429184c2160a147c8dd11b20942146c37b06ee2cc2078ce85061a3a1a066c98317ea25fa005c28f0a3e0a3414882a31a420a5c16c82d300160a6415482ab1a0233bc6818cad055e03c46578cad19e233bc63f8c81019a192c58e40f1990e326c0788caf19e2324433640f19952325c6538cbd19a203c467342d385a632dc16e814119990b6616e814105b23344674800b1a05147e0d08d4a851f35746ad851f051e353228fc2a31a3a0c7c19b82eb83423522151c2eb0a3e0b5c67482a305b2334a28fccff05ae338c66c8cfd19e22d9c67742d78546333c66682af054b0a5465942a3852a0b4c65c429585ae147c29182a3054a146414a45238536321228fc4ff1929146662a85a518a5144e70380071c11144672080051c85143672782e31ca1142e78283b31e0d14265918f67149e3d92283cb231f2212a47c745039f620a247d942db9f7200247dd42d985a632f416d84ff05523262169c2d90a060a6c169450389fe325a0d0cd3f03423502280c6f510621f6212fcdbf04be37021dbcb27076e0e5c54644ff991e181c64843998dea20c41cc44fb85820b7c14f44f991c617742e944419e9611047a644f7964627cc5f689f489e3027412b44eb89522c8a271c4e3164d138632088350d1503f61b480fd06dd12f61638424896b0ec402382f089532a9c27f8b2689371a3423684938d32096a247c667163912365aa821e891306640aa81dd0389121e1228155044112161f683eb049d1206241848b166111fe1d982fa88df2304465825a88db1a340bf868a88cf27bc5914247848e095a232c6b50d6e2cca22bca31145a28ac517825b0d5e1ac459944559e9628cc7a64453930e2f2c4c4445184362d3c10f444f85c611e2226c47b172211d2214c42f16e210a21e6c521079910ee57788ef0c8a25fa1cbc8ef072d0ffe41083fe88731e4c3c884379132094221ac8ed113226021dec821077910ce31688ef130110b63f787e9166510ae37a8b24884720cc3ca880a877b1c3c3128835077905f658e869702fa199a1fcc9b107f110866bb8d8c883f36fc1258dc0883b1c3c407441b87be1254239441987be125c23943c1907a17fc3cd83c087772aec1dd43a38baa0e8a20bc6d50d9d0fe642083f8882b3de41428f7a82fb05f40c1869488273b5c1bf8ed8882321a44fb440f86221382206c31109c5102e7548ebe88133c441408f1287fb3e6c1fe440787be1372202cb9509c9100e3198aef1015100624e82f487ff14f4312870f07410f2e1e58fa487fb0f2c7d143fb945a28ac59943f995d22c1a1fbcac115722cca1fac4e7170213721f9ca2516490fc63478bb50d210fbe3f087da87bb21c459143db964a28846008a2487b3188c2e943d7893a0bda1eac4fd03fe138a1e9c7890d9d0f4627e84e2877f2b441df43cf8c662bbc4c243cd83fe13a21e5cf9f050e3e821e3c6f5143d0f1641e83c087871e7c3ce825087832b1c1dfc6f50fa10ef64048be7101d0eee5618b32876f1e6c3cc8250875b0eb458e43b58fb62f943e943ad8cc22f0c32f43a7963a20841c243a590da2a8c4f743a391de1e6c31685d2874320d440443998f2a2b1c3e8439791da09421caca5514ae2cca1c9c795164d0e362708b26870b2c744cd86330cc105c60b8842486eb1bcc128436786fa0de412b436593a6275412843638cca2c721b0c3df0a3a13721afc9a9135a2cca1aec941128a096a1adc66916390d663af8bd30eb10d5e28e851f0fad)) (q (ReplayFast.packedGroup 6 0x1fd46e0475990de05a23a9cd710ee235ca3a7ce2307ba389239bcef9073e3bea0adc15b0eb91c8e2e686150b9e3bc42e883250e451c9e3ef87268e672ecc45b47318dba28c42a7472b8fc21b32098c5df04a104ae6788cef025604c412b47298abe0942393c7e51665158e7678ee280ff01fc2b14725892a11f2391c5d91e4a1c4c390cf330e2b3d0c7a947138bde0d2c1e5851905d60ff419b470d8fc6096a385cd9f1b651c263f187d68e0f179c48b47058b160942370cb1d0b1e22cc3708175176e123a381c5db05d116162c2829083271ba43f087d88317064c0c587d88e031a4c5df868c8dff21b40b4c8b102d222e237ec58f0d32123a2fdc6970bf61a3a37dc4fd08791be62c98a4d11611b9e30082e88dc71bd43028ad10fa11b2641086c88dc305d40b4856a8db32c8c32f86708da3206420e46cf84a21acc14846cd8dda1f62365c42506d21bdc30383b48d931c3c40846c7893e11da079c60701e61a2a362cb270a420aaa361c13502662cc2360c71d10091af6593852107a91aee4028bd910151ae62fc86970d291ade2c482908d6b09bc40546b38e361c6412844758e3a11d2358c19d049d1abe417883b07f51aa6236868d02ea197a353c7330e5a13da344c7150e260942341c5f90fd61f4a33ec58b052119ee3208b1d10361a5c2f1899b06c519e65918ab710da15ea20bc713082d19d658e85e50d2e0d8a1f7c6ed07dd19c659185590ab621a436e825a8cdb263c4cc83fa8cd327244e582508ccf218c2bf46658bf21f8c331c7db17aa1f5a330c2711661197e5178a3104b5195e2f985a68cab2a9422144a989fa12a4221464b88ea2de423e4649958e2c9231acb2709fa080c27143d587aa2c9a315cb270a421374311c207040a093a310c82f1026202a1f4c1dd03c20d9a13bc27710150f9e1f483e7049d06f60de8b75037d187e0e3861d83ba078412b442988522c92254c4a91645186e13784228c3318e41744617939e274412841a3834607242b746159dc6104a309c70f10322032308c71b0c8e2012071cb1d01d22d44071460f9cc239d2177ce611cf50b4616882ee8c1b37146ec460b9b8a377a304c5071b5d17c66cd8dae8b5f366c6da4321864236320d0c1a11ad114966a88d688a2706846b145119aa2358a286c5090a26371a284c5070a2236c2283c5070a1a3672283c3210a12363a190c2ed064235e2176c1a105da359214ec26300260d3c14e41a185ca06846a945038ee207ac29244ff8e3620d431e880487a71c644e582690de21b5c1e943a384c617d41d144a795ee1b02028c4a700a10a5614a85ae855b0a5466f82ad0a0633da172c29505ca13fc6704415882a141a285c50b0a0d14f620a853c8bdf142c29e45ed9e923d622f5cf471eb117867a48f568bb33d1c7ab45d39e4e3ce22e8cf271e6d173e77a83388b9b3b5477445cb9da63ba22e4ced51dcd171e7698ee68b8b3aa476045c39d023a5a2e0ce831d2d16fe7418e988b7b0acc73642b19bca0ac22ddcde7056116e66de8dd08b6f36ec6e845b59b7a374a2d9cd951b4d002e0058d848b63002c6c145af99be0b9214ac5af052a32d22d7ccb119950b6e7d482da866f3e9c16d431f9f523eb2175cfa71f59031e0638d6c859f031c6b5400b818e002c6b742a3859e3552063c5af05d60cdc18f80c70546347a2d7c2cf1ab116b61678d5685b73eac16d43cb9f3a0f2a283cf8d0a0d14f67c585068a473e2429e45199f0e14f220acf630829142e7b0841486973d7c1a5433b9eba0cea19ccf0306710c96780832488133bfc204850b1e1510262048f16856738c415943239c5e0c8a17ece2d05f90bbe71482ee856337dc15842e79bea0b9a16acdf305a90b466f782d08a2736b4288cd990a1b362c284cd7506433584176c1a11a9d0b9667a82ac8343140c0d0832105da345c67982e4834306846a1450399ba13fe6588cc68537311414d434d98860a6a16dc34d05b6140c7db42db85b63efa1a6c34d09fe140c7da44ff85b63ef220ac4151eee14247b64415882a3e021a5c34b1eea14247b5434b882a3dfa19dc33b1ee614247b4433b882a3df219cc3390a163c3a19cc4091e350c96192850b1e190c962048f1885670c9419c82b31c7d0ce62888e4c864b143472d432386460c941598e3c864b144472543238a1a396217ec2fd06460acc71d43238a22392217ec50d1cad0bbe17782fd056638e217ec5111c8d0bbe2868e5485630ac417785231c090bbe2898e1285cf0d2c17385231c050b9e2898e1085ab0cec16a85231c010b562898e0e85a30ce416885231bfd0b462898e0c859f0b3c19280c71a360bf2167c1a11a8d0ab6156832305de0b9c68c42ad8342351214dc2d509fe0a6c16882ad059e14621f2c3e5164a273459145ab9ede127c7b845a993a21b5c3c7855e86a72c9c28d83528b4f098c2ec85d28b47098c2f085d280fb098c041807c89f720d416e44f9964a146c16c448d800213ea04fc2630186027c03e448795de0b72232c26309f1115e1228155091a121a20bc269082d0fe65158a2d08ca115a004c00907f10f6613183d8857b001415e459b964e2a944e78a8e86c30d8459345998ee207ac6788cef0d4a1a7c292812b163916561b78b8f06e10ad6322878b056901ee036807b06d916361b98b5906d9161e4c08bc91311160e0e08b690385) (q (ReplayFast.packedGroup 6 0x2dc235803f04d62bcc29c853b0966133426980a702921e342a5881b163a00dc0a341498292024410c826f0f2a152a0a4c14d0289029e13381490a9607c440f80a7109105260a4836688c321e42bf445f954a2a62133c78d02920d9a0b1cb1d025a099c06f414783da22a43c688a70a9502de01f826b15e614e429d84b3099a130426980b708e2051a0a8c9cf0ccd05260a481450172086a0a3c0b705c609a445d878d028e1e3440d8712828f051c0f6878d04d2054458e80370f1a22820a8c14508c2054444a86470c8a2c8c1288aa50c2e2a6443187370af60b244ff8424828f051c0a288cd1646117c44a8162917722a40a68b1d043209bc3ca8712915305341368218913f18cc44bc99b130121260a381448ccf2264333464986122cc20f8c78d1032152a0f6c1ed03e20a32230c8311016206c42488a688bf1e34053881f0a9502de0ce8478814f029c0488055038a02dc1b3439184e6086201fc26b15e614e429d84b3099a134c230845f007d09964ce8991067d058e3c68091154a234c54c836702c6192201fcb230722120c0a681450dee053414681ed04ca08643c688310c2600fc0e3840310910e460a38145112e086c10c811b017209941c88256912f1e3444b4849806e2c72135caf30a7214ec25984cd09a622ec230845f04d222a44718849113e09ac0a68144913f023c58e889f06cd225e1348147154a234c44b8a99072e13fa47ac6b3100909ae24186f7012200fe14681ed04d6071c01f8037163a18cc40d821f0486095441887d910de29fc592854507660b32471c713011e2c721c8c3910901235e23f85450c8122ee57984b3099a134c46b8af311c621240ce88ba91c709a4454808f0e262c7246bc08f163a227c1b343a7963a164c1d348d59062184244bc367112e1922469c145138e2c940b18366828f051c1b348cf938e2b1454c48bb84de22ea466c8310c2522ee0a6805491531e7c545808f163a18cc29748a79032207c0e048a1812220c430981c2913f18cc3ca819d028e051405c854b1036209c10f489782c606740a248958c8e0e5a373c8b902d207a412d463b8c761b9a449cac70aa107ce6b88d7303d607cc12b4697876202941b444938d2e124a348c68d177a1a42448c219017a0872447c113022a2cc2446c10b04ad18a658e862906c518d6593888d07da18d4242488d964e13f427284e704020d3a31ac34f0c69045e0a082e5022e336219ec33d17260cfa445c311111313f419f4887933a0ecc4c443a18c820e82442c27f04b51e664068bcb101d1cde30b86668e2718cc577854a8b572c8c2d58f450bda219c38947238c4a203a2e7c5ab0e6e1e6474a8ea71d1e1c8a2d6c5ab0e25142e2d5850a8a1b1cdc2e7433b8b560cea204c73708110d361a685ac85a31d3c16842fd8e9e0bf214dc34d053614346ef43238e9e0c8a2dec74f0b790b3e1a682ce85470d3415141a185360d340d040c7869a031a304c34d05361822284c34d05361422289c29b069a144a441c29b069a14346ec4321869a0a6c19042ed869a0a6c17642e5869a0a6c1724141869a0a6c0a04507869a0a6c2838db48b67002c2d945ef8b5617ba20ac5ab082914f62d5853c869716ac1a545d38f32174a2e8c7990ba10c9639b832486731cdc77b833891031e64791487f8f323c9243ec9a50aad05be0b7814480ab06fc02a81c490f704dc2cf849a81cf0ecc4d782c706d103960738b4501c921ce1c1810304ad069624e81a508e50e2e6df825d1b810e0e1c1838b166121c6593879515921542437cac70dea1f6234fccf10d3e33ba3d0ceaf08261e82435c795084620cc5ec880490cf3d4c7aa84551e7a3d02432cf4b10723d3242ec89b10b726444c048599ce23a5442bce7910ab39747324853879614641fe884690a31f4c5ee87d0909f20cc3c98294909b28cc2258b2490970ecc17848499042023c58e45b1859211fa005c34d0b62002c3bf8d5e80170b3c00547999e3a0f9478f434d9a26057468a429b85361e6458e859706991cde77d8ef90e6e269c58e48479f5e0b6a33ec63b0bfe0ba231fc63f0b4219f2422c5431a99210e59282c710831254212483f807a00cc0184297852e2c9241cca451486096a417c99d0b0d20b631d85ff0d2520a6303860506d9200e1d989af06e50a4631f85a10521200615f83790b19045e678811719dd07560ea854c8fff2c8c43488b903ee153a3fcc63b0c7e09423acc9910eb11fbe02387e88fdb2b2456a84e68fd300d401847cf8d1e056434547cd9646096c338886903ee22e23e3cac90a520dca384cb1d0d32163c37e8bb70ad51a762fc87088d371a6c34e8b328dfb1bf458e47c38d2e17e434947c18d2e17e434747bf916e22e42cb86a3037d0f662ff83d88d47293c59141d79166075c45841d583aa15ba350c6a30d422cca391cea51d7a3b3c39147338e6622e23ddc30304ad1ece3b1825a8f5f21742bf47a59e823d3a3d1cdbf0fe237023d0ceb7055b3b2c76f42958bfe1f420a0c29502820ab23ccc34d00720a6a3c7ce651cf1038607280e100f6014c12b47839e9629147a6477f9ae207946b9438f9dae0e3c76c477d9e5e3d023b9c7f504b51dae175833682b70aa437a815a8ed335c43bc8d728ebb365c6cf41918dd21d740c887da8ecb0b241b947618dd21f640c8875c8ebf060412d475b9b7e) (ReplayFast.packedGroup 6 0xbda4eece8508de3a1a4edc4a300960bc20b8cb25094605c24ecc3150aa11d3e6f5826f1bd1031e3a780c713ae359a063c0c71afd275e6b88d7316fa357a4eace9d1d360c5235bc62f0d6d153e2a78bfd08cd041e15d8373020e0be2352c6a50d56096a068c21901a2086a4e9c08f04da08644e6cb7f042d271601c826d038d0d16418871d1009041608581050689270e4c8899d11ee040c19f4171964a14740b849c19136161237dcb27069e1bea392c3df0e4924ee0cf85f28af7225414e455b964615ec5f5855a8c7b181c164893b07620da231cc6390c7a09420f1c1e303be2cc24dfc5dd05d126f612b8247011a01cc03c8949018126ee75d8f531d9e3d0c77189590aad26e66a685251af635f43bf89b79abe14421d0c28f074126d6566855293672184147857e934f0c441468370934b20cc312868e9347023c10c499f90c61be24cbc21f16aa0882357c8db0d5d264e47389af12fd21fe6df82591b81141628282888d5f2a8c29b45b9955e15ca2dac5b90b6a36fc6e08db7170a36aa354c3150a89060e2b581830ad908be233822f0ab914de593844317ca14da145ccd905160502341ce8511923a1a2e9c6af0d5117464ff83fb0cbe281434143398672174a17ec3390ba10b5616a82fc859f0b3c6bf474f818e36022e9c87f0ba50c8e43f8f3485670c8c3a782b31cdd25b61918e6a92af0c8c73443259de60c9243dcb25144e288c52c82c905e1217e09789568fdf21d442f416f97ce05ba391c9a112d91c4641a87228c7f1c4431f463b825e21ea2f9c0c50fdd036e06d80d7064e0dca14ec00d0539111e474863a88833d2c7a68441088d109e59280f90212109a2ebc78b0be6175c30c498d95e613ac53684e28a4b0d3429249558f0a25524c5cac909bd0f861f083e3049d26263c6844292f71acc4084977964e121421e496d8bd2259a4b4c485053d259e4368ab7122d259631988310f2a1b224afc3df16492566778832492af2c8c32f86dd0af525562ef890e92a721b437c450d8a1a17424a8c2c71649253e01a80e8929b24d449e8b3092970bb419084210efe357a4a4c06b00de0872440cedf081322047778408928f219c4024943947a3d324a0c9910a5501e603b8081043901ce0398079043924fe58e8363175e123a3d9c7670f65219e3c9879104a1211e010801f02562c7434f45ed96463ca47978f450bda17bc1e5884707fa1464433834a927b3a141858e8690bf19a442f857e926b3a1c1838e849263227c21bc89b086d1396593843d172e1392497c82b102e202a493c805178a20323ebc7d717a21f52492c62d0bb61e1448740e581ca2c72491c10704ad01d610c8075043d24866d58535123f36cc6e44117963a331408b489786961c8643f87208c6f18dc44b491993122f1c4bf491596462a942ac4247848a091a489c4fd09d1244647288e904a1243e474860305d10a966df8dc10a621fdc5994113822604541528354921b1904481451f9b9e147c6d58db29217264446d885d086a0942481c8e7135e151247ec2f717160bd242dc8db10b5238e3d1875b04b5111e2238b30874326544c0427384e60e8245dc05700b6037a44ac0c3018a093a2abc87f1e651336163858c807f2c8c579803f0f2a09a444a839682a3207452485568123181c469403f8c82024426884c1096600fc0a8879509a61334552808f11511336579854507662a6405b8b2515920b1c1b940919176190426884c1099a2bcc01f879509a62a1c53e809111c62c8a048c0911646271c42148e3938e23f459248bb8c8213442598af3007e054421a8827811e23da0b7c4351302226c1e1415182a200fc57984b3099a130426984d10f2a2c8c58e8903163a05340b788bb1036209c10c8093106218cc1348611072e2a6456488e282df18cc0ce826914e629ac54f8aa513360f3c4c083b31206205c41382190126238c4d689a907f62c9444c816e920718cc2a54901889228cc59248bb829a24020a8c151151229f4543803f04d22bcc26684c109a6134445d8b23139e271c59288ff11f9240658e8a8914fa2a1c5918633033a273c4e38b2502de0ecc2a248ff8c8e191412848fd8a8a0ecc0ce816f84d205140b786f7112a20c412887d10c0e180c1b748f7933a26441a142678c8e099a45dc0911646271c421452f82ba153a0a8c64102a222ec01f8af30966130426984d1163a053413483970f2a23f4137881b0432024c47b852e91fb20c420148f785d2181c30188d291c7234c30382e90a5d234e1b78b8b06d9054647b88e311a609a445d8397007e2bcc25984c109a6134447e878d15322b241b9836f0592181c2a583dd02a21edc2bd415184d20e5c174825102a22c8a47ec8a9011d23de47188d3117600fc57984b30982134c268814d068e09a41cb8991086a0f0c1288a9915920dbc2a5860704de168c15a8218868f0d1c5a8834091c709a445d839715e60ecc2a248d3807e12cc26984d111a62a8c59148d391a62d444548aa51645234e04783428ecb21e43b2428185022cca45dcaf30f2a2352133c121023a099a450c8330fa1225641886108803012c2004849933a26020a3c1471645207e16482c70aeb2c942bb8bd30ae91cde40d85e90ad909ae41c800304ad099e40c8689100d052623f8984828f15ec5e68558816f1e545638a98814f05b4212403f8c82)))) (q (q (ReplayFast.packedGroup 6 0x2c1e29a8dc88beb0afc2c6452388422c1c6b9441599e233bc2fa812a87fb105419d83cb0a460c7c1fe82da863b0ec418e4b178116095a541ca8307e505ce332872b04b505660b981590ead2c5613f89ec919323242be4b079a9a2c1a589c0050d492c466618b1d1a9a336434f894a961f01ec06042dd90660b72586c3231e852c2e08482568adb050c2b6416182c215b209accf1026a33ba490c921083e3722584c4d3096608622e0c9ff0b7a1702145c28b05ca17cc6614b078842252c2cc8d70960b00dc0e34b039bc22802580c7811036202a57fc8671066249a57ec83110ce249a57dcd7b14cd2b6e3b488e2863b0c7456d440f89fa103a57cc5031ae5284618e8a1095ef177c56e4af59d1e29ba2fac27f0d49169e2fa85a695e30b2c32f4ae98a221082571c2010406093a08bc11707b12b86037808111a52b7e4c88586951308042678a8895bb1e1433e4adb81420da256cc79307b12b5e0c2891695ab1bb451886dd0fc21592511cd9714452b3e4ac8a848437086c5b4821c957310846d04ab5884217c2278c36709e12ac67428e870d062314599488592423724210838b03e50e3e76b8ed9071e2212555c52307f9258e7338e78910b258c4424aa98be21832553cecb15433a3c5378eb686073a141818e86953b29cc00288e28b9f35c46b981f304f21dc22e0cec31b6e1d746f08a0112ae36cc6e485c11cfa377474982d514ca39942e28e790b9d24866d089208ebf1d7c5924a5d85aa36846ee89219b5624846d98a5c952f3b2c44044f186e60dbc15d84f0952b377416a4a93884236846d9488d86e601c44464a9185820da2547cecf0b9a185428689590bb2155c7a18f53151b0d2c02b4a898406132c544824e809f16940274a8985820a7a277c50f09de138a543c2c905f12a162ec85570e2b1c542d64a8385920da2480cf4b12023d3250eca1d049d27062ce89c090c320d41fa8bdf101120de43084608aa720dc2a94a81800a124a3d7c8750f5d0636591825b0cbe063427b4a759abe29d20b0c16106c529d62898a748ed71054291876a87130e3c12b8ed707123b623afc7610a0207543af87d094eb1084422894a87b317741ec47718ee21de412d4a739b7e09746e04a71892618ec2cf8bbf0d25293e6df8dc8947305340a2493f927e123c2cb81be807700cc01d46318c6216242b647cb8bfe0fba0e7c1cf07e51f260ad825a8adf1f2c3e4856e8ed70f2c1fe876a943b0d4424645198a320ff24eac26f100d045e50e8116929728e450e894a8563275452782b08bdb293c2f645ab949e16aa2e7c9d5149e173a2d6ca4f0b590a6e50e8a39053517164ea85c48817275420541a1943a0682304ca1d14721822284ca1d14721422289ca1d0a25220e50e8a3911050c8650e8a3906410bb650e82ec828328740a0442194721082283ca39143a141a2d9ca390b65002e51c800b1b2a36a21e5ca4f07950ff652783fc94df27547524a699472364a533ca391b2129964ea8ea6807700ec018466b8c4a124c3354853964a1bac518895c8e1b1f843864057949e14f4429405380ae014c1e44a63883e36aa480c90104f220e219ec4eb011e0cf2530c6f71085297e59382ab04020d4252ecdcb1b2e17c24ecc31113b1296e12a8b308c17182c16a4989964e2a944c44a59876626bc1b54a5389d621b42ac4a5189be2ffc4ec4a4f949e2c947cb8ad31f31293e7cb85291f31292e6dc851e948b1acc41a881086b70d8c5d8835a9477181c04d869284bb097412c82569473361c3cb8d88946f0f9423a4a359d0a23047434a298aae3d0a358c19f0d6126564ca89168c1b18341684a278c62266c44d8982944b0dc45ae837283ef072c0fb857486930d9c18883489447367c48f41f9839e07e42ba4a218d4611da50fca1d19b21a7c17642e5943a0b9408b4a1d995a190c657440d8a42103250cc991051e161a50ac9571cf90f56290831109fa0e345d283d49423028c1b4478b8f121e2c12842e585ca1a7a507c5891136266c45b463f913618fa4bec97512fa1a2a361c88f0d861a32053cb2507ce0b1c053495d87e62fbc2a646e3907a1b8a442c38912ba2212088cb1d022227d22cac37d01361652504c81b0a95281e05289ba940b0b546e48ddc861f0c3c12742e786220b9a4ddc36917260daa3a7c7a108110b9e1b3880106de026c12b42d58e9e0b52158c74f0b6a36e41588dcd0b7a37842e182e70816255c2e38e7d0a1a3a4c2ec8ea7137616b2168c74f05a128063a782e68b771d3c2dd49ff8e9e0ac24fec09b06e127ee293809d06d92216442825693f30c3c4fbc2b9053d13ce59282c709f202ec212428989e60a224facb1d006e038a2d4c6ef0b51248e1d9880300e2248a4f9c71909f510e61ef847880cf226c21c405f80be019c1b4407186e601c41b449f1963a26842c9856c93df189440d881080fb080c18e80a100f91d766e6851f0a6a1d72480c901109a095a35bc5a10d6d06460c88bc10ec102ae42680aa919b2c942b78bfd0af11b463c08831119a2f2c36849ed9d0a3a1c07887ba8e4b1c945bb841a93d705bc3ce88fe90471fe4128889b130d205640a8823166509ae002825a81572404135405180a202aa420cb25108212544f4c0bb085d279e57783c3119d21064208b2493cb2bbc05b490d95de24324f1c24904862cc24efc2fb1696) (q (ReplayFast.packedGroup 6 0x19845798979055622c428d858b164a105c147466191ba236434486410cc22c8c5268bf5093a0ecc4b888b10b16286420b80128cc3033444d886705b9004e59280130599174e2a28ae7164629344c883df164a0f942d2804b009212141318b710daa13dc32f8591115e230c2e945b196462adc36f8a4d08cd16765158a2d15e10c2e5918417149a190442588fd059223043338b3d10ce169c32f825b0db61572183c9ab135e0ecc5918a4d07be2c941f68ba507ca1274242835104c6020c2778b3d059216c4183830b110a17440a3855d09d62adc0ae859d01a219825b4cb690d752dce10082030a91206655b8a108f1720643c5880680272c9402480430a360b1c00984f308fe0d444914b7193222dbe21b898696db2da416e4b6b923e2a525b4c7910c8221740338a1896cf14942a18afa96cb2c9428d80128e2f1c5c2394b639b922802135c7f104d6097210ac21504220e3259bc6b3166d15de2bb8bd507e5063e5918a31031e13da3e2c12f0dba1f123afcb1d0b1e1a642b5462f963a18bc3af4b6180f2095a5afcb2513961bcc2a64631963a26843184609998a33bc4a5456d9d261712168c2d10c1214d430641bb97ea15b4147414f8376053a5aec6a316b721b44584b598cbe19e25abcb250dea056c0c5c7d103161f62318c631051d062e0c0818a96ab1c6c1474b538eb60e2c4d94955906209bc4aa8bcb1019147e4f6827913b907566cb8dab14ce1c2c28f418b8a9a07540c5825a8a6f185c29b4b5191c6000c53945238bf21f6a18fccd90a450b6e18f82da969f206c31989208fc320c43c087e0969717fc34542d5825e0b525a4c65f0ab52d1e76f8324968b291c51585588eab20d43aa4b1592da39f242cc0370b050a2658a89dc813f081c04f427584ea0a223f0c6e90fc221624a2c48514391c1e4a2870683131b5c0c48466968708943454b4187f62ccc523855c967f20c438d85a105511ca63598728936b2bb44d889b494732f043ed419d833a28e259ec6690cce09420e7cb2507ca217c0e74adb8cbe19a42a64ad39546068a41bc9c9106d2a3e58f83f2879b13f418883cc93ab275410c41cf839e096a532ce671cba2992544c60706e1123e58e858f0532123a508c2510cd21b5c233495584de24823e2c7810e1a1f1219bcb25055614a437a88cc85d70bac19b49338f1a206c38949218f0220c440748858a4228421e8c31107a10d4e28d8a5f06a521663ed8bc103251e6667886a519dd1db63b6876f16651d7e58e89a10b121cda390cba308791c4640d87108d0f3ca439045f3828214422d1ce9314d1147e49088851b9210840028ada843b13f4047821c895f259c231c60706fe234a159c6b310c1042e08582bb06d5045e59181171546068c24a8b248497191447f86b30b51068e4e389e4822f2c8c57981170f02235424a8b2507a61bd44c8849f0c8226044c281a311320ecc12885df056a259c303831106fe0dc456988d283472c9456889550346094208bc49d167e09b44c88d4d0546031c0058d971b4616d424a8b2508aa3cec7c28dd51eb63bac231849f08b611ac2348af31abe20c437a8d67022e2c9437a8831093e2bcc56888cd10f2092c592849f0dea2b4446688791062191c32288ff10ce19a4359879902b6157c3af815d011e07fc27e8390849721742a28867126620141df87dd0d6607fc12585a3043a13f208bcec30c8215144c0889900ce39c440286b304c6045c2d3851114ce367c6dc851f16060acc72e89571cfa16fc1ec8cc50cfa024c42c826d0be61a1c5448a1d0eae053445481c5044212b42578b4090b333642918b3b152a399442c8e790b8a2cf45478f2896832b842814b3f95e62c7444f88991136019c57e86b307b12b4e56982c911992cf66a68af514ca28d418189dd0b9e09fc168884713d92a3e59c8a8e9677365c6cf85af12412be67688ee283df35c40f78d7294cb0bbc5378e710c1d0ff67a783fc85a3365c284860d14c60b420a7c14f10cd296e6df8dc104be296a4d9caf91ae11dc67a580ab1e99029e6b887711ae5004e009800f014d15ee00980150af51fbe44c8127136516ee09081250fdd0ace2dd82b293ff27fc15945bd8b7616f21e5c9ff0b790c7e1e5831e85d70f2c17545c594ca171259cca651d7929a65328eba859f0b3c53440c7818e29a2500cde31401299e6be8a668a5314a45698b24927f24fc58e49e791ce279a491c9af124513be2778b26881f103c59346318c622c72528ca51164d0f561ea8b2694a71a8c529440d881a2c9a35bc71b0d6d217e09c885e8d5f1abc5934af791ba2bda1adc35b163925764ae8b2480fb030c03e49f9854227e220bc79113961bcc20b46038f26180c41883be9627167c34649d389fa274a2cec203010608622c2c59d0b0922866788cef162604aa441c60511410ade15b829e85a3220c1684b1f904a205c1fd4a8d9ea63e145464acb95a220c458f45539596154a59bc8310f02201259acdc90c1529c60ae821885ab04dc538429b85360b5239bc73716392cbe2e38ecf0a1a3b8c4ac8b2d9e762c945918f2908aa2a1238ac5d90e290d761ae8722965710842d74b298be2173c21047558b421d523b5c34b06761daa590cad10c0a20f458fc6f510a10ab61568324838707145a281c2937326e45334a6f9d2229ba58dc62510662c0258cc831124d) (ReplayFast.packedGroup 6 0x2bcc43540958af620cc5798641130a26c44d5878d0c4214ac5918aa509a212cc29c853b0d7609dc405881d026211ac22d8491092a045c5928347012a271c1fd828d03ce0c9c2ad41318f1a2bcc3208981130a26bc2958b23154a0ecc26884c1174a157c3c68ba511322bcc405881d04ee1aec4d889ab0c422a941d980d909a212cc2608a7d03d629f4552886d0262291c5a281f10ab104c64d889ab07ee2ccc421822b0dee04c20f5c34706f20df401f843b07f6156c0ae86d70f6e10dc13185d705d21ac4127866f0cfe00d40e383f7148e2d14451889d0ce2000c2b381eb06cd157e54c89c7164a0b1c038837306f2157a2bdc933163910ee59282c70abd07c651e84f883db1c7423c40958f1a134425985390a762e94579854b03e220d43608479022e0d1c1b3803703da229a03fc09500fd0cbe37f825a85ef02842bd40d9974a036417b432782ba1b7c0e242f7802e004400a8a1c84932a9446740d98492000426884b309822e9457980d701b2092444940d981b219041be88f71206200c46985451306181c04e88ef14fe226c19786ef04a1036606b878d0002253415080d901ae0f7400083270c821e3417b843b11362c8c55289c7168a1e3455289c70a960f4c40e8813072e24542a2443b8a9624cc48d42f796462a943c6854b126609bc40e881305ee271c5a2886b11de245421d494d8c82200c2a288ef10d5246e13782f6922b2a644d583f685ef2c745928841092a095c45d803705ee010406f48cf91ce233a485c6a308f1241648a86a308f1230e409882b1015224e499808f16390cbe4198850849313442608af30492023c58e88c301ae0cbc44948c3802e004400a8ba51439224e31988030a8a289c54589f3072d092626884b30982134c29c853b174a2bcc449800101ae036415082489127005c0088015143921ae35984fa84931e54320890304362b844498249048627cc27f84fb0e3a0e5c2a2880306ee0a34240886a91270b7432086b311de0f042a283b30abd21ae248847890bb2c741368037097920de5158a3d164a1254217455f964a210424a82cd04ae013446b413191b621744c889eb12ce177c098890b0d66185c2af46979546246c48e890515320ba430b448d8de21ca2153c5210d2d063e0c788bd054d01de1f5848c80d701dc035836e8ebb367c6dc875c8fe7007c00c809b06ce0dba087c37d0136043c06047bb8b4a0b32396c2c700e1141e0ae826f00721cb40df429b85ca0d346b38afb1b42141c583829a8e731a8c1d2471f8d662c6202bc34b00ad1c5e2c98a4d0e711b5638e847282631b5c09846c98d3615aa353c2e3116d179658e85e515ae0d8a0bfc17f0cc519ae09b858f0cd5015e29e80570a322bcc17545f78bee0ba2255c2f317220be2184c30909551a3659387951125182e3ca85508a130d9c1a3429b85ca0d346b38afb0a22108459d8d970a120a6c531860a8ccf1e5c35d466190fe2282324c51b058e0c742a4418f8e4e22fc15340d1831e0344320894111ba23643448b2305ba21b452687910ccd174e1d882cc8b772c9c55185ba8ba317744f845c1906a1b2217fca5b05fe0b4a2ddc617088516c618687ba8b4f264421b858681f30bd407c82f08b230b24178458b83fe36aa279c8db15a513be20585c686171fcc12d430595c61bea0c7c18f164e0344320886a8447091c18289e2831f088c5d2818f1066230a183c1990c3a076a181c93b049d0b4e6df8dc104be29cc12a83050c91088e59180d104462c9c46d82d307ca1aba169c0d1093a1c5c5b6422393220344320822307be2c9436a89810c82034403388330d75088e068849d0e2e2db40c7cb2310da236c330414791a22e1a068caef164e0c0c1ef8b25164611547948f3b07da0f947ad8f8515da2b9c7758af3082e0c1c17182e10a9239744a98351149a098c4c8886d163a33140c786ff05a6199c45c807d01060b945b98251167a2e2c1ea822319b20d3427788370b7636ac73888330f32031c47185b10ba206840058d9709ee051c27985b71b460574275898d1b3e0864068851704e225346ea85c0860f2c8c526830b060d063e591812f027204f436d8a310dda063c0c68564861725bc4ba897915de2c9c1818b2307be2c9420b83e5179612744368067086e2df42d385d311fa11bc45785910cbe13dc353871f17090c1e5c689ab106625ac4b98aef164e0c0c59183df164a105c1f683eb07ca2bb4573849d12a62d6c37f886d163a162c45c830b009212141a88ae304c60c1c1ea868d0a2e17445b84b8d971a26442294b8d95de2c9c18183df164a1b56591886d0da9299639387d886072bbc5938af306062dcc27284fc86072bcc24e819908e503c657a8a65060603c4539860c97170b8c4c88452939b09bc4e649539342254a5c4c86711051a364c88a4d05a62cf2236c68d08da167229bcb27154614da4c5cb270f2a262a4e6c9cd07210b4e44d82d28897112c28f40bf817e085a5c3c9af0c8215125c2c833101d13ce3bf8afa87932c9428d84f2822b04541e44b7f9eb60d2a3eac7d317c61f524a1c9431e952df659186db1462157237cc4370df12de63cb880e96eb03d408082f696e326340a34b698a2e2cc2578cb250a36210a461c64115e62da236acb23149a105c333cbf511ba0a3c21b82d280270ecc24e80128cc32c8c5fa88df149a))) (q (ReplayFast.packedGroup 6 0x260c5fc898086b7178c1ad47d98c0e124c34746cd8bb6111a22fc7f10d9911165408256887f127c32b4113822610fc222888e861b0ec416484ab061a16c41b389fc8117022c22f468997d622ca08ac34707560e6c08a834302022c5a133c8ed11de1a2413347678f761a52259c7f9086e260a238c39d09650de61bc847106cd13e6592849507be13e2394c831128d101e28d84068bcf09440ae872913962c8a0c0c7d903021f421acc59f0ece0d622bfc8c70eee15fa2b4c5e70ad11f962a484728aef15dc5924573956e1f944ad8a3f0ae50db615f837906d90be62ac86a305f110ae294851b08562142453c61713112276351844c9127244410d487195a22d5a125c6470c8a185c12588ed1311200628d8311100116ee59388e10b75216e37b86f08b9b0ec416389da8b5b26445ad43039d6e3b442e6850d0bb20c0c2d64721964e1c8427148598a52146c4664841906210720d2c2e1034920ee24b83df08f509f613e804b03b5025658e8355012a095a235c46b1171201e1cb8b268a1f143c5b44207840a081c2a447f5827604e43cc47ef87ca0f7c5918b251546236c4f247c584a2168436744c1823e1302167c2cf1ae2031c1518d4d16f635ca3dfc31511e1073e1ef81ce8f372d04591448d823e1232399ca1116450c8639987be82330c8408c466b825e19aa3c5c13d0f890d4e1a98b268437272410d45c18c4a1702398c71916a909d61ce82748e2720ec4da43d187a22c9a2a9cb45164513763988b22880b295c2a94319964e101426e409f8632027a19ac2e3066901fe061807e821f022c08741fd91de07f2378ca390fb101de18d80768b230ecc2c8426b8fea09aa372c2e112751b4e09087ee8d2f2d9c4dc466f803a00640f945f78046007c0f9436391de1c0a077c36304de24fa058c4eb154a023c454402f81de00bc058404d85f6013417843b7964e2b1c1db45d58baa17da32bc47316ee11f2305cb23138e2a9436c457f94aa15f22bdc60b164d157e4ae8a828aab22fc2be453f83320b8c24e84728a0b1b94369872889832c94378848d13c21532259c48b0a0911c612e8155042d11ae5d888b488d320245ef880488cb206c2b583630b1e178c32f4461811a117e1be834288b70ecc2a2426795de1e34133878a889f2c9c57788e713162ffc438442592d2093a04fc085013d0cd616482f086131c9c3c0866286073d4c7a1855712b2104c77142f9833211da17ac4eb09fa155214dc01700220d442908368848f04a4097846e84870ecc23f8b4d05f108d63128a088457152420d422393d2109210dc86308c107f63cd867c83db2c744cd8708830f271c591411b964a0b1c420411985362a5206cc38b03e501ae3c6845e807f00fc591405983da13ea01fc06b01b2134425984c109a614e429d8ba515e60164171889b11320f0c08c803f163a09b4047821d1122190408d818704da0464047821d1132226c1e1811b115221ac32082e304c623bc358824f0a8a113c1d9843b090607f417a82230781061e59282c7030e23bc2a288d7109601344914187878621aa08dc08f09221254592886b0782090c4f1828d07360d0a01fc059023623bc44d8899078600fc049867c807f1304268805917e2046c47783cf121a10ec4d589b1030e271c1d98263113622641e1806b01b212cc26985390a76086c570803f049e07f411584910e260f041378b1f04462c24255815d103e29ac2ad422b80d6134c259821b04c60364268890d09822b8401f824f03fa2fc447783cf07661ac417185390a762e94227848305ea088c1e041fd807a091c1e0418780b22fc408d88ef079e0ecc17184d109822e94579890d08760c0a0b1c08f1152079a08dc05915e6226c44c83c30e3d046644d88990786236c551886d0c8215141d9811902ba07ac58e811b11b6058a08dc617086e2a6408d8187046a024c19a8807132a205c412869703fa08ac5998373168a254208cc8db11362264320854510da2a8c1e182e302320c2446d854507662a8c136808f043a2244486865715c210ec1818257138e000c5a4430982c62c7208cc899113604620b1c5dd08ca2654303891d06fe234a08dc15d030e275208cc3c310d5016632084d3096601ac579845b113e2c740f5815d04da023c448821d09a214e429d885b0a8a260442483b3104e270c19f80810236095c1ee88bb006e037c0b18041023201642408b310956124418482c70a7e2c9423889c71466160c526855c88b72bcc47688ef151621aa21dc3790576200a1e2c07d03cd07c642c825683d709b44d1411785c611e204ac08b01c901ae486806b09a2130404a833111a6181c15a88db0f1a2bcc4f985a680d724cc08b809507ba1e3426884b309822e94579864113e620d427d84ff04ee0e5c2a283b3026207ac1718469105e01ac01f8549010a07c413186b306ca15fc16489bb110a0f120f8cb2507920b1c02f80e083d72bcc3c689f309fe0e5c26084d1012a2e94320854b106a1b042a28131135626c41d9881d0c420f7418181eb03e22c8c04a83dd0f1a2bcc5528a9907ee2d12035c37d00d60d0a1e2c607078907ae59189c703d50c0e592872d087507c624a8b25138e2c8a0f5c3fb1209079e2a483028263040c07a8802822f24cc58e4095812a045c04a899d09a212cc4c8808f067d045e4cd8b1c812b025447788ed0f1a) (q (ReplayFast.packedGroup 6 0x130c26a879701ea03b400688350c86031458e899b19860b944dc813102fa0f94591802b005a098426583d30e12206c32f83ad0bb610dc128898710c606bc4288031020103d606781ff0ebe1b8c13780fd04a9011e66182e5163a130c26a83e51a9a1e5c001801d0cde10842888d5f007619ec388865f0e9a1d1c2af403b9372365c0ff8d9f1b5609546d98209149d00c635186c6801b13540768047001a098441a8641033e2c8c01d80310fd22c74661899b0b2e0b944dc8131032e05f40da81c107a61c2440d83ad0bb610dc12880f510ea21e412d827f0619070626184d5019e1a6431e8694836b1904076800d07ca067c01d84cb008e1fa458e899b0062165c66182e5137204c441a879d1a9a05f4080849f14aa295c23b86a3036a35c421085111abe1d140e086990ace232c47e41c1963a2c8c06786d910362abc55986c8832f2c7432084c309aa0ecc33b89af020e15ac40d8d9703fe29cc6cf8dd51b562daa098cb1d0ce6167c2b5881b019d04061f28b2319860b944dc83df106a07fc6ea8dab0ade2a5207ac6890a590036076800d01661522076c3eb15c5034e164831c819f365c0ff8d9f1baa36ac6d98a95153a3722022c0ed15c6065c171819f0516067c1ef8b25032e0b8c1ee84c309aa132c1f289b90f3a375454a8101006a07fc0228831006a067c59182e307ba0f946a68797018a190c0148cd9019e03d422c86a316ea095442880d3145e331435c40f59a9a149423b83f90382074c0ea40458fd2169402282e3033e1fa42d28831006a2c8c6a6879707a60fe4351885104da226421b8a2f146223fc02380d301c61a944164045808a09b412a80f5020604c41c2c82909c109566d58d4d0a4a26e46cb81d51b3e14446d98d5f0c3e3722069cb230cca2824428897512cd033e6a680d3019e1822080c3df164a0f945888385033e00945888d4d01f62c7429289b916460f7c17184c309aa0f943cb825507be2c941ee84cb07ca1e5c200849d020211dc35182471b2e07fc6cf8dab1b6637246df82090c3d09566af8511084235cc3b4883501ee07fc59281d50dc619945a783690cbe1cfc12a438583fe0f743cb8045163a206c59183d3070901166d5819f05c600ec6a685251372365c0ea8d9f0a2236cc6af8dc9008a29cc07a810107ad0fe61078211037d0e161238437114a0e1212ac2c90aed091e58e899b0c662c8c504885115ce2bb40dec3f908c9065e1ef80ed048e33640a089b915c61e746a6852504aa130c26a8dd5152a230426a84b709862c9466c814113722c440ff8197106a00d41ee83e50f2e36ac37182a5037a2c8c351826d0c3e37246d98d9f1b2e199442882110cbe071c0b487590c3a267404541bd9b5606f46cb85831b3e18746d9838b1b9123066af851108420c7c6b88d73198a2304312883500420a9428181310bf523062e781f3164a130c26a83e50f2e2c8c51788c10f2e07fc37148c180e20b240ff81d50aee1cfc38846b9882a252a30fcdbf0716082c30f424792ba1e7412a8dd5152a091a1b9cb2507ca353444a8b1d19860b942888b231abe1c4451787470e9a0fca152c0f502060dca123c0ed15c6130c26a84cb01661e5c17081ff008e2c94371810701da19046d5800d10620f741f28d4d03ce1ac45918b1d0516091c38986b9059223042bb8685135628ac58f854b15ce0a941848a2291832c744188b251a9a15dc51785cf084214446af856f0b3e1d2c4718b4f14451ae608382f100e212740f98d5f15d1091e6a6849f11fa11dc351846b048e230447185cf1b9210846d985111b3e357c6cb874d169d15be58e8b250aee28bc51884930c821ae434a865f0ade37046e48db31b3e07b46cb41bd8422083c0de495d93720b9466186e501da2b8a1d7c2c916790ea66b38afa84ab09540a083b119b1095607683dd13721e741018ae31baa2a544ae803504aa257407680b30406079a12ac6b104a9097e31c8b4b04a109563cb81ff07be2c94591826d10620ecc26583e51a9a0ebc1d48b730c8209541088665037e259c351885084ab36ac6a685251372365c0ea8d9f0a2236cc6af8dc9093a36fc6e0825f08ee0954240496799b228c4517865f0f3218ec662894a92bb0ec458843858bb60e124adcdd51605074e0e989b690a32144591479d83fe375452e4505823e048c093879d0a0915d61f283df0ae9254e24f8656898f13cc59243158a520c542638a5091bf237c2c3454f8a9e2c8a4a8cb2509462d924a6cdb71b99251e026888c927f29d455442af907a0aba49dc3e307c2152401482cc8eeb35c46b987750ef62cca1ecc11d051e0f62297c52f16450cf6551833c902320ac408492b890a0f3243ec82515ca21f248ec8dd15b1246e2948172922b0fdc5998a9b1531244e0c0865e920b181c4d248f18a36244a203c407164d14be0ae852f17fe15721edca310dd60f6a470cb270a360c622cec65f0b3a2c4a46bc8dd07b11f2657789928e2f226c14846df9036266c38786df0b260e9c38b81830bb61ecc43486f8838b2c9443b81f903ee0af205ec0bd019207121adc81b06b515e6592849f093a15e443b86b30f911f7612d870d0bfa1f72119c2330439233e593851d06310ade15082b69127094421b88928db71b6c38b44a5894a0b5a466cad11711231e73889ed0b85223e495857490a315645e7855c8bc7) (ReplayFast.packedGroup 6 0x3f201dc72702022cca015c03319b205044dc879d001a3534015803319b205044dc879d162200346a6879700762bcc11a8cc512961e5c41a8af309fe27cc27d874d0e9612746788cef02661aac3568641018a207409a87f50e82188429d84cf097e066400780a7136203541d9849d024a000457182e10092164400982cd03162c8a06ac25104c61524009847908762c8c32f86a30902105414385551665029e3cb8af313e6190427f85390a76133c25f8835055e097c079800111a62b8c170828d090611e2015cd5f0a220c7c2108cc51ae606bc38e871900561cec06a88351ae618940cb8b23089a1e5c504819f1266266c18880a712fa17fc21b40a7814e21a46b881b103660c8415581cb10b106be40d86251241067e3cb873d0e21065e3cb87c30e7a1c420c5c65f0cd215da01dc199001a00ea0bec99b0c662bbc21a843312f5041e6e6858b1b6d040655e8500816726ac18440af8096127417840338f2e02bc5928033198a0b944dc879d03fe1b8c6ea8a951b56080c41a800f163a00346a683b10a92079c320800106360b040838af3097e0404062886b016601c42ff81f30cc610843d685111b2e357c6cf8053123d041e59286e303ce0b0418d854907621bd46a68525087e195c24e84910932357c288842103aa35c46b9876903de1994281818b00e20aa4340842a81b714a4280405384da29cc01b861e808b0a84018403b801e0694098801515c500ce1018201107a02bc592800d1a9a1e5c0be8af3097e133c4938dd516361c7454a8d970a7614e40ff8dab0dc600cc0ff8dab1b2e353415185a50e961cf46af8d7307622dcc6b3810703aa2bec2888d9f051636cc5718dc905820b4c2554033833e05f40cb8797107a2bcc493871907b202bc5928b1b03fe1bd44278acd0bfe1f6c11686e31b56189406288250a7214ec6cb8dd5152a1c7426784b1097e194c34c869b19860a1417289b91b3e033c6d9801d1b9200ec0228a5b00660eac1bb8ae301b6014a0cbc5ff0c4a20f434a80af164a20f43cb817d15e6249c312892f018a20942ff86f5163607fc3ed884f045a2b340cb8a550e921a6c59989ab0d29065e6ea8a950e3a00341d989ab16662dcc0cb8741093a100423c8b230d462c7c464419796e607fc6a682a31abe1d5c6b382270452075428882e50516266c66189450cb6065a0cfc6b300022b8c3728cc305ca26e42928d9f03aa36cc2888dc91abe0ec45b9849d08f2120c17f8400832f0f74457417d815e2c9400681ff032e05f441e862510362de20cbcdd5152a065c2a4843e832f20f40cb8797090e353415181af0a52297c0cf81311abe359c0ea8b73051614420d7c83d0dea1f4434082a9033204c20cbcd4d0e3a065c66182e50a4a075428881311abd065e37a83c50dca000435983c1109e14a452f418b8136152437281e706a2065c160852906e2062c1c1848b146d065e1278351152105f640d8797015e2c940ff883d0dea003438e844d0d462c8c4cd81970bfe176c3ed866b0f621ed40be870c832f2c8c38d86b30cd2000443183c5048d05f6434854e826312743f240a587620294160829a81670ae44fb81030b1902be05980af033e1c740808831001a1e5c2438352821b0b9428841018f2e2bcc1a2864081f72dcc39240b38402080c2a480b310660b94662862504060804661800d0f2e0a2c127800105861c9424a8af3099e031423c829f0cba194c32d86590d460f74458886b0bfe19f44b883b10ecd03b640d85e9156e1e2a06ac83115e6011a062c79715e6202a059c9b90f3a35340598d5f0a221084076800f0cde17dc06280d481eb0a940f940ed85be0b8457140d58c8220c43cb841b15e612fc267861113e615144888367099903164d7851b058e0c7406289af0c91031611585d3099e03fc07340b38b9a0b7c1708ae2801f003c00b8ae2808f18cc58040459b7e296c106833f021a0d02015c74d0e7e357c6b98ae8801b00341ef8b24801b1e5c00681ff0dc5003601580ed001a33640a089b90f3a190441a804503fe2c8c0cf8b11006a336426184b709aa0f946a6879707f2199422e86a3041e084c10881c7005a011c00e802301660ecc4b3885110da1422059ccd90282001405384210a22041c0248d5e808f05046a680a7082a10841768511198a357c0f081dd03a21fa406a83488063008c00e8508805b2c8c4348a2f10a100ae076800d19b205044dc879d162200d432088351a9a149426184d50f2e365c0ff826d1b3e37546d586e3152a067c6d9803b03aa372400e80050a2236fc3d180cf1abe082c3cc859f037e071c176845d03a2331424d83b3020d0036076800d018a330c17289b90f3a2c8c1ef8dd5152a2c7407b80fb0c8600940158261098613543cb899b008e03d42c780cf07a608d40168685135e25cc1b48703075d00b601689110d9a2dba016c0ed001a031458e80f50b1e330c17289b90f3a2c8c015802501f603dc6ea8a9507be011c067867b0cbe1e5c40d83d3133600b400884c309aa02cc1b4836f01fa0b2401885db0c521fcc1b381f304fe10841b9849280632c8c1ef80ed04c2132c1f2825110c615dc018885081eb03b4006802b018a009407d80f71baa2a5466182e513721e741ef8b23008e2c744cd8029005a065c076800d018a2c744cd8cc305ca26e46ea8a9501ee03ec32180250056))))) (q (q (q (ReplayFast.packedGroup 6 0x474593814b0286069c4858479090622d43028bbd0bf21a443df81750a3623cc41484a706f60a3436180070d7d12b64e38b2704c2126a1b6c51b06d9129616e87970a36083a250c71b0ea9126e188851b15c6083a24cc60707662efc28d82c7137512361f289c7164e125432b8b7311c111f64e383e508fa283450988310fa21e5c243cb270a36103a23ec47d138e0f5223ec9c703fe2c9a23dcb03029d11c638d886088cb14740ff820e888f2bcc066443f90da264445c442b8fe21592211c62d137d10866d58ab4880320c43e843078c82108a11dc497060d08e63208795100908de575823b047208dc11e83f7014d05060a08afb14ce275c2f943f98522359c53381971a9a17ca0c5c5b303150a6e1b283730b6a0a2c14d43db892a15e21ecc9c712290f1609384c083430a440d043bb9d2a29a21dcce9516710eb674a85c4806725b401943ab92da39fa1d0c95700650e764ab8e7e8723372c500438d9b962a52167c2cf1b450e0e1678da480170b3c00540c7818e368a1b9c0c71b490d96063800a86c3252c2d7435b929617c21a6c94b1b410b96172852486930b941a64141828214921a3c6df163906be51281ae867f21c4592424b84962c9a0eac78903a904d609a8b26864318e43e2431f824e1232080caef12c9034e43c80d2803f007c080431b8136241218ac3db16490c361ad8b1c82a32acc0a842e7824a16ea138c27108e1045608a8b2685af274428242d58bfe1e4c30c42b992222e1a154c89911ca086a150cdd51605062e2da818a85372c0c4ff418b831627fa148c14106990a2e6d58535129906b638c83f48357266c31985e281d306b40d580e8850f228c4558452850b023c27e826884fb0a0c1dc84a484d3080445442658de61f420a6c1eb04da055412b8355029907960f289c484bf22d445983dd04c909560ae80930f6e0e42123c6b30e21056e325847d08ea127c0ad422d935e114a115cec30f41066e0cd8b26845320345e5880e844f2c8c55289c70c16096c5f5885e843f1e04409881083072c742c9818284271e044198664842335c46b9866f0ef22402107c4fd022a00fc1ef84e8841b29bc738860e8417023c44842098772128416b41dd8c8220c40ff8aef09a61e5c1718345100a106c38c8b25158e1bd4427843683ab1c644f74171964a0b0c0b841d3935e0aba0e8c8690ae20dfa0e6c199107507267948f2f0bda2bcc2d541c18dee1bd40dfc95f15e106d659283e1108506ce59186d70cf106a6496888e833f190c402419d862223c20cdc3df119d053e0198e5d12ad00ae01588211a99053601b80ea81bb226c35b402b80562c9c577869700560a8c0a6814119b22c9c1728cc30cb6193432e8659029e0b1c59280dd03361c6c38b419b964e0d9404088ed0d19053e24e804b07620bc4171852b08661adc4768080829b357c6b38afb1ae6066c59382e51986193432e8825029a35cc6b8877b164e23b44c28981135607241dd857a829b050466c82e51986196432e864d01ba1acc3ca84fa81bb23bc3cf86190d0a2612040c3c310d501de160814c8057053c34b82a3104203746af8d6715f6037403b82e51986050466c83b11ae635c40fa81ef0cb619341718b9105be1adc03e83c50d6209a40408af3074213f401540818dca01f424283b103de11ec3518b230b5a13f40154077828233646b98d7103ea067424f8499092a2c940cf800106360fac05282c100ee20f437a814119b219bc2fb81ef076206cc6b882e5198609bc40d8b3f10ce06bc081887303e613d42458089010211340d48216833b0b94661814119b207bc2fb866f033a0ec418d83eb058201dc32b82f10a7214ec07f887306e106760da82bb03e6067432b83ed078906d60a08cd907620b9466182f101fe06d41f683c4836b050466c83b10cae14e429d89a6835f0dc40d7858c836714e44398b3f06e2163443381af8c0e14a43e8419f85ca330c0a08cd910361b9403e8ae309fa058a0cec14119b2026c1728cc30dca14e429d838310360c441e28ae30112234c25688a881bb050466c80dd0762012c160849d029b0b7c17840dd85ca330c0a08cd9103601f40cc826f0dca0f145718485029a06740e681c701ba0e4427e414f835e239434b82e51986196432e864d033e26bc0a788e711ca23ac34b82e5198625e40d9414f93061acc0a741b1836209f20a7c2e5198620d44d7864d0ca6249c302814f0d2906ce5938af30cb6193440d87fd0ff61f1414881b309fa243459341b38366023c59381ff06c2273459286ef0bcd06ce37186ef164a2e241ef87ec835f1a5c1728cc30cba19344d7898515e6261c17183cf0ff62c9c3928b250dc62c9c0ff83d4833f26bc47484470ff626120cbcd5f0a860ea20c5c75d160504d647584fd022904ce5798984822b138c5d2838c817b055405e821e8203006401089bc81fb29d42f840f58d7a36aa079c3151375039640b8825166503560268256819f223421740a7938e01aa029c3b3110e246407240338b7e39c473e402b8bee19bc047831106ce0d0c1a38115073a143c3f980f4801f146c173400d9a9a00340198cd9028226e4292879d001e2c4441a802b1b2e07fc1018d9f1baa36ac6d98a9503aa372428887a310fe357c450894b198a18940cc8053003a001406784930b3e18ec16a86930766181c09884bf099e) (ReplayFast.packedGroup 6 0x2d7421f84dd0dfe1f3412d8669117e22f40a1822910262ccc55e857283d32c8c4368ab7144211cc26e832e82a72c9c24e8ba515e62c8c4368ab7164a06643c08af705ba054c57989910e62161a0a9c2e302a622644858732839f1e04419827682d71ee42a540a5814a05ac5778af3164a2c9c1ef81a512a20d4a0b5cb1d163502963688b1d103624cc593861d03322bcc591816b08260f4c22a8f291cba18cc2df8f5b19860d246a682e506e63e141b28dd51d8614d45a786f510621d343a08ad503d21d3437a8b270622073c05284b3054e162c1648578839f0ec40258199164e2c8c3a08ad50e9a20c437a8b1d10360f4c661834906ca0dcc2da8e5d0796266c7ad8f85093a18cc145817f160627741d081cf1d5e102c0f68eeb04ce146c27385a31ce22852133c2e10c6907b623986d50e4a288412d83e50dc20cd41f941e999b21f0c50f869f03da27740e784a104ce3abc79d8eeb1ce20ac20e7cb1d133606642f48ab70c6221b40b0872304b6073c0f4853f113a10fa30ecb1d0c661e0450442678bda099a30ac9ab131e260a305cec30c1516e655e89610b710fbe1d980cc82e704a400d89dd051205cc1f7837d012314a4048460b8c2a12b476745999d86171c20944ad895a0ee22b2c01b02522ac455e8172883702741be88d283b70c245a18692827b36cc1a681db157104ee6e087f11b7d04be011802113d904a6094812f13b9006e09d813d13b9006600c801b13d9092e09f8b2715de1e343a8874b0496201209fc13f03fe106a273cf291d86104c597447388e628841f2802c8837167c20d8b25042612740cc813f16e611cc51083e50ac9106e0cc813f16e6106a133c0070622146c1ef860b0b32139a0a8c99902a108ae7c2822b08120c8c0e4415f9d0e2ac40c78266820f0dcc083895a82af057c0ab88ae8c1f183420ac41506b516ce7a58f4d1286219452086a086af1eb41ab452386220d9c46944a58fc6148a21ecb25058e3cf41b3880310521f3c7758901159d10764ac8f851509099e55f87d682e305c431141db8bee22820d9c4970332076a09fc13f04ce183c59284f315ee14844c88311081a0f4c2d08333051e094421b8b3d08a60ecc3b2413f84ce21b424e8199132210f4133860f164a0c444368ab7027e0f9442f821315ee197c12d81b30b42129209fc199113a0c9c09f8af70cd2107221ec15f02ae22bc3538a20864f066429f889d0b59099e13385770f1a2bbc3a584fa84cf12742cf83110c1e2c941938a4d04ce0f9420e426786222c94133861c864f187c7618cc506920d9429a8dab0b6e183c58e8d4d05ca0dcc145843d1e520fb41f281990622104c73887811dd63abc5928641042620cc20e865f0d4629245238beb08ee02cc2d982e30a92397451a80850b7a170c20585c70a1a18945528aef0972156c13b8983064e0fa447b46259cba3d6c2098e711d5e3e1459689591dc63b3c2d18a151baa2c0a21ec199113a183c59282130c160c4427e843c84cf1904133461f8c1e2c84592461d89fa10f230cc66d02a20fea20ec2130f0220cc20e461391a208b2307c3110a36083a304c64108b517d6409882b0fbe16022f8c2e50da235322f6c6a31075179e41c867086bb23441ae44a5851e1292186cb23139606ca0bfc7810fc605fc18645c5965615aa2dfc7810c6616fa059c9b1016516ce591825b02e616cc42f4565964a00b4591865f0db21c3412d8bcf0dda1d0c2b2441d96461b64016891b083916fe3a8881b0e96203a059c67f01650dee1068eb68363359c1bd416b95ce2bb44cd8633037905160b581b1028916ee04f81e684931e3457782488b6714a420e45af9cba16322d5caf5077116a6591886d1031166627586d88b2f2c541dd458d9cca16322c7cab9165516361d584b0830b061437343039d5e0c0a133caa504ce068a2c5c1a50c5515ee593851b07be139a2bcc3e507e50cee5558f5b067515de0ff83d4846b08d441a8cc50c26353417244cb87f2357c66c8b1d19861a7c28984ca8ae31e4450c456f8aae3bac4ac43bb90ae0eea2b5c41f1409159e32088608abf023c4444555914e2c9a292c2e3076625fa288c2e3133a2602284c28b1b2e1d72282c49d0cad140e732839c863f048c08f8669063d0dae1b58b9706e113fe313890289eb2bbc18342ef9cce0bba1e3c83104710c4e56383c6861f0c4c18740cb85c6260a05fc0cb017d13a61ad8ab5108e26ca271c655164d132e55c8d731ae233642cc84a089833d2c5208f4c897f146c39644b7895a0eb20cbc2e5032e3532259c2c70a4e0ec450343f99abe0fe2258c3bb095b39c473c44a78c821f22252c4370f5e0942073c0e70c82111a250cab9108a0d3224cc7190b5112363498701151105ee56d8b2482f305ec0bc840085cb0b9457d8a6713ae043223ecab5166910762758aa509c50e1e5958a05071a0e0620f842086f71dfc57d431d8a9217320f1c61d0bea18741c0838703c50b0e593851b081e20c4333429f904210720d3c437035505d628d82c70639052e1888464800f001c23e89c707620b1c593851b0c0e18144dd4007800e19a42ff847c823b116c4dd4007938e2c9c130800705be126a003c3e51392272c4e38b2708fa282c24a848d15e6284c25087f9023a126444d8311019a1294259898f144e151429d8539095a0b0c14f83dd163a)) (q (ReplayFast.packedGroup 6 0x3360d08afa813f004c06783d3055223fc04f84710571027e0698013019e0aa41e988ff04922c9c0cc80a315da033406d89af106a027c270846d0c0210dc36780e707ca06a4089822c81cf004c0678249164e034c5798505040e14840734113850e22b4428409f8026033c0698249164e027c1f583ed0b75027e00980cf093a2bcc0698249164e066404f844d040a051206dcaf307be106428e820701cd034e00980cf05520f4c47f8249164e06643f0860315961e044188ad10d6609442fe85011382096c32f886910ee15d4234880f15e61eac3d3889d0a9d033e00980d3019e19045c388e511d20aca067caef15e6033a069c0130f0219040898013164a113c1ef88310f0206640518aed15e617b429f80d30e361d1c38c874d0e8224443788883045a063c294898f0e4e15f4163883681a7004c592844f07be2bcc29f80db0c8203340e986d115da20c4302890d0f021f8479e80a31dd61c444aa880f198a204c2f8815f1ce239746ea85351b56353415183650b6e0f2c1b9828b16060e8450a856d1f0a0f7c75785a301a62bd473c8e65001a0d5c18c4113970e2394474809881a73d6c02583df033217b409f853f039a122c79480d306062adc43688d113221c1c3738169122e096c3db87fe81a73d2c069811304f6077c14981b30fce216a0a1c64110661aea09fc5150506082204fc199093a1f9404f40e795e62bbc18c40db9322184a066caef164e2bcc06640d3928613041408440819f2c9c59283df033606940b840cd8b7e04fa065caef130210cc47686b2814b20c40be40998d660fd202bc94309820b2c2d9401380262bbc0098099014a015c0cc841907be069416f849a8133026459140b384ae0afc06740a595e6004c01f8b2301330c1c3c687bd03fa23544f983970aa9017e05089ba80af2c94591801315de2a940d188ed0c8223bc59b40138da22c9c02b801306221192009cdd51cba353415183651b5614d42db83cb0f02004c593805707be146c7c280a51d862c8c794809919b220cc0a0837305162c0c1d080b31d5e104c02f840b0b8e16347678ee305fa033405984131d8639746ea8d4d0546029402b8013013233640a0837305162c0c7578b2707be017c2c68ecf1dc60c4473288331e521e0410981731ce2375415183651b5614d42db83cb02820dcc1458b0307423abc2058ec30826171c17e8e7915ea1e841928f5b0195033679e88430dee1294066800310ca3d6c2b78714819b2c9c1ef849707920c4441986410a363e147ad843c81973bac11540b3814a015c0098099164e2c8c1ef832710662c9c32082c70a360c442bd8333100620a4347868b0ca2092a04ccb2703320f7c28d804b0dca0ec413e817511c20c4403b88010b2a15ec26681e309da0ddc196894502da0264066823a80272c9c02b80130622119202fcb27001a121a009c0130f022c9c579805707be146c24b8199014a0b1c3208833039e202c7ad805f1e522c9c77584131d863abc6ea8e5d1a9a0a8c1b28dab0a6a16dc1e5878115e608d41b9828b16060e8420585c70a1a20cc320880b06220f7c7c28213016605cc732858d1d9e3b8c4ac8557039210243d08af51ce239e202fc84307921bdc5938311042a1eb43ed86071052148c1f48b0480272c9c4c883110f022bcc02b83df0a36125c0cc80a5058e190458d81cf05ba2bdc5918ab710da004c591886d156e2c9c3c08af310661904405881d06220f7c003855301a6242c0b584668027088c4a8801305c6032c2a483ef0876200c042805f06560382009c90b0026111c0c4843681a720cc320899115e6146c17180cb01ce18544d88607061103360e1827b0901028e573815080af2c9c2bb805680ef122c13a405780ae2c9c0518311014a39745928eaf1baa084c3c0883302e63d6c7758d4d05460d9429a8dab0b6e0f2c24e8b2706223e1473885c30816139c2d18a1516060a2c1b9814119b213f403e804b0dca0ec44bb807715c5015e59380a3164a3cec2bb8e5d164e19047758ba515e6104c7578b2308aa3ca46a682a306ca3e146ea8ec31b5614d43c088330b6e08d440583cb06e60a2c58183a10816171c28685d9016616347678ee312b2155c7a18f531eb6015a059c781164e003420787ad01b5028e59380b30a4226440a98b23164a066424e80a305c6226444d8a210b52177c46e82b5062212ba051c49d164e02cc290899102a62c8c4368ab7164a066405280cd15da2b9c06983e50aa6050c0a980b3164e148406983ed05c2081c2a48351022a028c4698332828728840f482f916b6153c3f185f9145a057435085690a8207942fa40d3893a2c9c32b8207063103363c08b270a4226443208b2310da054446182dd07de237c0668615136218641868a1904c2050c19385ad116e1214523818f01462ccc2dc836e81672bdc0a98b2310da2adc5928199093a02cc17188991136288439940b3893a2bdc4198b25042626440a98199164e07a4170827715da2b9c0f6844d07ca0fb42428351164621b455b855310661e044c88641033202940e0824711b202cc4c3852913562992059c8331322190446c86d3130e0b2406983b30166076c1b4424796460f4c57b87810426190435982471242092c12886cf1382099a13bcaf70c82250446c8b3684cf141c5ac41db8c0e076a0f6c78113222c8c4368ab70d46) (q (ReplayFast.packedGroup 6 0xd246cb83051cba37541e580c7164600946a682e50eba2c0c1d08005164a1bd458e80dd00ea3ca46d58d9f1b663b0c7ad809303321dfc419899b09fa0f44188841309ca14a41f280c11d5e21b40b5849d047a281450f875b0762012c09c83b110fe20cc58e8633133604dc001875f0dfa2d441b388fb057603e40d787fb0a5504e654e88e30cbe04e40f081f710f614b422e858282d739747328cc30692365c06382e50eba2c0c1d58b23164a115479d86f5163a037403a8ec31dd6104c18283cb074212dc0f684ad1b56367c6d980c11d5e20cc319899b1ce203c40f28ab50252287c1d8804b027205ac0c08571106619d43fd818082d70ec409482890cbe026c1be881f06e104e659286f505c6019c489887a81832c9422a8f3b1dd6397420581ed0b1a28141c5875b0512168c7388a148127330c72e8dd516462c9458e86f5004a037403a8ec31e520d246cb83050796031c0cb875d16060e841498e65075612dc59284551e763bac209824d03d901d615488cc80bb208420b82bf0df100f60688d4c804b20c458e863313360a7c3878067133e20c458e86331336164c526829f1042060c012806710ce075c4e0825a804b1d8c36d4005800a2bbc38e83c6800b009458e8b23164a001402e8521062228c413f899b15de18cc21a82d701ba20d420d830307860e5c2018263079e14ac3048817104a24ac4d589b109e20f6401e8a470ede29542be83150b622a1a02ecb25138e266c5778633086a06ac473889b079e05bc4f389ad13522a6c592885300ba152a012cb23164a2c74002813b04fe04e427e8aef1eb6115479d86331dd6397466183491b2e0c140638dab0f2a13cc563894d1d5e16f473883231e5235341728d9f1b662d8c1d08a150816375450282b11cca39e4012899b15de18cc21a8074804b3b0c209856312b208b47658eb701e22bd434f88330c360d6c00c828908be33641b3809b011a01cc06040058126091c66183491b2e0c1472e8b1d01262c8c27e816b1baa0f2c79483cd07da148420983111d86266c5778633086a3d6c59284551e763bac0638d5f032e0a1c6cf875d1a9a2c0c08683a101ba20d473883c30102100c35a8a1504c623bc40b882508ae24ac2a483cf0c12147c27889ab136215b4001866f107e0f642e38b2b148e14342ec802502ba001410c868502e5091e1e683ed164a2c8c4e38b1d13362bbc319843501ba20d41e180810806249c24e826311de1d343a3892b0a920f3c0248591135626c4547416b964a2b144cd863311ce05bc57789c715322a6c1e789a9135a152c0e280e5163e291c2bf8a5504b605ac2ea81a681272c945638795163a266c5778633086a1bd438f884e80eb180c35983c680bb29540724055963a1a7c66c8cc31b3e033426540299a9a033c6cb8246804b3ca459289c708aa3cec72e82c5074a096c757875b056228142b18e6512b239e45148af51ea61d3c3b58f2f064900161f684d7098a2c744cd84fd0c862c8c4cb821900ea024c04380550dfa152424286a308b200a401281c7019200144e384ff065629b412d865f0821001647e805d04ae148c002843b0fb10cae4d785fa864f397407884ac864b2c9479d84550f490c8e0808b1c86330e7425840ef84a2219c37786f0817b2c9c1ff8b1c80ab01d458e80bd00aa111407743138f2a0b72186cec303da104a078ce71071a1e3c0784307862202341be8340860b031c0d44275906206ac0d3806704e90c0e49880dd072d0a1e58e83bc849b365c1a480c7032e1d746d58d9f1b66357c6a6810d049a39c450a82931cca39e414384ac85cf2854140c5970502168a165caef0f2a20c43468611100a1c641cb42bf963a18b42e842b39ce22852158c5a3077604bc00c8a7314090a9e440851f154d0a4e6cb81971b3e357c6a6810d04790a1e078827d15e90a0e42a84b68503365c0978019003629cc2e7847c8423365c1088ab5166a1d6c1c5877084fb04bc00d8b2884f704bc00d85ce84ef2d8c1c0839084eb1c64493424d96c60e2c1264267938e1a32126cb6307221d6c4d98ab483bf07540ef4247847a091c2e2884501b5092e0e785eb08aa3cf2124c3df0339091e2b5823d9b5636cc5028b53070d065e1a4819684772c9c476859a83b73d0416d8f5503b5078e76184130b8e078a0f4c1cf1e5e066c0e981e8845b28a47a9834b0b9222042868f2f03aa3d041fe41fb831207ea10ac5970ac5079658a8e650b3239e42868af50bb2182c0f2420992b22c3419c85eb1519027e04f8b2283c714340f141df8346077a103c77f075108160be82da83f705f417540cd8efe03320f6c5c70ac6143420e41e5833625640f282ea83d33d4c16d834b02f9079644b817c83c7158c0f141cd9e5e07320f1c5d912b2068c51481df85b63d4c0edc34b0341075619185e083a70c8c7a241cf8aae17820e6c5571e8907267688ee483873b3c2e541b386ca16da005c00b0b6d06a61b285b4834b002c2da41a39f0617ba0d0cf830a31066e7c285ee83133e1429e417d9f0a14620bac97f03f626020b9c09305d105c65778b26816702cc592416b82460f120afc5e71645054e1828b2682a318b41b1414586262c9209fc24d047a23143f5842d08dd04d641a81d48243239c09a40778a7201da089c577164d039e46e842281b7033c1b040d382420b9a067c2e50699) (ReplayFast.packedGroup 6 0x1c945928f3b08aa01746a6800d05ca39943ae895b07560e84141808d19860d246cb83051cba001402a8b271baa0f2c0638025164607fc58e8b730e4a2c9402e8d4d05ca1d744ad83a1001a39941d582831b56367c6d984551e763bac7388633133601d424e8f5b0a0a3ca41f284c309aa0c340f280f9064e3a147438683020223141d887f3051219d406080e4811b09347ad830d1e51009603a8055164e3abc66183491b2e0c1472e80051baa0f2c0ff8dab018e2c8c0468d5f032e00946cf875d12b635340068db3074216340868e65081639c473c809108263b0c2b181c31d5e3adc0d583391eb63bac115408d9646023459284551e76001402a8b2700ea104c7578cc30692365c1828e5d1baa0f2c76180c71dd6032c6a6800d05ca39943ae895b07560c641d082830386158c4ac83390bb23d6c34380a481970094591408d893a001402a8b2716e639c403a831108263abc66183491b2e0c1472e8dd507962c7431981ff1b56080c1008b811d86031c5918797058e15ec1ef851b063a2bcc7758cd90d3e050c0668d4d001a367c3ae895b0efe287c08080db074228542c680f10816070c2b18eb712b23b2c04684551eb63ca409b408d90663bac59383111cba3cf427c83c9128e0ecc3e08f5b02d63d343c187711486124c1be808d06362b845874055963a2c8c002879700aa236c3198aef1282032c2698725098d032e57780d30e3e039c2ff4055964600143cb8b1d00aa18cc57780cb164a271c09a8b2301962c944e38b1d0c6600140ff82ca826b0e6456382cb13b2132426984d916e618f44a9814481973abc66183491b2e0c1472e8dd50796031c58e8aef0c6600143cb854b10423534172875d16060e842058e71142a367c03a8b2300aa266c24a84b31b5620c41a288d51b66249c0a88f5b05621c641cb852b026a17346af8f29021a3bac0ed4055963a189c34f8cd91d5e266c03a8cc30692365c18280c7164600143cb8e5d15de03742e08d4d00aa287c52585bd1eb637541fa81ad00522c0c73883971cca16341d08a15096e39e477580cb03ba05e45918aef026905e60de8f2882a3080410184d309b21f92080ccc3163a336434f835a814b066c1a581fb15e6081203acb23163a029403a8005163a2c8c052844f0f2e18cc4cd80fb15e609d4474890f130a070449b817880eb2c9403a40a5963a266c59180050f2e07fc5938aef11ce015c49b83ce8123365c57a827d01e1015e59381510aa100165918b1d000a2c9c02b881b0f1a1264052809080af00145938b1d0c66015c4e382ca80af397466183491b2e0c140638b1d000a2c9c0808d4d05ca1d742de8d9f0f2a2bbc31988310d82113c4cd84351dd6015c5928f3d096612541638dab1b66375446a8afd0e3e2c0c7ad80cb04c60e8c1d082e3096a17347388f2907c2357c149824d142a242c086828303c6076c432886d0bba123a09ac267164d015e58e8005164e18cc577899b1cba330c1a48cd90d3e03740808d4d05ca287c0678373149606a42de81351b2e036c21a8081164e39c44cd8aef0c6610d477588350f2a037409a81e11d5e113c0e98e5d024623bc1d183cf0a5618247ad89b11e52077c5928f3d092a0b1c3dd804d105a015c34c8a9d16c60e8450a840b03c60a042d18dab02fe0a220efc1df164d04d659387950c662bbc40d823b026a29141cb85db15b9078659388db11ae14da0efc9c7076d076e79e8e5d03c606f4108878e837b3b0c20985630b8e256419c8f3d164a078c0de8f4b1e9a1e0c0f0874e83a72a7c524887c837b3cbc0e981df049611540d18f3d03b5064e7428e870d0604fc216830b166505fe293809d06fa27ec52c86a882a32ffc26f40bd85261e3a048cb270f0e10dc0a885fe800b00140488b230dba02f45798aef03d22c94518817f0ab60f9427e84e482ff0c4457984eb131a103429487811062064a048c005017a02440bf81bd15de0f520decb2516462bb45738b1d13361e04568892507a614040de84371126063c5f58589116506f6492878107a6224c280818f141d05fe05e8af315de0f7c4704091817a2bbc0898005017a2bbc57981e917963d6c5768ae701220f9427e84e481232c94009883102fe277472e8cc30692065c1b981a916460c440d785bd0826115479d8ec31e523bac0488dd51605024604883a11d5e102c0f685a31ce22852048cb25106205fc5918b1d133606f41e9881b0bd218bc55b886d0e6e151c14781610aa615644528453132a096c112837f03f2024418441bd837a2c720f4c3df11c107862258af483af2b4437a88310fb906be35e828a83573b0c20982ac817b001458e80479062011a002c0bd163a00143198af3030617743c985ff11ba0ba20c1c0dd0c6605bc093c12711b224c20b7c867013102f65918005007e2e940b78487164a115479d81131b56104c7618eaf19860d246cb83051cba37541e58eeb1eb62bcc06380bd1ce235341728d9f0eba36cc58183a1142a102c15885c70ac6256419c85d903360b6c0be834b1ea628a4794416f800a2c745d2803f15e609d41ea8603090e2c920b5cb2b1d860e1c0788e650c161d3c104413988262be209bc5c9110214340f440f990da2ab451682f88183295c38940938fe21dca03ac6f501ba01d2002c00507be0672002c0050126044a02ec86d163a266c02e40939986)))) (q (q (ReplayFast.packedGroup 6 0x152c40e86d11a9a0a8c6ea82350536357c1c1828b160614d40238cc51b56043409e8a05006602b42098ec31dd600ec75784ef1ce2143458a83bb00ba25640e780f903be39740be878f02022a8404540a383b60fea045c1c3039900960128b2280d71e043f9810f0a521f9c2804025813e00b436886e51a9a357c0238cc5021a1e0411a88d500160c4403b85351b56375405183d300ca00940068a0505ee2a4c2428641042635c46b981ef136613f4207803b03ea07740454025805a002c3c0809f11aa0f4c0328dd50da202b411a80251e7611540518eeb1abe0e0c1458b031a9a0a8c14d84131d8620c40198e71162a034c32082130182062401d89dd1d5e39740ea4065938e2b1c1cb806a804b028c1d886f5062220c43c0851b058e13341b486070cc6100450d8a1714062b340c781d10e1a0564320859f0d2a1d5c4d587770611002e592851b07be0c440058af315de0aaa005cb23013e00b436880ad0622019438e871b0e32052c6ea8dab0a6a2c9428d8781046a03841ef8e5d1abe0e0c1458b030a06002c1e58033008e331477584f9037e02ec79e84131d8635344188025013e00b436880ad0622019438e871b0e32052c6ea8dab0a6a2c9428d8781046a038472e8d5f07060a2c581850300160f2c0198eeb09f206fc05d82c703823cf42098ec310620ec42ca836913da181c07387db0fc61dc40af805d12b20ce42ec80f903be05f40808a291e51009666c81bd1ce21e3c069819b004a21b455b80a6804b3abc2c681d5030a04bc095802483370b1c28d83110ee2219425f837d0b3e0ecc1c2415f8b1a3abc14781ec829713e40df80bb164a0b1c24a81c10a360f7c4188781007e0e5c226860916461a8c03880b306d21b2c55280030c0e1f8c0af8a7d08010386006820e810b25640e180ec80cb02b4592851b06221e045a78955037e13e416380bb0ace2bcc5778725080e05ac02a808500c201941b688d306520382056c02d02962c8c41887810dea1bc43018acb03361f8405183d3055207a40c784370d6623fc2c280ad10ee24a415e414b964a12541ef814b15e6195c17082df0935052e0a5871b0e320ae20e9c00d09fa1c820a5c02d0f0220c411487ad03821bc2016c7810059029e320847114320a3c21b82b508c6074a016c1131646052c1e980a30c822bbc55289c708e218841cb80a7046e15144d583f707f6291c2bf8553005a089c43185d70101052e0a58b2483db264432085a7130a1a1415a4137945217ac07c81df02fa040409b8f4b1e9a1e0c3be884d054d07a61e9889283cb258c06541e385fa078a065ce5d0195034e42b80d2826b158c4ac8a29020205f40ef81350bb2143442b80ce83ab16343c7856315422564765888103a9078e2ec8b4703c500966d58aa106f604bc00d802483372bb40cd41e195de08e20eac339161a07540f041e39452078607c81e081db2c34080877d01da3d3c19d81de8363158c2ec895901e228a40d881de83c304040be81df85d62bcc16d40f5964e0c4450280f5027903562a2845b08fe042406a40f3813603cc2ca41bd894a06f434e40fd9abe17cc07e87f509d104f609e8753152507761cd850e83132b540c4872b086e2af430a876c807703043c08af7086e185450c871b167e087c52a803a83b726ac2ce41d7964a125416c41d39322177c48b41c9907a0a520e1cec308262a5a0dec52914c106ee46d8ade827b33640a0813c835f104c76185ab00ba256419c8aa1035d06d600c860c835f3b2c44081af15e606b658685eb01e206b416d41b182020682004cac1001106be58685eb01e20bac0d6c1a1026e3ca43be41859d9607244ac8339110207545868184835728a408041a5859e069209fc13f0705068e2c7856b08420e3200cc12f003229ca0bfc529158e0f4209cc563027214cc0bf419b935a10120c9c2ef06f506263c287ca830b040409a820483070bbc1bd8eca82ff3abc55040cf8826033a0a8c71d02a105e65b18b5304ed05ae188857a82c304a400d819282a32bbc18941458692081c0cb413f87f20a440d841379eaa2dfa09acf53031104067a98b7e81f33d6c0cd40f19eb6068a076cf5b0a15039e2b685c681a70eb42e340cf875a1722066c0cf1495032e10683b8815b1e040eb40a5848204fa048cd97108e0e2c49f408d8dd20ed203ac5a1055d00962e782d0802703340cb4005800a01d40128b1d103617a44d08b230c660584076835c800b009458e800512662c9c0ff8075164621b40128ab71e5239740028b1d0bd20e9c0098933164e0034732881b0f2e18cc2a58f5b15e626840b0854719860d240cb8373035237541e58509169e03b4581871d0e3206ec1d083ab0e46179425b886513ba3bac046872507be0b8c44e8184811b3cec73881e480eb01d40468b1d0c66009440d80050f2e152c5798b4f124a1c6c38c86b3122210dc591821b01f62c92046c075000a2dcc03a802500262c7440d80050f2e18cc2a58af30e4a3cec59284131d863abc6ea8e5d19860d240cb837303520f2c1888933035e2c0c1d0840b1eb62c8c794845507a60d1c006858d1dd607b202ac2e100aa152203acb1d004a24cc593405d9d86104c2b14055815a06d2012c025000a01545798797163a235c0c140559dd6001402a8b2716e600945918cc30692365c1828e5d1baa0f2c0ff8075018e) (q (ReplayFast.packedGroup 6 0x1ecc12d86eb0855009e10a81e2804b02e405a8216804300143ca809f011e20cc5778641004600740108027004a055410b825910dd009e0c382f4804b09140aa8216804300843ca801d15de00943ca8aef11da23bc4354025964a146c02b8b22804709bc4054021964a0b1c002809f164a059c25182230ac22bbc1f2808f0f2a007417a80bf04de13d200ec01d15de2c8c0118ac7164a0b1c0028be50a52235401d808f092a00a432089f3072e12a40138021004a0f8c0288544804b2b2400e8aef004a2c8c35784131d863abc01d8d971baa14a45638b2500462f947758831009e0a4406383f903161d74581814f09de235401689f3072e190402084f5092a0b1c73880051e7a008402f8aef17ca23544f983970c122b241be8529158e008c4188b2507c6190427a8029000a023c16389bb0f7601c4032806d14760c3c49d8653129d017e4f6805f15de182202fc9bb05f601343dd860704ae1a4c72e84270ca6285411f8cc5017a06ba013c0bf02aa158405c8216804314a45638be51592008c5778b23003a00943578eeb1d5e20c427a88d513e60e5c221823100821904592804f092a37541638e71000a3cf45618abb085e3974304854501aa26ec3dd89ab04f2211c04e860714761dd4010805f198a009a016cb25092a0b1c1d880f3005a12d44ef804d07c2088c585842e80c30b1c266882907e1017e3208aef133610d43208aef000a2f94327865303fa291202ac2ff06020b4a028c3b30486212c024804d061e248a027c2c719b20ec42e980ff1375008e5778b23158e2c9456482c717ca14a401d802300aa01a403088d506d219044f983970a49008e5f288d5003a00945638005011e0b841718b2515920b1c7388f3d0a5200a432089f3072e110c254882f0c12227c0588891067a33142a4830f054a008a01dc01d004a2f9411d84e3093223544778250805b0ec402f402984de13d2010cac315763a147438ab113ba0294046401d9baa007456380050a522b241f2811b0256210c37b8a7b14ee2c941638e71004a3cf45618abb17ca0084171889f1dd639746628831005229dc5f288d50c8a185c59140298a9604744a08511130205d435d826f0c0e08fc7578999076a1dd40b0802719b20d5407b89f50129008e72e8eeb1baa04ac08e8941012e028475781f313da33640a1802680432b1c29483e510862c9453d8a77004218240ec82cc80432f9453b88d50042191430b8b2280432b242948ac707ca046c5928495058e29dc53d8be5003a20c4304804d0712095c16685a51dd6357c72e8dd5000a210c37b8e71004a3b0c79e854b068a1aec23c8d4d0d462c8c79482a3005203cc4dd85ff19b220b404e806f05d204fc3298dab076a36fc0d4894d198a1ea41e58b03049a0a4c048814f142a158c06982fd005a3abc483886d053200ea00ec3e5158e14a40eb8073159229ec53b83e5158e14a459189d1139e00743fc845a803b210c592849502120084011801d058e12ac17d80b3021603fc1708063047e02a4028804e80e729ec53b83e5158e2c9416380050a52128c2148297021205b459189d1139e01cc171847f0ff21512039c4a3058e04240dd808f00e60124187882f020901ce17987f908b501ae063875d129a03641d4406595922b1c59285291376018c3e3405b99b2365c0d18a050a26014e09d866080832bbc0a1403b871e24040d8402f836606a429a8d97018d00a653b89cf11e9009e2098ec30692004c1b981a90796170c2778d4d05da03345818a15035e1e3c0138028805b158c4ac81ad110239740c140278232027c6af4025958e2c9424a8a7914fe014c01285250c8100962948ac7164a0b1c002800b005a014c0138a7914fe0094002803705c609b4047803b005e18dc06f88bb00820bca017c005006e09b401d802e804b2b1c0128b25159229ac53e852907be095c002800b04da2c94163842f0166112426d84bb00c900ee3208510805f03ac02d804105e5009e002826d164a088c0aa803b0972136422883e7005e032401381c680cb156c0478a7080a72b1c5928047807e1c9201dc203000a020c11184b9112100b65f28a79028500965638b2515920b1c53c8a7f000a14a4005808904da00b426d84d1097601cc03c894906d60094392402d81120b1c038807b004a00fc392402585c61494321805280172c8c0128aef15e6002c01d8047013e357c01686d11a9a33642f983f904261bd418887810a6a36ac6ea800d01ea28140e98cc515262d3c06e8d730ed21cfc0bf806a808f00b4005802517962b9c576803b04261bd44188781008e14a428081c90fbe028c032406b839205ea032c7b50f5a1ec4490855b13921aca023cdd5005a027c6af803b19b204fc1458b03001600947388b150da2353415183f9053600cc794821308aa2bbc05684131d86011c1f283df1e763bac09a85971d5e21b455b885f13ba16ac72e878e808f00945798aef06220aaa01dc02515de2bcc18886d10dca00ec00682f709fa25da01dc02d015a0c440058f29076201ac775809f0da21b9422a802515de2bcc37a84131d86353415188310f02357c6ea8e710c6a14a428d81811e760a244d983a907060a6c14585c316062c5409a85ab1cba1e3a012cb23005a20c4005864101821e04461854b103a1594794802d00161e0404f88d5004a27cc03284550c82) (ReplayFast.packedGroup 6 0x2854039828500ba023466c807d076202c42a482c10122375466280af0499023600580731b5601740178d4d1d86365c01e85f30e1602ac3378769153a021c3c7827b011902ae55a8dd5015502ce1b38a73153a0aec2cf863b0d320ecc24640b1800a002c04784fd00fa0292055cd9703461e3c0f281b50119024648e809101ba1acc57f40a99abe02ac0548e5d1ce2285466c8e711cba33146a6800b00e636ac6ea80ad85ca365c385805d000a3b0c02f878f03ca0234097801b0032183a055c633005e247404880dd0d661ca2054c0050016012c142406b923a18cc04880dd02dd00be6a680050016365c7578073050a01746d5802f1abe39740258cd9012e0504738870b142a3754158402f801601cc6d58d971a9a0a8c063802f008a33640a085f30eba01aa017c0051d5e02a400580731b5613f4055800d1cba02b403e83b102c600bc4f685a31ce22852056cd4d0016365c66c81410be639c438582e681573abc72e858c80971274002807d00960ec42a481e705820bc204bc00b1b2e353415180c719b205043ae8dd5160501ae3858096808b002c0398dab000a0a1418884fd1a9a0a8c6cb807d03ce011403582a08153002c6a682a304da17dc43f80a10752003408385ae807b0fe401e8140814f2c9428d811a80a70a44063875d129a014c00940a584d2079a050c4fd0415027e10b8b810441027648488f905a9026e128886704c9026627e81ea812f365c0bc402b85ca00ac662409583fe048411940899e762c945918f2908aa0222046c5ab0119024e41880ee80ff0a141a7807f049d021e6ea8a0480ff080c03f80c3010e13f4013814c811317640d5808181120204078400987be0024161405b828a016a048c125024d023609c805c81171d740c5847a805b024c016408983be0684004817c803b00745934085801204da041c0090269020600480f880f700240b540798012054a039c009022501c6004848680db002408a406980121c82032c00907a10106004840e807f002437d40398012139201bc0090c69008e00482aa803f22445b04009800a00243ca8aef0c8200fc020801f133a10d40108b2511aa0f04040402181f6092200fc009062220cc00f86410f2a2bbc01181510042023c03284fd003a005c230888b004e0d9c1f483dd1646000c01b8039038e1a8c297806903820602034c0ab0cbe13e2032cb23003e00fc03284d9040608040a8813080cb00fc12484f31649009e0138342808f1b9444a81e715c60a72019c0bf086100be27e809b060e0df406b836a803f2c8c00f804705c20b7c24d401f80121e544188aef0c2201a4775800b1baa007459286f5138e0e64320850103c213cc0c0854b0e3206541cb80b7153e2a6c72e85451e5201947388dab1a9a0a8c01783cb164a115437a8f3b1abe365c167898f133633140cb8293049a14243c78b0300662854067850d0bb201b422a8a31145627741af801e80db0e542a64065886a0192034c7950081007e757805d15420212004c00500d21c6c38c839715de002c591806d164a1904142800905c6152429284a704c60ebc4424009801201a400589d302ba1c6c38c839715de01b45928b23138e190401f89410e721fbc23a40099d5e002c034870f04da07fc22b84fd003e27b401f828500da2c940048d971a9a0a8c063871b0e320e5c794841f15de3bac59189c708aa19046ea8f3b121a151476183b3135639c429083cd0622104c27883eb087619bc2dd812b19b205043ae818b1606231c277850d0bb2397450a85a300ba256407681c315421e3c50281a301b617cc6628d5f003a13d437a8b1f008621ea034caef0c8201a2037ccf119de1fd4355802880db00fc1ef81ff033901a63ca88311009002e005800480cb1e542ff809880c71e5c200403984da066424481f0805b1bd441e85f90fa5002652b8008804f040c2af401789fa0c441a140158f2e2102008c005004e2bcc008801515de2c9c2428657002e000431a86fb164614a43cb8b830a0a12540168b250c061aca016c49f1062064424a8b25067e0efc30186f517fa17f41ed40279cba2bbc593800b1b2e2bcc0088015090a195c24f8dd5002e3b0c1a983510d8a2c9479d82ab1b5614a428b802715de2c9c0088015090a2bcc00b8351055614a43628353164a195c24f800113221bec591879710da00b45918011002a2c9c2428657093e14140088015164e121400b83510d8a0d4c1558529164a28bc5af86fb0f2e264400086f5066e10041648607084a0cc41b583b3167e07241478822805b00b40088015090a1412016c6f5106201940ad86a30059009e75782710df613f4591841313f21e5c22a8063003628bc4348b5f004e2bcc28240279abe1bd419b8501034a072c1e58e710b863ca424884ef004e10dc4274027807229346a6800d05461e3c0358aa116063b2c0134063964e004400a84850a0a004400b8b270016005424286fb0f2e2c8c27e8351055614a43628353164a195c24f80010dea0cdc28082c9084a0f7403188310dea023c1368657093e000c0ad83790d46209c0164039811e09b423588b904be2674413803901be0a34096837880cb1bd4031c8310302096c3b086b3109d00b60ab875702ee00b202fc38d140a014c1ad405181261f5201dc6030075013e382832080772b441ba8b88805b059445740298cbe))) (q (ReplayFast.packedGroup 6 0x1c59283df001e1c94170803e800f000c59182a9007500060018015000a002c142826d0012087410181e7062e0fac000800b000a023c1368009013e05540ae821d0f2e000c00a883116462dcc15b8355000e048c38c831f0e3e067c59280e301d212540db8438800f0004005800504da002410e879711aa000c006891111fe09442a28603000e2c92004c003001a002447486450c0615140038b2480130014005828500060054372834f001a09b400486430c66191c0888013000a002c142800100fa079a009c09304a2219c12e86ef00260fac16f82b68027002c14286e5069e13f40238ae30c0e01b429484008013001400180150dca0024005801700060054004800d000a047c44d81a70bc60e7c0094017802e00044728899109201fa00bc6b30e5100564d78641170e01d447288e902dd004e0058285011e13f41368003097a217401a834f00fe0d0c0138001003e09743cb88d501250036002800b04da02545c340098006051a003c3df000601c449c89370382018a001c073000e0024592801115e60014591800b038213f4188828500060f9403c8039004609843cb8529039219a2001c0151d5e37540058d970006353415180c700122c940038011016233640a0875d1606062c72e83a1000a01dc2098af31e5220c45768ae7038236ac1368b2308aa3cec7618eeb1ce2285400b8b23002a3abc4368dab0016365c0018d4d00122c940038011016233640a0870b000a01dc1888af31baa20c45768ae7179609b40068a050026017c0328099043a02840bf8dc10eb614c42f98cc50a2e05743fb80a30f36357c0598055103e156c4d5804307ae23e45c540178f1e034c04180cb0a1a16ac0448e851d0e04bc094801b00321a0c4ac88c50b9e18340568161156a33142f98d5f093a066400b879716e614043ed8a21157a17e4558869b01ca06342c04017927a24d40058065043a0284287825313d900566ea800b1b2e000c6a682a3018e00240038011016233640a0875d1606062c72e83a11b561c2c2098f291d863bac277850d011225642b1858d140a006415985a28027365c3858087034636fc6e0866f0ed209aa008c2df0021000e418870f000a002c136800715e60024592801300062c8c27e807300ca087404c80390a5205741f28a4d06b200b2009ce5d00263abc79484130016365c0018d5f059e001c5e5879703fe20c414f8cc5032e1d744ad8dab0e1637540c58009164a2dcc2a18b2308aa3cec0028ec31dd60e8400880b100b639c458a858d0105004e0038bcb002a00245928b2310da293420b87350e5e16b42a7809d086d000e6ea8e5d0016365c003800515e600245928bcb01a201cc41880030f2e0a7c6628349018e06a41e5826d002a2dcc6d584130622023c27e8eaf1646293424e8ec31dd63ca40cc872f00221414058847715c60f9466c81b900920b140298217160601bc1d0801309de1c2c286808912b2158c2c68a0516a22dd40184003800a09b40048b25001600140038af309fa00e41f2807302fe2c8c20b81c10622023c526821d043202840ae82c5109e00a421b8003002e0d9c47b4017882e29344278029009e218c0b4400f95e603ea004c00715e60f7c28d80230621001e01e83df000e029c27c8495058e146c418831100e21e5c46a8641100a002438c828f0c1200cc44640099d5e00f427e807b07be37540388009001a104c0038f3d1a9a20c47948ec31dd6031472e804509de143475784130016365c15180c71d862c8c775802b0eba2c0c2c6805d12b20214738878e800f0014005800904da353401e8495058e146c1ef88311e522c8c77584551cba01046ea8641004214ec29c800f007a2c8c320802100821c6438d871d000e0014005826d092a0b1c0e0851b07be20c44c88a19051e04cc1718117086e019c0a48033121617fc16a880b02e601cc4278a0314a613dc0128255099e248a007ceaf005e025c27e808f00e2003c4ac850d004a1e5c0068b73018a073c02c8081090604040e681c30326005c1be89ed154239c43c7401799b2002c0398dab062200140478641058e146c6cb8017100620a41cd84e100c2296c3a586530c1a331407e400f800a0ec4005826d092a0b1c28d83df09fa023c038802516e601340074041807a146c1ef82dd0f2e0102004c641007a0022019c9410c120132012c025006500f6005803d00e60c44002808f09fa2c8c59284170e1e1bd4418864104e60304333821900da0574294884f149a18fc21b804f0cd21854431855d045e28ac40a8808805b0b14014c02d005100f67948eeb011a143404b803d0016365c6a682a3018e02446ea8cc505ca022a01ec4130152025c72e8d4d000a3b0c0058d9700e60a146d5804b1ce23364035803d015633143858a1501ce034c097801b0032105459a40a99cba025c6a682a30016365c06381a91d86357c0548dd507960e8420980731b5639c450a80e701a604bc00d8019140a173c1d4870a812f3b0c757841309de0116002800b050a35341518d97018e06a472e80971baa0f2c1d080450096357a04bc00b1a9a0a8c6cb80c7035233640a0875d0b7a025c1d0408d9dd602344ac8088811b00bc0548e5d011902ae0058d971a9a0a8c063803d0eba375458140a98016365c6a682a3018e3754581875d05ca0244662408d9ce202a401780050016) (q (ReplayFast.packedGroup 2 0x402b40078002201a002c0010725000e0b88001800a002c04784fd000e00045e58af300062c8c13686e500220a14052803715c600241a7803f008e098c294821d00d20f943038831164a071415483bf01361bd435980670b0a0142004c00b050a16ea003c003135e00045e58af3000a002c0398075050a) (ReplayFast.packedGroup 1 0xa2c8c001800b0e321c6c00380010011002e002800309f50006000801c8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800600008808000800000000000081004a090000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800600008808000800000000000081004a090000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800600008808000800000000000081004a090000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 79, 85, 87, 90, 100, 107, 159, 175, 183, 187, 205, 206, 219, 234] 0x4000800600008808000800000000000081004a090000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
