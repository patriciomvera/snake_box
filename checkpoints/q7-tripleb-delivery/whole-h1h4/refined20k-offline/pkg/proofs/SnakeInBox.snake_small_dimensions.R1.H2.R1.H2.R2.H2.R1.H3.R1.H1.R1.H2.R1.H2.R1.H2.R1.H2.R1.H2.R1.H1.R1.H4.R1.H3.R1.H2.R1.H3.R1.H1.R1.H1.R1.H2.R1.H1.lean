import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3544a855)) (.fork (leaf 0x12e25449883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11a804)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ba2844e89b) (leaf 0x105603262))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xda19426845)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc69873)) (.fork (leaf 0x1de2bc558a7) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x102a03) (leaf 0x123816)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b899)) (.fork (leaf 0x13225c4a889) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba15429815) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45a899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3345686d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x128649276))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xc4581300)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2023045c8b1) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0xdfdb824c)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 5 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1aa2744c895) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x5a034)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a473869)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xbcd722e2)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822fc5b8af) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xd9dac248)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f636c6985b)) (.fork (leaf 0x1762744d893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xcbd9031e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1822844e899) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1a233c668cb)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62dc598a3) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0xe45c1380)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 7 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(prev h 14 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023c460881)) (.fork (leaf 0x17e2e45b897) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2b452825) (leaf 0x11e635468))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xb7d68236)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1422744a88d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2023c440871)) (.fork (leaf 0x17a2d45689d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0xd5da4346)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1b22844c889) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x10e1b9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de39c5786f)) (.fork (leaf 0x1762bc5582b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xc7d8830e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ca38c62865)) (.fork (leaf 0x14227c4e891) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1a631c61883) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762d459833) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0xe25bd24e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 27 1 0 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 97 [99, 105, 65] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2102202402803004)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1d22a453889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xc0d7a2f2)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023846c8a1)) (.fork (leaf 0x17e2844f897) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2dc5789f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1922a444809) (leaf 0xdcdb224a)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1622bc5388f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x122814)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c718c7)) (.fork (leaf 0x14e29451883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1ea3cc728e3)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16a2cc52895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a224447889) (leaf 0xe75c7250)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 4 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16625c49883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2b4548a5) (leaf 0x138840))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xb5d64234)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a26c4a81d) (leaf 0x106605408))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2ec5689d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2ac4782f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021f43685d) (leaf 0xd4da2342)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1422644a889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45a899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1762b4558a3) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc658523e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x19631461883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2d459833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0xe0dba24c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(prev h 10 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 6 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x72064)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x11d88a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x133836))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x1ea3545a895)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc56891) (leaf 0x13d673282))) (.fork (.fork (leaf 0x15224444809) (leaf 0xdbdb024a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1422741081d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xcdd94242)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1c22844e891) (leaf 0x115623444))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1be36c6b8d3)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62ec59893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0xe65c5250)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 8 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x16a2744a893) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xb9d6c236)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13a2544681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2b44e83d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xd7da8248)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13e2744d88b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c4748b1)) (.fork (leaf 0x1da2f4568ab) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xc9d8c240)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239462865)) (.fork (leaf 0x1822844f899) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ea3946a8c5)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1e62d459833) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e2444788b) (leaf 0xe35bf37c)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 11 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [90, 121, 25] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23646b899)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x101153) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722dc5a899) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da394668ad)) (.fork (leaf 0x1722c454889) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0xc2d7e23c)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ce394718a3)) (.fork (leaf 0x17e27c4d897) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da394568a5)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822c4568a9) (leaf 0x1428d4))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x12681c)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2c45782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0xd1d9c244)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c71867)) (.fork (leaf 0x16629c51883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xb1d5c2b6)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1722d452895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x16228448889) (leaf 0x129822)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 5 3 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 9 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa3144a855)) (.fork (leaf 0x1a625449883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15a29451825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb4d62234)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ba3546685d)) (.fork (leaf 0x17a2744d895) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xde19c27847)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0xd45a1246)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1722644b889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12222408809)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23bc738af)) (.fork (leaf 0x15e2b45588b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11f80e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1181e3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e2d459893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0xe05b924c)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 10 3 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5d03a)) (.fork (leaf 0x1ee2dc53837) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c54869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xbdd742e6)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1622bc568a9) (leaf 0x141852))) (.fork (.fork (leaf 0x10ea1b) (leaf 0x12589a)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f636c6585b)) (.fork (leaf 0x1762744d88b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762cc5583b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x121892)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422744c821) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62dc59833) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1288a0)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(conC h 6 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c698c7)) (.fork (leaf 0x16a2644a893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x5)) (.fork (leaf 0x1722dc53837) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1d239c72869)) (.fork (leaf 0x1171a5) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xb8d6a236)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422744a81d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d45683d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2022043f879) (leaf 0x124818)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2540e815)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de33c5786f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x120810)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3a472865)) (.fork (leaf 0x1c22844f89d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ba354668c5)) (.fork (leaf 0x1c632c61883) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2cc51833) (leaf 0x145e84506))) (.fork (.fork (leaf 0x13e2444788b) (leaf 0xe2dbe37a)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(prev h 14 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b235c6a859)) (.fork (leaf 0x16e27c4b893) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722a452889) (leaf 0x125643484))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11e80c)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x17e2844f81f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2dc5783f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e22c457891) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x13623445883) (leaf 0xdd5b324a)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e2c45788f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x106a0b) (leaf 0xd0d9a244)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c71867)) (.fork (leaf 0x1c629451883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xb0d5a2b2)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x10d1fb)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x16224446889) (leaf 0xe7dc8250)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 9 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 15 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1a626c49883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023fc60881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xb6d66234)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ba36c2e85b)) (.fork (leaf 0x1822f45a8ad) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd55a3344)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646a899)) (.fork (leaf 0x1b22644a889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1f22e45a839) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c678af)) (.fork (leaf 0x1762bc558a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xc758723e)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da39471865)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1c631461883) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762d459893) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x12781e)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [45, 46, 109, 110] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 10 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ae2644b893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239454869)) (.fork (leaf 0x1622a453889) (leaf 0x13a844))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xbfd782ee)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023846f8a1)) (.fork (leaf 0x14227c4d897) (leaf 0x10c611266))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc56831) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x15226444809) (leaf 0xdc5b124a)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c23746d8d5)) (.fork (leaf 0x17627c4d893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde19c17827)) (.fork (leaf 0x1f62ec5583b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0xced96242)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1822844e821) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1f63cc6d8d3)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722d4598a5) (leaf 0x1458da))) (.fork (.fork (leaf 0x14224447889) (leaf 0xe6dc6250)) (leaf 0x1e634c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 8 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1be35c69897)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x4f01e)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xbbd702de)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1da3345688d)) (.fork (leaf 0x1822fc5d8af) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x18622c41803) (leaf 0xd8daa248)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1da2f4588ad) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xcad8e240)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f891) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1de39c678c7)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762dc59893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0xe3dc037e)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 11 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11620c05803)) (.fork (leaf 0x1722dc5a839) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da3945686d)) (.fork (leaf 0x1d22e454889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xc357f2fc)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x17e2dc578a7)) (.fork (leaf 0x118a2f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c456891) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x15a2444688b) (leaf 0xdf5b724c)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x131832))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x20230440841)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1622bc4782f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021e43a839) (leaf 0xd259d338)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c53867)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1378be))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb2d5e2ba)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a22c448889) (leaf 0xe95cb252)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 5 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(conC h 11 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 9 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea35462855)) (.fork (leaf 0x13625449883) (leaf 0xeadce252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb4561234)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ba3546689d)) (.fork (leaf 0x1422744d81d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1942a845)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x104a07) (leaf 0x123896)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23646b859)) (.fork (leaf 0x1422644b889) (leaf 0x12e82c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45a839) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762bc568ab) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc4d82302)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1622bc568ab)) (.fork (leaf 0x2023045c8a1) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0xdfdb836e)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 5 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 96 [92, 80, 128] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x5b036)) (.fork (leaf 0x16e29c4b837) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xbd5732e4)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be35c6785f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822fc5789f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x12581a)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1b62744d893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x121812)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c22844e899) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1b235c6a8d3)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62dc59893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x128820)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13a2644a893) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x20238460881)) (.fork (leaf 0x17e2e45b837) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1d239c728a9)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xb8569236)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ba2844e895) (leaf 0x132834))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x2023e440879)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e2bc4782f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd65a5348)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1b22e44c889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1540e815)) (.fork (leaf 0x1f62f45d89b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2c4568ab) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xc8589310)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca38c52865)) (.fork (leaf 0x1822844f89d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1a632c61883) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0xe2dbe24e)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 10 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x610a212422843084)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1622a452889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xc157b2f4)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1be2fc5089f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc54831) (leaf 0x13f677282))) (.fork (.fork (leaf 0x11e23445883) (leaf 0xdcdb2362)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xde1ac1782b)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63dc79873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x122894)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c718a7)) (.fork (leaf 0x16629451883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1ee3cc738e3)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14c691520))) (.fork (.fork (leaf 0x14224446889) (leaf 0xe75c738c)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 15 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x16626c49883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xb6565234)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a26c4681d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021f43683d) (leaf 0xd55a3246)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235464859)) (.fork (leaf 0x1722644a889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x19222424809)) (.fork (leaf 0x1722d44c839) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1762b45588b) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc6d8623e)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da394718c5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1a631461883) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x143856))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0xe0dba372)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 1 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 6 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13e2644b893) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x73066)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d239464869)) (.fork (leaf 0x15229c52889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xbf57723a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2ec5789f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19224444809) (leaf 0xdbdb035e)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1762744d81b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14227c1081f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xce595242)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14227448821) (leaf 0x13683c))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1ee3cc6b8d3)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x12223c46889) (leaf 0xe65c5388)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 8 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1b235c63897)) (.fork (leaf 0x1aa2744a893) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x87)) (.fork (leaf 0x17e2dc59897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a473869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xba56d236)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ba2f44e895) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xd85a9248)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x17627c4e89b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xca58d240)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d239452865)) (.fork (leaf 0x1c22844f899) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1be35c678c7)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762dc598a3) (leaf 0x144858))) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0xe3dc024e)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 11 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1c23646b859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3946686d)) (.fork (leaf 0x1d22c454889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xc357f23c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1be27c4d88f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2bc4f83f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdedb624c)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1de2c45788f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xd1d9c336)) (leaf 0x1de33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce38c53867)) (.fork (leaf 0x1c629c51883) (leaf 0x13783e))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb255d2b8)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1298a2)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 5 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [87, 79, 31] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 9 5 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13625c49883) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xb5563234)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ba2744d895) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e638c59873)) (.fork (leaf 0x17e2bc5582f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0xd4da2246)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646a899)) (.fork (leaf 0x1b22644b889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1322240c809)) (.fork (leaf 0x1722d454839) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e2b45582b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f88e)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239471865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x110619430))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x17e2ec578ab)) (.fork (leaf 0x18e31461883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x15a2744888d) (leaf 0xe05b9370)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 13 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x16a2744a815) (leaf 0x12c828))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e2bc53827) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x11d80a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1822c4578ad) (leaf 0x1418d2))) (.fork (.fork (leaf 0x13224444809) (leaf 0xdb5af24a)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b62744d88b) (leaf 0x130830))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63d479873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xcd593242)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844e891) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1ea3cc6a8d3)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0xe5dc4250)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 8 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1be3646b897)) (.fork (leaf 0x1aa2644a893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x85)) (.fork (leaf 0x1722dc4b837) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xb956b236)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2d44e83d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2022043e871) (leaf 0x124898)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f63746d85b)) (.fork (leaf 0x13e2744d893) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023c4778ed)) (.fork (leaf 0x1da2b4558a5) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x120890)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d2394628a5)) (.fork (leaf 0x14227c4e821) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1da394668c5)) (.fork (leaf 0x1c634c61883) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62d459893) (leaf 0x146685286))) (.fork (.fork (leaf 0x15e2444788b) (leaf 0xe35bf24e)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 14 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1d22a452889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x11e88c)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc48831) (leaf 0x142854))) (.fork (.fork (leaf 0x13623c45883) (leaf 0xdd5b3364)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x17627c4d81b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1de2fc588af) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0xd159b244)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de39c718c7)) (.fork (leaf 0x15629c51883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x104169) (leaf 0xb155b2b4)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17a2e45a895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a224446889) (leaf 0xe7dc838e)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a62cc49883) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2023e460881)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11b806)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x107607262))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x20238440861)) (.fork (leaf 0x1822f45a89d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e29c4782f) (leaf 0x140850))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0xd5da4246)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b23544c859)) (.fork (leaf 0x1722844c889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762bc5588b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xc758730c)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea39471865)) (.fork (leaf 0x14227c4e899) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x19631c61883) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x145683286))) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x12789e)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 6 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16e27c4c897) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x79072)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722a453889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10616f) (leaf 0xc05792f0)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023846c8d1)) (.fork (leaf 0x14227c4b88f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2ec5783f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c4578a9) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19226444809) (leaf 0xdc5b1360)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b627c4d893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1622bc558a7) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xcf597242)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1c22844e821) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1d239c728e3)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x16224447889) (leaf 0xe6dc638a)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(prev h 4 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 8 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 15 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16a2744c895) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x5602c)) (.fork (leaf 0x17e2dc4b837) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x139842))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xbc5712e0)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x14624c41803) (leaf 0xd95ab248)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f636c698cb)) (.fork (leaf 0x13e2744d81b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xba16c0e81b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1da2b45288d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xcb58f240)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ca31452865)) (.fork (leaf 0x1c22844f891) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0xe45c124e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 3 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 11 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 7 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235c64859)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45a8a9) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xc3d802fe)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e639c718c3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x134838))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1de39c578a7)) (.fork (leaf 0x2023045e8a1) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e22c456891) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0xdf5b736c)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1c23746689d)) (.fork (leaf 0x1422744d895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xba15426845)) (.fork (leaf 0x1822f45d8b5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63cc71873)) (.fork (leaf 0x15e2ac5388f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd2d9e33a)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb355f2bc)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ea2d452895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0xe9dcc252)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 5 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 9 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25244e08a0a87a726644dc83b4879f19041dec63f07610ee6346869314750ede3cb8add0f350ed64c98aed131d0ece45f88c104890ec63d387a104990ebe115881f138d0eb6446889714750eae118823304690ea651589bd0dfe247448043a78a42230427e43a38b422afc2cd43a181e203cc1244179944605f45378178873f01ec4e58a22873b0cdc1cdc229044a08d21ccc51f0a42288c1b58a2a872f08bc1168234872b3b1c76b4311862234aa1c8c3111a510e3e1888d2687170c4469243898622348a14ec29d18650e1e14e8c30870b0a746174381853a30b21bec29d18550aae1558c2486f70aac6114379855630821bbc2ab183d0dd61558c1c855f0abc602436f855e300a1b6c2af18010d961578bfe86b30abc5fe435780162fd21a9c2e3173d0d461718b9c869b0b8c5cd434985c62e621a3c2ad17210d160638b7a8687031c5bc42c185822da219fc2c116cd0b161628b5a85cf0b145ac42a996960b9c1548b3c86770b9c59c41279432049a088ca150221020650c808080ff286403f406d942a01b219cca2b138e1c1c47f433784fa09b2199c5a11546167a198c47513e219f2197c51b0b3d0cb62d285090ad10cae51281bd0162067434a8560864f039c50e43119a3e00046904309980e144460442ef8c6a18dc31c863b049a1f043e18a3a85d7288c0e485250c5100b650e80e3005a03a2172c06500bd0b1e5b88b730563109c51042af97f2099c5fd42ab9832306c092c5270a52288c0928a2a854f310c62a42a5986a30dc14fc547143d0a76613827b185102de23580b71449035e5f28be314d22ee2065cbcd01ae2f3a005c00b17be2f345e780d900160ab41718bdf01962e3c5cf8bb100160b8c0638bdf01962f845e28bc717722eb45ce82eb171503665d18a671749032e5e78bcd170229645c1400b85de032c1718ba1055a2e4c1638b7f05822dbc06c829f054a0a9c155829d00163b547698afe8017002c586429d853a2c6a155c2af16490a9e1558b32854b0a9c5a1429f853e2d4a06cc2b116c1032e17182ad018e0b041628bb5176e2e8c5d28b9f171e2e445c08b8316f62da45ad80d905520a9459d8b3d166e2cac0658b2881b32d2c5a28b4701b20b92177c2e3055a031c5e48bcb17720ba45d88b9f17220bae5bc8b7114aa2dca174cbb9174629845d242e785ce2c9c1278b2885cf0a9459542e5896e2872171cb9504f22e5a156c0c7058e2df2063c2e305ca0ab415482a5169a2d3c5a38b3b167a2cdc59580c716510b961628b5c85c70b045b542c7858e0b141588b5e858f0b045b642c596aa000c5ab42c196c609445b242b1853e0ab45a8429f854e0a7c5a042a785560a9c59842ab855e0aac59142af855e0ac47698ed115f90ac60058b0a855f0a7458c42ad853e0aa459f429f854e0a7c59742a785560a9c59042ab85560ab47688ecf15f50ab60058b0885570a7458b42a9853e0a94596429f854e0a7c58f42a7854e0aa47678ecd15f10aa60058b06854f0a7458a42a5853e2c7415282a71d963b2457a42a780162c0a152c29d16210a7e14f82a51d9a3b2c57b42a580162c1214fcb13053b2864587400b942a2c02004c009152e002a14dc009152a002a145c0091526002a143c0091522002a142c009151e002a003c00914fa002a002c0051496001a13dc0051492001a13cc005148e001a001c005148a001a000c0011486000a133c0011482000a128c001147e000a127c001147a000a126ca1b142e28da124ca19142a28d2122ca17143628ca11aca15143228c210fc00b1426002210ec00b1422002210cc00b141e0022109c00b141a0022106c9db00150826458800a840f22bc0054205915a002a101c71d000d080638d800683ff1c6400341fd8e2e001a0fdc715000d07e6389800683e71c4400341f18e1e001a0f1c70d000d077e385800683bb1b5c00141db8da2000a0ecc6cd0005075e365800283ab1b2400141d38d8e000a0e6c53d000d071629d8006837314e400341b58a6e001a0d8c535000d063e2998006831b14c4003418b8a5e001a0bfc52d000d05ee295800682ef13dc001417189ea000a0b7c4f10005058e229800682bf11440034147889e001a0a2c44d000d050e225800682831124003413f888e001a09bc445000d04be2218006825b1104003412b880e000a08fc4010005046e1fe8006822f0fec003410f87f2001a086c3f7000d04261fa8006820f0fc400340fb87de001a07cc3ed000d03be1f58006819f0ee400140cb876a000a063c3b30005030e00383b1000902fe00383af0009026e00383ad0009026600383ab0009025e00383a90009025600383a70009024e00183a30001024600183a10001023e001839f00010236001839d0001022e001839b0001022600183990001021e0048395001501ae1c8800880d30de40044067853e0022030c201000901760fe800480b7076c000405983aa002202bc12f00090156084800080a7041c0004051812a0012027c0930009013604880048093023c0024043811a001201ec087000900ce029800480630144002402f809e0012016c04d000900ae0198000805300bc0004027805a0002012c02b0001008e0028023000d00860028021000d007e002801f000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x53c7448a1f033a1a640a88cfb005e00ec0128011046e007c01b800d056201b4039801b035a287c014824f052e0a4c14c828f1af608fc1238453035508de19384230fce08dc12082a104dd11163488a208887057c126443f943e10a42808509048a093439386db0ec110a650f856315861582195c70108910a8643c845d094106ae50f80370d3200ec24f8a210072000c1278429143e00dc34c803b093e12846ff8e0b1442372c01c80030052093c2a08ac306561424287848f1452377422487070e021c2417e82d11c7e091418582a305421f942318eb71b4e37b46dc81aa88530cb42b18565091e14042d385ab08921c0437d8245049a1f942718147104a181c4ce848c848f28ac4a68707138e106c121c7e5103d08fe1498d7b051e0a6414b801f006e0034158806d00e6006c0d68a1f0052009c43f888b111221e41d78a271b7237f41368ded048e1f9c11f82431bb6114c6d38e3f14563ae47058a1f0d3233b45108ead1b96335c01c8d670066363c0118d4d0076356c73681ab0ac6159428785a70b5628a46858e81091a10fc40f8709059d06ae7368a1f006e1a646768a211d5a335c01c8d670066363c0118d4d0076356c0148ac30656143c51482b305f60c2c18381ab1cfe001c685843e880f101c01b82b100fa007c006807f0106005c037806c880b10145114407806e00ec50f82b10d1233b40188c67005230d40178be306ae0abc0138ba3004a2d1415482c505820d141a3835317622ee45e282c716ee2e341a88bad17822f745f8836f182e0aac14e8c41166e0cec5a482e7067e2dd45c4834d17522ef45ec8bed06da30541538c4306f60e1c61f8c5118ca31e403e8b83170a0d245d38bbb17aa2fa41b28c1306f20e1461e8c4d18c631d4648801d180e30341bb8381187631246308c71191a329c52b8cfb022a037c14b829305320a3c5e78d7b17a22f9c1ac8c0b06ea0df461c8c4718ba31b46448ca3197a10a40138025006e00ec0178a1f0d1204540188029084e00ec50f82930532150c3448a2b129a1c1c212857d080e1592214cc5718b231ac6428c9f1972334c2148443196632d46558c9b02d631f46404443999e33a467c8d07143e00a4229803b143e150c34485650b4e342c68d8311143e150c01b8689007615942d58e810b4e342c2d285631cda382c67d8dcb00720ac403a8003004e093c0068403088638fc22680370076287c15880751bda1a246768027049e00444458889144e36e46fe826d1d72091c11387e7047e090c7448ddb1a5a34ec2238d2d1b4e3a5472f8ead1c2a3afc50f80391ace00cc6c780231a9a356c0148445049e004446988df0a06091439087010db1111671082fb05fa0ad4716831f06260c2c16d82e1057e0af473b8ea51472394469e8e9d030235246648d5919ca359467b8d771a0a362c68b8da1072236cc69c8dc71a8e375c6ab8de91ac637e46b98e071b0e384c6ce8e1f1b6238a46e18e391ba6392c6f28e5b1bea399c7028e731c2239f470e8e871c4e3a4471a8e9b1c8e3a8c72b8444888f28a428182450e421c0445d8446889b127c2268721048a1404510448f82be0ec412681fb0ebd083643f8889091a123c38086fb048a09342f381710ce619e44c9898b09021ab440a8a3b041a1152247c81f0fc609142f386790aee15d4212448d9376270c51d44898e42120e380879288d70adc54182b888a7250417e44519116289c113826c889f07ec126444d8ec60ec40af84490e0209142808a20889707bc5134449904e2bac41044478dc61b62222ceab1cc63acc7388ebd1cf63b1474283951d1a3b0c74c8ebb1d423aa47584443929a1c1c4e383b3075e242c410849f02be1106101824c887f34b4673843f19f234ec6838d1b062110fe18f8e77062638846968e951c2a3afc71682b3056a0c2c16d82e1057e0af472f8ea51472394469e8e9d1a9235646b28d771b1636846d98dc71bae37a46fc8e071c26387c7148e391c96396c7338e731cfa3a1c7488e9b1d463aac7598ebd1d8a0e547618ebb1d623aa47508e991d1a3a1473d8e711cc6395c7238e351c4e38747088e051bea37946e98dc31b6236746c38d731ac6355c6a38d390722345c6828cf719c633340c0ccbf030233021d7c707075d10a601b803b143e009c012802f0d12045414c824f14561c1c50f80750d120ebc25084611456253420d442782460c740a444258f2a2b843c944079282101a03ac68900e90bfe4a082fe884709ac13a8a8d08ba1284344869908430674512441d8a06091439086e30ec1106e51583b3067100860cc8a24803b00dc010801f0039105e7558ea11d663aa475e8eb11d8a3aec7618394881f1fac2f184630821103650f85630ade1582205c6ab0ce910263f4824486ff0a2c1bf440780520bf4516407d80fa10fc51144058bbe0fca201c7e508c217a420844018516098c1bf43af9116289c1d7826c822b01d4193826f08b6222c250407590f211a4250401d8562287c007800d144201b428880750222007408a43fd849a0ec437d879a87f728a415982bb00ae0b7412443f9863a0c7c2cb43f7943e0f2c2d4856a87eb207c0f8882487e7288c4e5862687e3099c2e9850109f90fbe09182ce8233288c08c817c87db1c1440f43eb904e2b7c41243cf879e1b121d3c541074d0f664f2899d127e27f21eac00913d6) (ReplayFast.packedGroup 6 0x38a469c8e391a8e392c6ab8d631ae6361c6ce8db11b86374c6f28df51c0a384470e8e271c6a391c72e8e571cd239cc73e8e871d223a6c7518eab1d663af476283951d863aec7588ea91d423a647468e851cf639c472f8e62803713dc00186fb049a1c2451585d9003e100c4e589cd1376270c40c8a2308aa059432082d1091a111c16c801a8807289c50588251322211442089a709e2094c2258764841b127c1218453085214242878501091e28a41a28449104a145c1f586fb0e12272c4e689bb138613e412681471446138c270860702ca267416884b30919020e5168037007600e450f8a2500ea0a4c344800d0806228c01480270006093c2a18453085215940c785310b56063c2d38a250a861a24001801f10fe222c444801d144e09b4246820d045620944f684bd010514c624f848f08921c0412285011441096e12c8a8304b514be50f88a308a612fc00186890a8610a42b2818f089e112437d824d083e2882227c145089d126e50f849b0852288428085090832107c122852d849a0ec439086db0ec914ae43c8a1f0a86137c2b245298a861a742d3859e8967111c00d42439456091c38389c7048612ca293c5a70b5628ea28bc2870669145672782e11ca10cd618382d906260cd2289ca1f0aea160c2b2450b9d863aa47588eba889b1c2451589cb139a113451182e102ca0b42226c9bb1386206422a8641091a111c22644fb9d2a0d7c74b44f992aa0bea27bc449103e13cc4dd89c309e113d651087010e42112440f84f30e820ec436c816312be181a279c79d15461e6a278c3b1088e058c0af80070b4e1b1226fc5ab0b4e21fc4458889144e09b4246822b010620944208a3b13da1ab426ec9531415136e383881e89b31dc43be8762897f1d84570875e897b210451d44bb9d4a0a2c75344b18e4e1fa436d86d8891316642a9859688a3149447f406d80da28720d5ca23068a272c0d5417b82f605fc2b044278a3e0d12153ca1d07ce0a9a20bc5e90bce0912206c3b31315101e4e483af8a4a189a1a2c7e50975020e2d585a5091a0fd412640198cea2b4c33d4017803200dc00f800d002d02063d289330ec501be51187dd07e6272c1fa862d03160932036c4c1155e130a00bca1d087a0ac4036806f002e020c04042a7943a1aac22d84c0847f178c2f08244846f39cc7318e7d1ce23a1c73d8e911d0a3a6c7468ea31d32105a0d6ce6b128239b20d5c627103e178c2f08701048905be344845b0941006600c8a2c82d7118c250408590f20eba03fc895104d01ce512814f004101c6206816f143e150c23084890ac9007643c845080370b842264019803601f401b82b1003e003403f808500da0064038401b806e0ac450f802f007600a4012802714ae04540128029006208dc52b8cfb18ce30d40178be306ae0abc0138ba3168a0aa416282c1068a0d1c1a98bb1006e2ee45e282c716ee2e341a88bad17822f745f8836f182e0aac14e8c4100762cdc19d8b4905ce0cfc5ba8b89069a2ea45de8bd917da0db460a82a718860dec1c38c3f18a2319463c807d17062e141a48ba717762f545f4836518260de41c28c3d189a318c63a8c91003a301c6068377070230ec6248c6118e2323465382b1143e007c00680df179e2f445f3835918160dd41be8c39188e31746368c89194632f400d803118ce00a461a802f17c60d5c1578027174600945a282a9058a0b041a2834706a62ec401b8bb9178a0b1c5bb8b8d06a22eb45e08bdd17e20dbc60b82ab053a310401d8b3706762d24173833f16ea2e241a68ba9177a2f645f6836d182a0a9c621837b070e30fc6288c6518f201f45c18b8506922e9c5dd8bd517d20d946098379070a30f46268c6318ea324400e8c07181a0ddc1c08c3b189231846388c8d194e037c5e78bd117ce0d64605837506fa30e46238c5d18da32246518cbd114608dc0928a5719f60ac450f8879075e114451582931d12109c2298c5718b231ac6428c9f1972334c2588a25004206740b4823e803712d45128445004206740a7815d02d605a40a8806d1d1232fc655807319a232dc00d81ad08a600dc01d849f096a228c0928039000610340bd848f08921c1c3848a2b059e0c6c18c828f1af606aa08ac239080e1a2408a44bb8fc6091225ac8a3143e00ec014829308a612c2259c521138e1c1c12287e3103d12c650f824f001a1a242a18403081a15940b784898ae615c424482448957288c3188ad10c5112763488a20892f250417e4147828e06c412644918b2e2b0c2cc444d8b56256a223c7a30f4a28ea211ca23145627244a686270bc617841d982450e0623fa203ca25033a0c9c150c69904831284557849e846f08dc03e80370562007c006807f0106005c037806c8473222c43c826e846f295c203803118ce00a461a802f17c60d5c1578027174600945a282a9058a0b041a2834706a62ec401b8bb9178a0b1c5bb8b8d06a22eb45e08bdd17e20dbc60b82ab053a310401d8b3706762d24173833f16ea2e241a68ba9177a2f645f6836d182a0a9c621837b070e30fc6288c6518f201f45c18b8506922e9c5dd8bd517d20d946098379070a30f46268c6318ea324400e8c07181a0ddc1c08c3b189231846388c8d194e00840b2815d02d605a46498cbf1956328465d8cb719a2007c01b800d056228940138029004201b403780170472))) (q (ReplayFast.packedGroup 6 0x8e4201816114461ad421e8a1f01ba1a4451040dd804e00940148037007600bc50f8017022a0374203443d943a10f41f388a100d9113e24b8a2c884728ac292842280fb01f421e8a1c854336cc6e34161944a295c0b08a1d0542066a226ce15050a385a203c403004e00940148037007600bc01c8a1f002e045450e8a57049e000c03e8a251446072411c84bf001a128424f8429080e1c8c20787630f42051c25585250a3e0d1c515824503a628b427c82fb0636217421243af9d420eba203c26f04d62a245134403804e00dc01d8017143e01d4135826f1512289a200c631144502163ee87e704d5005e00b88a701090fe625d8eaa875f12ec754425b84b6289a042ca1f005202144a082fd14590cae2a0852107e1037e50f85710afe15aa042c085002e00e401d800301bd091e4828a2a81bf0ebc21e80df048e020c1958448875f287c2228a210a1210a2151c2a3098d0e960fe82010ebd0d1e50f85710afe159219ac419087d0cae21e8247054e093420f8a20854f077c0f1875e848f121c249824705472a7c264415b9446056c1538a2083df07bc15142a78c6e18c2151c6f31451063e50f8565031e158a129ca2b12022bcc4824083828a020a0dcc1b903621582123c4870926131a041c083049905ee0bd8a1e8357288c0d585e107e508de4e384da810b28b400b80df087a229c01b803b0052009c04286bb07ce01b20b4c8ab07ce01b20b2c4071445021645380df087a287c1278011001a0f9c153824300da28940ce802108a61ac434c842914460904510816502d205440d680850a0214243f3820d048a13d410a8211059d083622b8410835b222c43c826c82bb01d40b7888b04d9036e1a2881e8107113c0ff875e804711a439184a30ec605041d8401f8b9613f200dc9d3075d005e01480270076287403e80db0072093c00b8a2d1146287c0018453093612fc2978a25033a1a6451084290a02142420c844f0656091200bca2d143a01f406d803118ce310c0148c35005e2f8c01b8bb9004e2e8c1638343004a2d1415482c505822ddc5c68351175a2f0401d8b3706762d24173833f16ea2e241a68ba9177a2f645f6836d179e2f4c5f4836518260de41c28c3d189a2e0c5c28349174e2eec5e88be706b2303c1bb8381187631246308c71068e0d4c5d88bc517ba2fc41b78c1506f60e1c61f8c5118c631d46468357055e305c155829d188231546328c791922329c04188a319f6287c01c80330006093c00b88a3143e00e401b803b0052009c001824f0d1201d42a184b5048e0a5c22984290aca063c26f84a1093e197c247844905f613641fc401799ae00840ce86991442324c67683090bb232846058c7f197a0dd4643837d193a30e465c8c4719a631746738c6d19f2320c6838c99196a333c6718cf71a0a3474188820d0976009c01480db004228842ec8ced1926335c127803100fa228c7058ead19f6372c00b8039143e06b46b380331b1e356c01d80231a9a000c00f8011001a21fc445888910f200740428e17144e36e46fe8eb91bda3a245158e3f052e0a4c147826d08a63afc6bd822b0852369c284850f0a0228a47168e2109ea0914208848109f239dc27d85150036057437d8709049a34f428b8e7f089a3a7c4128163108a33043038ddb1992269c66f825319ea112c6818d2f1a3234ec1c88d491a7235646a38d651aae35dc6b18d8b1ae636846c38db31b3a371c6d88dd71b8637a46e98df91bca381c6fa8e131c0a387c7088e291c3a38e47138e4b1c6a396c7238e571cd239cc73e8e871d223a6c7518eab1d663af476283951d863aec7588ea91d423a647468e851cf639c472f8e6282bb288450f84530852143c51485090bb2112440f89cb139a26ec4e1895d1446181c0ae816305fa27cc185830713ea0e94328864f000e28e41ad82db0801006e25d8a2b143e114c214850f1452145451384fb09f239dc7108e2d0a12369c6bd8ebf1c7e3a2443c8ded11123ae44458dfd1b7221fc70b8ced1c163ab46e581ad1ace363c6338d5b00463534001801f003612ec51384fb145613e473b8e211b4e114c71f8e891d7237f46dc8e170bb231fc7058ead1b9606b46ad80231a9a000c00f872f1cbe0bf417d8d2f060e0c7469d8e7f18ae31646358c81192e32c46658cdf19ea340c68c83911a72352c6ac8d651aee362c6d08db31b8e375c11b86fb0e12093469e8d471aae358c6b98d871b3a36c46e18dd31bd637e47038e131c3e38a471c8e4b089a3a7c4128991108a269c6ed82531bca0a8c6fa8e4f1c0a396c7088e671c3a39cc7138e7d1c6a3a1c7238e911cae3a6c7318ea31ce23aac73d8eb31d0a3af47468ec51d320e54750850a846f12ec6d38e0b1b9634fc40f8d47139627346ab8a2319563a746b1815d195a35cc65f8cc71986361c66d8cd91b3a33c46778db11a0233fc6e18d151a22374c1c7838b1bd634dc6998df91a8a350c7038d551aa6384c6b08d5f1c3e35bc6b58e291b0635fc71c8d991b2a392c6d78dab1b7e36ec6e78dcd1bce378c6fa8df11c0a380c7088e0f1c3a386c7138e251c6a38c47238e431cba396473382368037006c289842507fa1e5c38487410f4a34f46978e811a7635246ac8d651aee362c6d08db31b8e375c19a844d1d3e20940b188451982376c6648de919be37e467a8e071a06384c68c8e1f0722) (q (ReplayFast.packedGroup 6 0xd461a18bb306a613c41568b8e86870d4427f82c7068513fe2788b8a89f734f43848d3e89ef28844d0850f0c0513d651185250d4a18ba278cb8100fa2e0a26fcbe317ca13ac272824c89bb0f3443c84be89b70f1c2b544d98a36167225dc7630ed20f2c0ef824c896f18e431b83b089571eac25544b5883e1832259c609144112be287860889571ec4126449b88b20f041dd445788ae116412244978446190422344938c0228820bfc59702fe166a111c6450c920ec2110c22304420922247ccbf19821934510417d82fa288a244ca2d06360c0a243c565143d12164da8a20880728742628403089713441264435816a0a4c1374427816a09ba0ccca25029604e40de8198881f027c50e42dd85ba0b7c12440a78146029c11a4409914e2872201ca1d098a04bc26043eb86aa0d2a1d3c8e314510c3e4148441103d090672789151ca108e61878a2c83630bf45164189997e0624660419b89da13bc51d40858b7e16f451d403b8fd6102201cc727048900965128689004900de27d8a2680630ec412686db0ecd00a63448672804f211441f824c804b28942a1845b0d560062011ca2b0dfa094c00bc917123a28ea007c029145a13e40128031001e009c0148a1f145a00bc00b80eb07ce008c51186b1006e169428c8599063a074201bc027004a00bc00b803101d60f9c0148039143e114c0118a230d6200dc11c803b000602140cd8485144e045444e8723092e08fa0cdc023144600a401b8a1f004e0094001803b007200c4017801701d6003c22980850d12289434c819b0bca08e4516824f001a06c417d84bf07ce1ac418e831b0912147c122872103a6289c3c9889d022908fe1d887628363115c21a8411081e1fb4135408584720214120400f945625341278a2b0046009c012802f002e00c407583eb0766288c29289c90d62287c001800f11fe241c0f984070e0610bc122823f049a13fc1d3417b98da320a011c0370076009c012802f002e00c40758039047200a450f84450482000c12783e708a6008c5138a25080604540dd86bb036216940bd859912aa0742042c083010a10ec4e588a11049108e4148aab104503ae0758a1c883b28942a1867a882f25440e844058e0e253421241b9945a0c7403541b18e4611743b184a3099e0ec20d5c829155a209a076c083091e127a018c1ab0062288c01d8029004e03b4358843b036103b60188a2301da171c51040ed8062288c0d589cb004e00a401d802f004a005c50e80ed0d6a287c22981b90d2228821f5ca230d6210d42f181648363288c4e58519143e189c31484050bca06c4512819b0d32114c21441ab80620fac1278003114e288c358843b03550fae50f802907d6250417e8a2c87d700c40178027004a00ec00b824f000628740768a1f07d61a4451043eb94461ad445181ab08660ec412686fb143e0a4c27987210872091421485011441090e0cd8a248357288c12184270355090e51189cb07ea209440f824d0e02058c11f862c8373288c50f817b037218ba0e8c2fb145906de25784b7094506b63dd842282d328b418d82fa80e312bc25b84a880d70bec51640339cfe0a1c7404031804e00a450f8445002e00e40178033006200ec012824f00e2287c001806b08a610a450f81690a1228820b4ca2d093613e44538a2d07ce0faa035ca1f000628740ae80ed03a2289403581b70a860064230847f090e28b414c828f0486114c2978429031e159425f841d025a020c12683b10b4e16ac36d8a291166105c28b867905fa279c4f6830b092501c650f8445004e0094017801700e228940ae803b000600a451681ad037a06ec0e08169086213e450f8453114e0f9c22583ea835b00a450f8027004a00bc00b8071144a0574229802102a228841278003114e00dc01d8241004e06b4513822b07ce287c0148011001a28b421485090a0213e41f58431041a091427a821505f5126e20f8a20892f04b40a084cc892728ec1458a38890329dc0cd444b8b4a05ec2cc43eb849a1bec212821505f5057650e81bd01d901c650f80370076000c01480270d12150c03888a702de0574355845b10fe22242548a2709a6133c1158453031e159412685ab0df61234414883d147600244f684dc80e300dc01d8039006200a40178027004a005c0198003049e28741f580ed05260a64147829703a206f40db8a2d09f2287c2a1868900321184121845300e2063c2148a2d0b2e112c50f86890a86006423084530aca16ac2d3818f085221fc44481ad0a56289c246822b090204fc4148701048a1404510444b893e12fc20e84d9091e28a4224844b0a2e04bc17e824d06161b6c51c8245144e0d6c16d850505691206246824d07621bec3ce88290e4220f420b8a3b13da19e2229c4531459090e5158243129a1c1c4e383b308362424290851b068a20a4220c13f0881115638288fe887b393c7288923124a0932211c4d51165036e38389c701b50fae50e81cb01d905860768a1c81bb22641f5401781ba00a4013803b002e287c01c8003049e05842298a2c82c3287c24e81611441101e2118a228807289450f819d0d32058451040e7943a295c0734335931e2b4c4ca41618472107c51383350229008e11c8a1f0d12150c0c78a27004604561378a8904d503760148a1f01ba114c51640dd804e00940148037007600bc50f8017022a) (ReplayFast.packedGroup 6 0xd4a1b7ceaf1d650cee7568eb281430284631400b8142002c63242c186763132050c62506de0e1c1bd80a105823052312c33b18a5188e19d8c4e86a73ac41a943f99d460fe201bce93006d187674880368a773a3c29d461b9d1a14ea019ce6900651866733803289b7399426d450b9cc6136a26cce6109b10e467038390871f38141c7444d9c0611342858e0e889b113470d46119afa14ae27d8d68870b34ec1c243819a720e021bccd3706f1145e699837689f70e2429585171a6213ec6a045178a2e3542295cd5b1ab90c4667c831086cb33dc1b2434999ea0d22256ccf1067d0e2630683890a5633bc2568cfe8a5714ac686460d99b2182e6618609995a181e64b852f99021416635837d98b20dd61528c4686b32fa417342a589fe0a941be837518162f9c1ac42a5854a30e227fcbd109e32e9c5dd42c7966e0b1a1cacb35058d0d4e1ca835309fe3af21a9c3531d890e561ca84f109fe3aea278c3531d8500ce0198e7d0a0a39ca019c0331d0d136e26d8e7b0a0a39c226dc0331d09136626c8e790a0a39ba26cc0331d050e461c8850b1c250e462268e1e871f0e3c2858e10871f113470e438b8716142c706438b889a38621c2c385071613ec6a4438b8a2e35621c2cd5b1ac90e061c0838509f6351a1c2c5171aad0e066ad8d6286f30de41c084fb1a890e0628b8d5486f3356c6b0437786ee0de427d8d4286f3145c6a943779ab6357a188c31106ee12b468343778a56346a1b2c39106ca12b468243658a56345a1a4c38f069212b468143498a56344a19fc38b067e12b4680433f8a56343a19dc33b070a0284608837886770a9461e42e785ce0e041bb836518190b9e1528c3a858f0d2427882c7067e0b9c19d852e896339d418f8e76893722f428385d309f90f3e00383ce8813000439587030db10d0e2d284d88577268451489a706860aea14cc49b0532102224dc85104e10cb650f85a909b50b464d082d0834702d40a581bd0272068a0f3c24f0935078600081e703c10bee00084b082b7053c0ad42cd865a287a0b9ca2305920b340b942eb837a0baa075c2fb1459039e07380ea88d711ac514432b91820caa00cc01914490b3e1678a2a8c0b18bc51146038c56288a300c607144117f63028a208bf3182c51045f58c5a288a2f9c629144517be00386c48ad715ac50f425584aa289a2f6c0010db10a1e143895a8bcf240451545e5921228aa2f1c9031455176614589e28bab001438f45bf91fe28aa2dac90714550e3614d838c8b6319dc51245af8ce628921eac89b07a9049e09281268b3300040f043ff80060ffa2cac28511650ace1598a288217099c085425784ae289a12cc259144d097612e8a268a7f09ec29f459184a2017a01ac24f0069161e15d8a28856f0adc51442b5856a28a215cc2b914510b5e16b8a2a85ab0b5451542d385a628aa180c301145915f617e8a2c89fb099c27e417582ea288a2bac303145915ce4748a288acf159c50f45618ac2287a2b4c569143d158e2b18a1e8adf23ac5144565853627f2004c0091415157e33c8a248abb180c510453991c228a2072c0e51439038e0718a1c833f067c51241a1834228920cec19d1449131e2638a1c8823094420844cb89962872260c4c1143913262648a1c8987130c50e44c58cf628921c9c4c514390db633a8a24869b19c451242c580120e4a06cca1f0b5624cc2b340a186da02845f680d717c62f945f784d7143a2f3c5e98bbd058a2e8c05b8ba4814314e41a68bcf179a03641a68bcd0a7202841628bbf174e0d2427882c7067e0b9c297833b166a293459b40d997722ef406c82c481432e8c0508ba48ab7376c0138ddc8ab328943398ac70ced155e05980af0469155663385ad18d1154e004839281d303a450e43bb849e1c941f283ba865f16941974547874605fc2d4824c8a7b0c04516452f8a5e2d221a6c34d17ad00de01b8e9a8a7700dc74c4539869a2f62163c2c716e913c62788b848437363c10d8d908a6f32fc31e8cc08a6b288431b85090c1514ce35583db0b4114c60028248895b33f40e08cfa88ff33346678cbf198232cc53d8caa87e7363c3d48d9086af189c51143518d5619c218fc94f063e28aa1a1c1ed144d0ba6516831d05f50b8e4ce899914750b4651489a7144e07b415942af84ee0a3413941c9944610ec1f941c18d5e28940e081c914461adc50e42ad82b2055c11a429585260a5450e843b09810aae2928596853b098451340d594520c3415940cb85a228aa063c24f0775002e2988533053a0aac1608c17055e0d441a1800b018e0ab41718bf517c62fdc5d182e901962e945f2847f16e5032e5bc8b9101962e945d18be517c62e045c180d5095a2872065cb9f17162e745d98bc501962f6a1a1c343175a0d5c06b8bc086a30d5c06b8351178a2f740058bf68a670a946204531988631521b7c2a5187d0b061b78531069a2f741608351178d14c65f9834d17ae2f345e78bf117ca29ac5f1434d85822f0c5e082e9058b0aa45d442c185520d0c5d742a9869a14c429982c1058a14bc1544533858e2dda298c4f1170d14be5a283e9168d14ae68480071a15145e6a680051a9d142e2858a1d1c120a64705450b9c12229c70545058a0a28a4736893b1cd5141673582391cd900de01b8e97090a3a5201bca29006d13fe75b829b1d710d4e75f80091d81)))) (q (q (ReplayFast.packedGroup 6 0x2e922b9c8b50cf615ca3feca25026606ec0d047fb943e0f043fcc6910ac51fa672787e91ca11fde51281bd013a067a3fac2c706120b942aa817a8fe7225443547ef8436360c6b38d6e8be717cc56483568b931c8439282448963172451043d19146225408a400b8612310c3f7800a8613287c1848a20872b12c451642c7858e0f441ca47778eee289a3f8cdff111637f23f7c2c1014111ce23983e10d6d1fb64c289770b7d1fa6496892b04991be636d86f90bd907ce0f985b48fc30a0413a47d988de11cc12246f3861e14e2378c6f11445131e0fd81df105107fe0ff81e31051130626380f909811bae26883c90dd61aa655284a2885f288c21786f289ab134c26a8a3a8a1b143455286a88faf287412683dd08050c1618e83048d53288431b86a88a1b288431b850d09651f56383890a8fa724ec3e747d1943e24e428784288f9f08e4514468f89a61a3c25447cd83d21f320fcc76303f21d823e6c1f50b311f2e0308265049101b650e843b00d907ce0f985be8f93169428c83328ee3288c4e4851c8ed31dc43b447c786d60d2a3e2c07b00bd1f0e50f85a50a120b3454e856a8f830c1c51c4747944a06ec3a347398b4a093209fc81f0e7220a409f824c8f7f272c21d881e8f6f395c72c85151c7a390a2fece431ca50dfe16c82e786b60dfa154ca210bfa2adc30040d78552035c173476f8ede28823d9cd6f1b051ec616c858685b70b6c51147a9886e09123c8c51b0b6a07142cf478f9c62390a155c33b06f503ee155852501f51e3664a8c9c8f17070c210418b8bea062c1ab47878366071c16c47858296053411a47838f2e2b6c3cc478187ba1e5a129c18b039a094a3b5ca210c6e1daa3becdb91b7d1de65158e3f0a2a197c7238e570e311dde69681ef1a5d0b6e219882502c617d216cc2db05b11dd6414813f103d1dce0d381a5147118ee4e5843b0392062c2fa40fb81f6167a31ac6350c751dc654e87668a3b288c31b851c8edf143c50f476d943e06a42578a208ed728840d484b30a12287a3b2c4fd048906d60da84b28c7718ec51d475f9ba637923adcde51be91d3621c82448e970a4c50e4749944a070c3a3c13300411cee18d857483ef07dc2cc47398df620a40ff879c8e6b06f403947318762093437d879c8e3f0a0413641098ac604242b4471d956e121a38dc29d04911c6630c850b07f2186c19d83af06f51c5e287856085b30b6451c415b829e288c3768aad02b51c5631c824c8e2706f450e47118a821514122470f993a32ca33cc67914591c363d38095012e13cc1ef879712aa15d450f894109751c2e516831d0db91bd61f384048887287421d882507ea110c26346f38c7217d2378c639086617d2368ca1d1142287421d83e70981045e1e487630da2045c55284a68ddf1064208411b87961d8c08d8486877f0efc06346ed9446146431b8604821b1d8408687688dd70f2426884a68dcf28742678431098d056e0a7815b14451b6636c8a2c8dcb10dc20846e1862a0c1236eca2d026601aa36cc133064a01aa0d7ca25034a06bc0cf415b8a32056a36bca230a4a10ec4e983568dab1a2436046d3943a02d40de80e286bf0d7c51346d1822e043425141438aba050c25946cf8f6e1ecc51d46cd899e107c252456f945219ec2b746cb9452287c287893d0ae51b26341841c8d8f029405482348d8b0c7c19287928a3b147430246c38d061b062a1867c8d7f0f0c06346bd8a9e153412245518aa215f235dc6df0dea17b235cc54b0a92091235bc3c5018d1ad612683b10dfa1e722b7ca290ade15cc374850d04991abe2b981fd074d1aa628685fc8d471b8c2f6469b8266287c341829f09891a6618686788d2b0d7c1aa89908cf72444489824c8cf315f4539857483cb07942cc467782aa054c11a467583d21662242c35506950d7e242835f14510bf645a82fd0ce70c345144671917622f4122466b8b8e28820eec8bb0e0217b20edc1dd03b616fa244ca250a861a0c2af43d9861a122214dc87705361a4c1ec46699c5e39021c5ce231c020e2a308cddf1bdd18366dd8dd08c1736ec6e646099b2a36aa303cd6b1afd145e6b58d84895b12b428b452f998a336a295ccc519c114161ba8cae89ff326465744fb993232d217fc2ff190513c66248c60850b0a1462d43899892316a1bbc33f0c22365a19fc33f0a56360219fc4f1067e0ddc1c48d3489e313ec6b6433f870e0cfc3068cf2870f0e0c3058cdc87070df43048cc686fb0dd43038cb086eb0dd42978c9a86eb0bfc2828c8486b30004381879d0e861b6217fc2e506fa31ba172c28506ea3172152c25100260e5c1724285806e0a9462541ad90fe0a140d640a385fe28b202fc251014601940a6805e803f153445c82670a42141c00f420d8fca106412885d7086e083217bc38305ed04a61c1812885530aa41c342e785522f4c17384ff17d500de154835909e22f52019c033006d1876019861c8c33186430e46679c963972331ce4d1cb5197e7258e5a8cbb38a471d465b9c5238e232ccdf90721195e6eb8dea8cab37646f446539bae37a2328cdb31b91193e6c58da08c9336346d046319b1a368a317c3851aed0c4667383108c5b33a4188462b997a3342314ccbb19a1189e65e8cd28c4b323c652400b801631ea1c3cbd306b10aa61c382a917550e1e5d38bbe86a73abc1a9437b9d5a) (q (ReplayFast.packedGroup 6 0x19a247cce4f1ca2249447c49158ad62a742b445118a222882345c6810d1628ea487c521083524361ef85a90b350eb62d385ab075924264f885cf105d241e04e8a1c920b28a406a830d00af015c2c348c5918a127c23c8697033d1d962d285668a07022c04785410a06147c3b2467f8cfe1a742af49038ba6175c12249018a1218dc2d2853e91ff148c27e48fd89c2139c21e4047943a0a4c023803501820c9a3bbcced0d2e33aa050c777014223ec62f40a1814231d247dcc6718d229d462b48f99c9e0bc472848f788ca1afa3b2c6710ec923d6113871e874f2bbc1d348db8d4a1ac446d8a248ba302ac08a41f58e1207d43c943ef94560dac1f743bf8e520efa238c5d1144111b62368471048923c645188a104d6236e05a8a1c8903289424084208e6b1cd45124839944627242e3851d0e2a181225ec8390979206613e82728c572874450806c834328941218a630341189e3158627197e330465b8cab14f632a232eca2913420e9a32dca211342050a0a0c4a30282128211cc23914510e461c8865c86f30e4432d434986920de23bbc0a118ed197640c865c889b206471b4385889a377c6f9438187021ddc1c28d7890570e046ba481b870235ca226c44d10350e3e6fb838e8f2302e446d445f816e117c50e437393ae0dcc5114479816e11e450e46978d2e288223bc0b708ee28722b9c57314511dbe3c88a2a82b705440ad469f844a1f3217dc8bf0dfe0bea32cca250d561962239c54508e5100e04b84028c7725542ba41a983521dbc2b1450d8a1a2882269c63b14450e4e22d869f09a60e4a365c30d0d951b263648a2483bb1f8c0ee46998d3228b2181c31f06050a9600682a483cf0f840f344b18fbe12c2110c7af04421ee441543bb878a0eea178c2f305e1229e4538a2491df172c280854909f90f661ec8a2c8ccb054414f8665004113c618484f091ab235451145f38be6288a475c1bd144523a64e3899491cf228c4508895143a02d413840ad815a1642472c5010ab9238e4e383b491c328b446fc30d0af923766fa838e8ec30f343b048db817608d2283c50709f923660f9824c91af16a42ce48d5837a05e23d8ca29071a1ec22d0c10f01f2168211cc2b50b0e144411c856291a3053c3e348cf852609d2058c0ad016208d226cc4d90cb5232e1208a2a84cb099451348c99bc2231e40d8df1089923162528a99094d1ce62d487388bb717742ed8244838b071412642659bb609946ee40fd97ca2f8c07e84d714391d6e6e9875b071d230e28a843d145518466c78a871b210e2e308838a917b28942a186a50abd00e63948038916728941a68ab10abd22c62fa8abd0c0522be2e284390ddd22a623184190b8a22a23fcca23195214dc167ccb31991062650f83cd0ff106060c4818114710176167805d05a9167e2d285190b3d22b651086370551062e51184c10316110a00dc01b144522ae3ed87df048922a63ef843908211f0618587c088ff333c23f8ca91965229e0d08a5d00410a8e1518a1c91371a4444440a7846a029c01a488f87ca031e2a283c1018d0eee2a283ba911321e41e684a283cf15140f3486d997e191c660484987662122288c511143d0bc617082f114560924491886c910f379472b8df51c8e0e3c442c8191c69096653f8258910728ac18e82ce910328ac18e82d483ff07fc279487d81c6296c072487b80fa207a43bc895103d21d6158825690e7289c12e8a5304ad00a651286b9005121c6046808910e228921abc6a706ad178e51585e5157e178a438c6830d7216ba436c0030499218e38285ec90bf22542024853944a173c341855890a3253419c440b8a86102a427c24507661c1439385ec908f211c512484d8382181203ac3cd00e921064e589c71081212e45a8849938e265a423c6a5091121065158121144520d61f98d988dcb0a04115826c888b111427b44b188de1b920a8c4b102a2288a370c3070dc1112e267844a906703d407b8a389063287c1868a290a1e24f42b1482f8d561b0a206c9c9081920b61cd871e8a9711c42a583e30d6d102e23a840a905709ec1264827816a02dc26247f183de17242f64779928e1e943c14719944a11a44f885588cb3116c2624395872a1de2311c3950e3113663f88658871738843f8838a895b0e5426c444d8fe21132184c3090c450e0e3bb84ac86f31ddc1bc42c786120b1c1c18ce087031ddc1c0462f8eee18ba160c3090581028618480a0867f0c243bb82c7067d141618482c70a090df618482c706f90dde16383090eee0ddc6d54285858e0c24142438786120b1c1c3481d858e0c241c18cda85ff0c2416382fe85cb0c2416382e4806f0c24163803681af0c2416380d686eb0c2416383751969189600586248c330e5430c4033872a00ca30ec3950c39136e1ca84da8a170e54285465d9c42197232dce210cb50e3e3f8838e87231fc46fd83909037388471248199c42389a40ac46108ca09122b2c8890ac907be0f78a26839f0dc418c8297039e0b12090c12102150d461a88a24902704e409d8234902311fc6498c9c8807287404c83db0805202e50f832d078e16a440546478c96191c126480f929e01aa406ca1f0ad6202e55c8486901328b4192813500d5201e1f3894d0f2520164e584331045200e51189c90a4a1812400ca270502096a26bcbe509ae2f8a3ffcba308be) (ReplayFast.packedGroup 6 0x140a1c0c62d07010c4618883808c5f18b431743f9862218ba1b7c3f906dd0cee1fc833a8ca326cc328496d936637124acc9b31b85028605089b686cb33941b2493798e626d2498c96d1459246e23b891a86a30d4451248eb8b9e23aa0e6c46903991cee39d8a2c92130c3449b447588ea242245cc93114591fc604880930fe11cce4f08a24877b22e41de47298e5225622a5c7250a950e4e1c98a1c82231444088438393f60e0a2eec2270e65006e51185dd08721a9400d4a01844e0a041364917922e39421abca2308760d5a4e7c07b01c5207640e8382938b273c4e24911999214aa238c91108e1132e6e58dce8133287404c84ca8693089c19b42c7858e0d224ffc0170bc9033e067824493fb0a041cd826c937b32fc660848f137905ee0bd84fa93f7324c40e49f9844e20624fbc3e10b2d16de28584ad0b6d27d628583ae93e710dc15149ef9446274c21d86b10a4a17ca4dccd9b1371278622d86a713c122ce35288b2872b22141ca49118f723322155ce310a16390c0198e5307f20aaa29dcbe502022f8a1d7c033095a0fe429d836f075e0d4a082cbe3020604123cbc4470f2d1ee629b8caa8a5f14bc1c146fd9456244437e85e4830f32fc660886d030e061429845c3889a391a297c9d70a5d0ef62e183bc8f5f363c6c887b90f5d135648c84d485e324941784835906a26e24f4cd8313b9278e671836493c3170434285b093bf31c44da49dd9b3226e24edcdbf1b9d188e6ce8653136613646e1865f1ba6188a4ecc17b193d275e0bd84fe85570aac25689d18a760eba4e6cd711b0523666e788879b3226e46df4623910e188a3b7ccdf0691148e0bd8c9f196504160828a38870f0e1c1c145078ede23621ebc6a50f910ef629185068447088c1de43bf87ae0efa1b6c68314410d46355835115960db2304c6070c1117162e185c5048921f643e8a1c8c0332fc3008cc080b3008402c8242937f28ac37f89be938b1ab400448eb944a05442e388eb004122f651285df11792706288856a8dcf06f405a80208d9f363c3678d9089fb147c27e42b78b0e0adc1af86e6937f248c2f34749944a02d43a449bd8c8628ea4d8ca1f0b4a14242b542479456146c4928246935b02d439a49a5943e16a41e384869243248c2ea491b88b611a44d6474b89b2197a2dbc0330a761d2a2d9c5b30b6e09322cdca1d0d560dda265c44b08060f6c55584ca821f03e4087859a807f26c4126400f801e00fa2cec0f90b39245e48d892114750f0e23383c3094123c644a88f087c70f8c35f47f5924609323d7c7af04991d2e1fc83af055518f65158e3d1c86245a30dc61b075d02de4d280b70fe90e563a583948c471d2c31146098c7a1822163c0b7134a0b1a328c63d0ca10a8631e82a08a0b02dc4d2850486fb02dc4d2837c850b02dc1424387816e26941c3481d816e269440e42ff816e269417f42e5816e0b9206bc0b701ad05ee4d2817a86eb269405b83748c4b2694312400b934a002c6478ca687f31d2c1fc43af8e960eba4dcc63d1b5d26de4d28c8a936b269464349b38c7a36c24d8c6fd0d6a2a843cc49af902a22ba24bc7070bc90ef624b83bd088d00fe01f8034935b2874149826a935709b4532827293530a4c05a826a8faf28ac28d8913048d1c5631b87148dcf14442ae4377943a116c45086e70fad0cfe4d2863d016e0cfc304861106ed269e39786c88a5714ac1a446118c2235ea3a5c74b14563a744ea8e9e8e973a741b98e9e8c7b3694513822b1b4d11fe65c847e828f107c0a384a5894a2a6c25441cd88ee116c3a58114836b07340da46018c7a061c51141478aba051c30049a598fa054463f4811944632ac65b8810934702ac141826c81cb0404072499f910a391a4cdc72b0e5a09124b1c0bf013219ec4918a29061a258a4caca25037a02c40cf40d5945207b406a497d8a5e0e0a4bbca2903da25da4bcc3ad0ad525de1aa858692df119c396888e92db204c2be496b8dfa1e620f1c1e30402178a4b1c35503da161a101ccbf030a33020f8c1f10406178a4b0c15115a61ff24afca2b0dfe178c101842292bb091445585ec925b21e444582728e8f289405a87468fff02dc50e8bcd09ae0b9201bc037016f2e8c5d287ff016e2872238cc9f196624b20efc1df03fa178a0a8c15108e228923cfc3e711421e7a4adc81b1b0d1cce140809f04e11cbe2e585cd048900de01b80d709ae2f3a36bc3c30e5221e43b344738e5211ca2dac72f0e661282123c24715be16d21fdca230d621b5a0f5ca29049207ac1fd495988ce1afa4abca250d0a15624aaca250b9e15624a8c3491992337a4a4c3ff04991dde4a4898a809f0954027825c86931ddc1a443838eee0e0a1b2c77706c918b63bb862c86231ddc188433f8eee0cfa1bbc77706ed253e51483550b0d252656689949287117443c886a817b21a405e826c837728940dd8020928302cc0228034927702d422f86d08937147c24d49378fa607e449ac3cd143d24c619281d08f1b333423f85370f19213621084811099235e1ef88d6925f191c51047fd944a1ff452e874682ff0f9c355817e8f73363c3dc8d90925b332c64984fe8ad3150c50f45398fa60c3429c41c5821207142b446d18da21ac450e492b8e5a0f943c94929945616fc57785e6924f005400883aa923b1ac42928632922f394c72a82411c5a))) (q (q (ReplayFast.packedGroup 6 0x1fe21c6c1a707192b7e511851f0d4a1c542004add8ab6000c33f442183821a942104adb8fa60c7c18041a3834620b256cc6f107612b5e455886295ab140c12240778ce2268438d406380c601dc2c8440992721022568c28f04ee09c2567c7a7076d2a1e5438301063e16fa3c0c7a70f012b3645084f2959702d44674409881228a2474c9c711d22b344c54217842e085407149fb918e27ec6f148a782a2229a396c72d10d20eec50f472d8fba225443c872d08ce21aa564c3e508092aa647e8916952b287c35c856295171a9420e4a87945a0c741804a73844e28ba0a4c1cb00960522215c4190949104620a842b082102de05b8a1e93ab0c6416c437386e6275451546bf8e4a1afa0b1c1630cf52996451821508491c4e1f483e70e26038a530c07d150d295e0508c4305811ade01c86b68a5714ac51042c785fe0b1a2a9c29311461c1c21243759552289217fc2ff06e9022e045855294a70bfc54548b39166289208dc11b143d29365328a24942f025c50b4a3594a628b2504c09114ad103e44a840e916f2a5450f46a3916e1a8a431c8b710c5157e2af8a24938b116c5394993949a28924a5ca611449153e2a78a3491632824512436f86de2892334c94b138918f6334863c8e37264c575898c8c0b22c4511440194461004302429991160a6233fc71b1bb50e565148e2d072910b633f8a248827104c216456f945222d44d0856e958f0c342ba4ac5871e378c4a2cdb90c150a1e4a28286958322d44744abf826a06e22d0c5a1049929be263824c912709ec2ad44c98e720cca16bc81300d50b4e4e38828835b20dc44981ac82ef28ac16b8a6f05a505d63d383fe819f02fc264405182ee033a021c051008605d255dc27f04ee0b62207c8a31142103c1384ab983de095238dcddd04ca1c6a55bc6fb0849132650e844b049a10c42644ab5943e1a241e685628a1b28844d0850c956719d44094aaf8cea1e42556ca1f0a020622555ca270502019412a46eb8dd60932554c1bd0f0a0082553c5cf154b26844c7465b9442173c510850f0d06196a2ccc599046924f644a89c70e0e1f743ba468793921a1a3e7c93d0f9d2a863e9857c953b12a425182b11116095254dc29f0af92a660b0832700fa228c4e587dd103d1a4e6ee8ddb0d1a1a4c54bc83b108628ea54ac6911361218e3718862952711cc548c32b04892a3e43c86ea876b05440a783b48f3f25343cf4a8d8b8e27241da4489944a173c2444a8b86ea1dba544c89503552a1e44a8236950b21ec0b04483912a120a52fcde3118d27d616e8a2a920b0ac412a47bd945207b4482465d8f7a2882204c50f0cb909661d9824500761022026c04d04b1213e3ee884e932f18d452f484b934219c44cb47bd8b9e1a0c27b47bb93421f74425463d9c7a38cc721863d1cb227d20dac143036a0932177c7bd0f760bba12cca2700a20964542478d993a204465c878c807b00f40218256950b014402682568d6f09143ec86b684d7117c1354471914622641384375806e0c2462f89df193e0dd42388a2091671af44594a83943e150c3e14a81879a24e42b64a2f850228ba53fc5cd0821134e51186a709a514ae1be852a903b32ac40e4917922e393a051c31d014529f6516831d060128fe6b38a3e885b10b420846a38e061a8a412c899104929ee2aa8a1e8cd705440dd866b1445297e1718a5e8f7b18d43de82ee94eb0f3424f49438072250a539c6ab0da929c612783b291ff222c4d5405780ae0aca2a9c3b311fd0da614883690aa529b61fa8714949b1a2452644c18542194a221c4c10885168e39c85a294d716a42b34a698fa615d2532c68914c9299e528848694cb20542d74a638af2121a530c68908b600620c5c8a30526062a1d3c3a70a7117f65158e3f0a2a17f252fc5d91475297614f81d091cb172c4724a518fa615d209ac13514a1296e72f850a94b310dc40f42cf993a0b3c3b74a578766218a52ac93d0ae9294e192880914a201aa4e7ca1d026a04c411a8557139d294609882348abf173c341855e949f2644579898c8abf16bc559855e949b11a42d74a4b99920d9225ac6390969281640d8a0494930f2426884a2948300dc52045f5887617d218fc31f1459291e6ce8650948b25f429b8a2094872884282853712f9290627889de947f35ec1f986088ff332743fc445587661152412c43b1049026604c824c936f0e6c4db46878bbe263a1b7c9e70d0e157a1a9c36f06a528f64128adb1045285e1d88a16946f288c35285c11419201e0778766820b04145f246f591421bd23dcc7071142201a295c52b0f720b1a51ac3e511ed00fe1d8803e9467025c04c4a319bc20e3a517c09f119d27de35589f6943720ac6c34a199bc60e3a50bc3df0f31283651185190c6e283250ac3b10e620f7c3c14401955a100224bcbe503362f8a1bdca2b138e125a19dc33b06f5284e51285cf0d0a1c62508c51b0bcd283e51285c10d4a1312087c10f049928362008aad0dd9282e3fc876e94131a1432c4a0781ae0e22502cd87140736744ac49fb9b96182a4f0c227136f09f44d549b580f61642315ca1d07ce1ac431546699c66390c72c850b00660dbc1a989d1095a394c72a85151c5619a24d9cd670b6518b66ea8de48b67145c1f989dc875f394c1d7445998ce16cc63440478152011a1f1c72508b20f8a281c0930bc2) (ReplayFast.packedGroup 6 0x1cbe044872e934f269c51245cb8b962b7a295c2ff0a5521c64388a248d03150c34e86810cf9165643f85948fb7230458844bf861a12fa37bc541160911be3ed86f6882311bc2084a118fba2842204c409145124964928a2a90a32144515408b8bc2022a50bc095142d28260468a0886af22641ab4a65863e2992351c7210d45153e392854e9607025c58148ab913222ac435413d827a0622431c7270fb6218a3f9c7230fe515b639c85090ad921c623288709627116c5e74a95943e1a0c54a4a8d916a2a32558cc5f14f6277a542c7e5115d2576313895c8623278c188495d92ba0c424fbc0d7061124765118ca90a6e27da48ac43b13a624723adc5c1011e1524280808a8bdf1c1c169437d86fa17ba1cace2d0caa13643ad83948b2b1e8c271859491af245450f4823863e0c7420d481d8e861d143b187a7076203b4411812f025a127a1acc3590a86287a290c94d11ad0d6651389c708c211945588a8508ee0f4438383b30a420d1412285c9141225341ac881d0f3a1d140c74aaf8fa62ab2290c46108ca28841d98521155d2c462908850926b24d411c4a85839a289a522c543143d20763838721144e0f4409f42138d3a084a141c28304dd1a3628d813f8ac604fa193c32711462a122f7ca45103914c607e853b0a62137a25fc7d3126a12fa0b7ca2902de242c2df82e10b0d04de09b867a86e31a342f742c586e20b1235eca250d7a22c2504c093068a2822587c07108ee0062586ca1f0e72150c34187c3049a0f2c1fb8b0b890e14443e982b293730f2c24345638ac61e4a43dc723142917ce2f98a228d170f340a043a1943a02741d0815c88f311e423480208c0f004c006839b066d13f6122850109f90b5e16b8a2c8b5f27744dc86110c0d16460a78a131441087e126850f134219c4357421d944a073434285ae8433288c358851f0391084e10f821d0432084c2d3868b0bdd02be057887b0b212af64e38aa693e7009c00187ca86db287c288836d0ad50d7e1af835506690ede1d883b7129a0f7c35a4075883e01d2354c9f31439129e35484a6921b243455e88d696131a5c341819e960f0a4c05a822704e92c1628f83f08e2f1f4c1868a29143e1a4438b4b03818624ba257ca210d2212ba580c3e70d622bf2266c3e7099917d64e585f495ff315c2aa8afa92bb1e344f1492b99261e32487c88b04d90966515890f04b11fae1898319147110463f5841091271c144ae467f912619fa43bc707129a24aa0f9c1f31bb5192638388768c6318c432486111b0d0e2601b838895fb10ec266c8a10999188e40d864f1b0e0a8431142cf944632ac0a78c9319aa0b3a3fcca2519ae1fe43b74afb98be277a57cc9e306ca1fe466a440b8816289256bc31f15d12b3e3f387dd13511b0635286c0955f0fc450f4a9780ca164252cc543143d292614d844693ff2894355841c935b26b451246f7912a1c0440f46df8dee1b7c4ae45f38d6210ec2f949f7996e33324f4c519120125c66bd83f313d1168e2a185a291cb19ec485484188961982397c68914421cbc28784190ab91b361ee8ace8d1f2884342807114522bac51046618d0a065a2cbc8e5143d158e083879c8ac328ac45a86fc8a0f28b418d806a894b10ec44c83f488ab093438a84330c65105650f83cd0ac10d5e3ef8a588603091401c8ad684cf324c29541f3952e37720edc8bf0e061fc20cbc41f094905be18f8300824b287c35c80e59272143c0c44041943a01040724121907a1752085c35f06aa1c6a038ca21143e02d450e80710b9e271205dca1f0a922ab2041c3b311d101c60cb817f143e02ac1e68689016a287451381950176074418f8aa108ee2b4c33686610ac6063c288812114422ab40b7892d02161c2c3368197154228845568a1f016a2874041854b032a074418f80bb144e2b4c34483cd031e158c288812113da279c23b892d10fe228c1338a2b016a28740558791155e00043848245084a106403884a50d1e1bbc225897112f627fa085c3e714ca165c384812502162aba0b7c54b079a1a24366816f1492106429682448107288433680ab143e1a240cb8aa10db226940b4819503a20c7c0bf80bb016a289c56983cd031e158c28881210cc2287423b8aad010625c44bd8357021604944fb81db03e6141c122844b082a12921abca2b01560f3434480b5143a0c7c23b8aaf0e12083c1a285e3125a0f841d286cd0a8d020e3368197154205fc0558aad143e1a241e686d9134a05a4515819503a20c7c05d80b5144e2b4c0c785630a22048450e80830a22042c09289f704cd020e5578709041e271c211892d010605ba133c10b024a28ac42084548243287451387e70736099c0858841024a0d5c090879f145511561068455048923961e68562858f324c53d82c691bf2394510417f91be28b2087c17f021d2bde12285c90a9d2ba614f806a89fb1c4427e4a958a1e2a52300c60115d12bd6395848295e728b409988b895df089c24247cf945a0c342ba43a78f9e0e9a575ca1f079a1f42574c53710da288c001820304912b2e1cd827d15952b9e37f883710510e8e1ed85a907450da60df832106d128463728a268f3f22843838775103e0ec421b85c90f3d24964928a1095cb28ac4e987070bcd130e50e83e711421ac421d84c2855b0ab41a54ae38fba23a2419c29710651fe60a78a211926)) (q (ReplayFast.packedGroup 6 0x1f1c50f8c43161a2c8404a878d10da278c167895b1ade280c6c18dd313ba37946df83791b9e197c6f0838f110a391c72b80e3144a1a0c2e788c70e3237b2071ce310bfa136c019833b13a2397c25640938fc61c8438085ed12fe02bc0168a251442173c04988a3112a09ac4ab40938fc61c8438085ed12ea024c3ba83b109e502be1138a26812700b45128a21009f013c50f40498a860f5a016c0b31456024c0168355144d00b651387e313961c040168281044e103c0598a2b11a2012450e80b50e4223d41528a210b8e02bc2798a0d0f4a1e8c35986a108420b8c3b540af8fc61c04140872102de0c7c0e8409394460dac0a78aef144d013e3418a82809322843df403b8fa629f2017c4330c0900b649d89cb0e42077438087e3016628ac00e8a2706aa0f443df81ab103e13cc3ba807d076200b43e984bf143e07bc3a2802f143e14641708901144100be15a8511093a10a2016c0b3145624ec4e5862b003a289c13d87210e020f442798355044e07743f1863b0f260fa401682270002261c4b4857d102608fc50f857f015d00b62f687f10e861d1415985870a2200b401781c703662aec12e827500ce1ec434b8428805f0ac42c380e3064e0a5c147804903d603fc0808abb005e1ec2016c25504ae09dc13f87cb0f0e00b4193829701fe0b62017c697093d00ae01581ed144d00ae0158a27055a0004017823f02fd00be513822704fa02cc515802b061a071449d827511460cdc3958093011a00ec50f8a9b0c760d5412e804f15de0dcc3808483151213cc3df813f0eea0fa414e822104f6167c124820b038200ba156ca25055a0234049803b13e211a409e42ad93c228743538a1f0a86252a017c02f15310a961aa8001102604ec11f82ad054a0dcc03e846e847f0564409402b816628ac0bf8a2306d608fc00083410cee16440158337144d08fe5778a2683af28942e788b0838b04cc18241a18d1608fa0b7cb2d0f5604fa09ec8790fe502ce37a8a1d027a28940eb88bf0e0600043908a27016604f40eb816f144a150c50f416f939222fc4a687030a4a242c51286a50bbe289c1ac834d13021a8c3f88a2906aa0b844a782b50fa614440c48a208167288c1b58a2101661c840ee40b394520d545778677016605bc3f886f9138e0f443ba8b0c82df02340498344827b04f450e88a107ce25343818424827b075c220813d14460dac0a786e3144e2bbc514413d82de110429288bf129a1c0c4e4890b03fa07540f781d7142e1b8c5138a2906aa0b844a782b50fa6144451089c90b8e1c5409e836b15dd04f627a813d143e068434b83cd085105be2208525117e253438189c9121607f40ea81ef03ae00040a8815702b2053c19e80b11026288450b86e310721c54514816f0842180c17087d30d2e0ad428884290bf21d1409687990b0607122bfc2b1115911063908a0883af02340498441166e075c2bf4441868a1c0c45f87210bd9075e0eb81d50e0622fc4a684511446053c00087ed132a1a5c22080010e0622fc4a6898903ae075440e4441942e289c3468441138e2144451851b016a26b42ee874110261e6403d87129313075c3518a28903b271c428817f0a36204c09f823311e11fb60eb81d50e0622fc4a686a3142e289c514807107a211022bfc57f0fd91d063a0881c8fdb262451283591442173c4ab89670d0a22fc428851b129a271c38181d503be1fb451049898e4228223f6ca17028e0932346c94d138e214444a868c88a32724228457f966e15fc45188950bba289a2bfca2506b225343818b3907be15fc45f858b10a115fe59d898113121fb42bf834c967722fc381844096732534381842488832534169823710a20dec28d8440966f2874450894d143a0f9c3818424966b28942e786c88f17289404e878a932b28944ca81390341077637181dc8d131a245124b33863615d2598ca470c221942052c0a510592cae01b8aff18892c5662b8b14958f280c4ac86118c22360a4efc47514390bb618f857485cf060c17682e6926f0c6c56348fb8a22143c514835501a9153650f89390b2d126e2a6849a8bd3023c04885e914991fd651585e7124a1fd201bc03713be24dc47d83888f57228c137476f944a02d40e180208c9b324c51089510ede14dc65589d682c70dcc5958163104104de09b8b2a8c87191c321864d0f5628ea597c5c1108d2cb644a813e96570dcc1b585e496530d644aa4b2792fa29ec4eb4b25943a2f3426b828491d30d144744b2388321184250417794560c6c0bb4b2181ae00945e746898d12107254aca1f12722a5258fc6df10212c76158849295d71a445754b1b8712275a54ac3c515291f7e3ef864890f7225443d42318462204c4d64b19879a21e43b14b179966292a06bc0d713be24dc47d8a06962b27dc62f893715fe31145034a41943e310c2aa8a4092bb18944ae431189f61b7c3138811062125666cf895892db367c4b646519b3e1942415cd9d12d918c64158630962320ac6c4481b903618c2582c81b1b110d9666583648edf332c3b74a5794ae328256fca571945002e52b800a8143028465046df8142328a27dc0a1001502de05b84fa89ff02dc27f44f1816e327a01bc03709e10c2601b830881af035c27845c58fa60c7c2ba41a3813a068a2b6c09b0ad90bfe36f824484cf0bfc13343a7874e28a227ec5c509f9) (ReplayFast.packedGroup 6 0x1fc63af87ef89b223743f6c65f133e134e30c8e57085f0cec12dc50b06fd038e331808500060ab451485cf143e288c26986a7139610bc1268a230876272c14086fb114220841fa883f0fca08ac3f1896504b60ac407146639b72021400182ad145228ac34c83f31ace279c4f68d7b18860b0450f86830a2a38fc72f8ded1c5a28745e7809f01ae372c36f861d11ea150c649878d0c5e193c150834d0ca6136432f861906760dfc2858e57133e23743af86a313c61c2c66a434d943e156c09b834c870b37841c2444d889a198a3efc44d1c911f6e44286628f97221472446579baa379a314cdd30cad189e6e98de689f713ec314461d89f6189a005c00b0c4d186674486188c373a2430e437f9d12186a043c08706fd038e0718a208adb224c12240a5957e28b2009c0130149030e061856c874f0c341d347c5951628921ebc0d707ad0a9634882a48113022454a46e78dce28923d8cb33145917a62f48a2488a31144515472f81221cba3d5c22503c91e9649b8a2c8f372cbc51240b7872a02da278c7db145510462eb84108117023c045420b841616521cac03709e10216515870b010a009450f4085945602143858cd4810b0ab45148a2b18860b0427d8bcf01ae1b7c3138a1d013e372c6dc89e713da1a641f98d671af6287c3418e5f1bda0fe432782a111ea3a241e68c930f1a278c35183950a86287c5148ddb1bba099433f883b05ba025c042848706da1e663e9846a8f0308a43e245ad8b5a121a3a0c6a708b61d02042cddb1bba156c42180848c4b18946df477f854219522dcc7010efd04de2ad85b9026d1a366b3868c8e631e04398478791421092156ca1f0a86287c34182ac8eff22843cd4761879a1f423aec20d0d791d6639189aa8a3b288c4e9851d15b11d3621c881e8e871f6c57b474187ba134457e4719944632a429b8b1684432aa42718220871b0f1c0da40f189d603c21aec3cd003a1d8a144c30b06ba0a241c64703949614dc16746ef8016189c6498a568d47359c6bd83f314091a366b789708c970e0c2dd462586fa16ea2d1c51b0b45188e29d861189d6061a301c45b0136180a2eec82b0c2225b2275cbe509d62f8a01fccbf198216c4325803e8b9b0ec44b5824c8b2b35ec50d85948b7735c46c188348b6333045818cbe8b3f22d455e459587e6280a2c7c8370c69041e0838806895324bc58e436386c60d2a24ec0b30e9a036a224c9d308721f7a19cc7090891068e45a8345157904060bd864c81df0a7c15640c990f2243a062c0c514561c1c4a68a2b0b1e24a44e340c587d2372c19c85cd083228a4716849d1d1228ac2308a85041a28745e787e50826164c516869b144e17746bd868508de16546b3804f0dde01f451181cb1cbe36e471e8c4301ae04046bd8a2b138e1c1c4a6813f179e27dc5118a1d039637b451589c70e0e0fcc6e58db9144e38f41f4877f0afa20a4183830b095203bc04f807910fa0c9c47c80c91066031413189411bb6068c2dd410188c217343f286ef00fa08345e789f7150a288c209846f1bda0fcc34288a3113e205c369887d1bba33542d881010b3e279c11044a98efe28ac4e38707061e163c2f3449d867228b41068a1d067211842c985cd143e12744bf86c2893b0ce423085930b9a1a6c5138a1f093a28ac4e3846f0e0e013c25487d30b1e2a1a254c9e1079a089c34284a9135517762ee8a2c8a3b288c4e9851c8a671d742994603817e21022f6c6350801177e4998486867328ac4a68339118222fc57b43398b1e0ce22eec1cd0d3622e22ddccd50b3d07ae65581ea8b3f2c7c18889e30c4516564e38a2d05fa2a9c34c8a288aff1a3c1a4454d858e14dc52542c793b20b1a299ca270eb209f40f68905094101e650e809f00f113d6113835511a1005600a89b689b727744b644bf8c5e193c15044ad8d0a279c4ce85648953222c14081a0893f22442ca446f88d211ba24ec227143e0f3424e80bb0fa619e224ec7230e421a142e488150832083450e89ab11160a04250446f93e204f2220c35b0b0d107648d841c858f32ac65982c706c904de09b855a8417286c105442b94f6193215accab05690e3e6b7838e883b23fc25043d794f627620f5c9d903d5058e4ec817a826f16ec0f940f9826e058a077c0f901dd0e3e5888ac6869b142446b42b599261c3c15a4305868a020a167ccab19660d9453d82c79926275a15aca7b0c990ab650f850f0a990a962878a8081df03bc254429d99ae1a3c66a40f1979e035c6498c9d1966288450e82c7122214ec0c34079943a01e4078816083bb1c840ee413d8fba04f20fac3e503e909ee113827d119d09562d48532847f2ca4512422191fa230c27489168417280c3f7895883d732cc32641c78276284c51041c58276289414f89f1038a264c50f41c5827628942e78a2083671c0c2b1416f84ba21cc12b82b111161a1425041018d0a10aa07fc91d192a1e32071c6830a96237c12240af80e211dc20e409389ca107c24f402d84b6222c3b0402b8e4207740168a25015e024c0f786db0056289c1aa8a21143e2c34341815f108a0514439825d111629d2015c02b01261b6c0f78a2706aa36e40578c930c4a28840168cd5144a1c840ee8e2d0e021f8c6e583f31ace02cc51585151c7e35ec6ee8a570c4e0fe432782a10ca6038c1aa8a251442201458640e39446))))) (q (q (q (ReplayFast.packedGroup 6 0xf343488a2311522ba452882cd155a269401c81f90e2a00bc1264257935209ac4ab41c9944228b4513822714461ac439985c7139627bc1068219141a072412b86f1145620e418d89a90e762ba450f87d30d220f342cb89a5068e121c2fd824d00da16ac2b281ad114a18d2420caeb143d05ae20c816a81cb039450f48059b7e0df42d947318e6238aa32bc60d13f5132e26586568f5f372c31442ab867e36fc155474b943a11bc4d442ab8c16373c32b8a19055517d64518293027d1356225891f09a9176e5828ac68b5b194c28bce2d1452230c3d7880489ab135422544d186fa145a24bc74b0b6d074e0e985be84eb0e6c13e8274840722843f1820284af17d4511413d88ba04f2016c02d04ad0fbe71683ef1451100651186a50a9e10020a4ca1f063a048c2a185ad029105d626883dd02e90a2e1a2879e84df36e46df828b04de27c46f64431851e10c2145cdb91b7e11bc6f680e2820b041414584968803288c12285db0a3e1002412c7dd1396209241cc8990fba250a155c99f1cae297c155483583d21e42016c1ef005920ce4f8829302292086050861c8c5b2f945f184df09da18b240ec31f0a79203e39c87f28bfb1dcc3af45b79c7e38b45148dc11b9e195c46e899f1cae16dc2fe8e31128a297a404c81303a11146515846708c618840f1c4510489077e0f881df03c5188623386208fe72c2c46b45778b8a15dc243440d90d2119c20647b7816a0a4c08a443184ee09d2107c20f10310a8e21882a28efb177411943a58526155c08a42338c021df2118c23304610a9e15383a50bcd188623183b288a31c1422845e18eaa213a10bca61042d177e29385df1475078e51586ff03c6248210cc5e1043109ee05a827a8717315c3f942659c5a28a4314860b09b2297c3338e310c421edc721838b0b6e376c6ee82651ca6211447c44bd977228745e684bc900f2ee4592480594061fc23fec90d049919a644f86688fe7287c621855516351486728843d11e6148236ac46913e21b523f6c5bb1b7d1f7e4a6852509211f2e409817e8f7f04e403547ad91ba38b432a88c906f200ca206c463081914ee29d837c899b116c3558431099e133225ec4d7067d127e25e849e8f5336fc30047738a7613ac33f425f9bb6377412f82630fd51d364b78ad4884f0a3c21347318a2a232a108ce2d1b7238fc10846c794562534228450b922e088443f84a2806738b45148e310fbe1edc285837f00660cea349cdb90c0236fc1f989dc8cef14944a683e70d621242331c9cb129a1c1c29283b31215191e37a8e3f0c01190e09584a08c7b0f7c1e884048c5b13bc00b42119b96084200dca23145614944a6801b08350fbe32a88c909b20fba310c6670c79187e14c81fd0ed118066e586291b9e195c3f745bd86122caa297c96f09f9137656f8810885f1a344ed43af9c7e28ac5148e2d0a2a1fb2162c8a10e610a4614882c480e7286c03942f386fe0cea130cddb1bba098441f8a7b075d0976333842f0c32393c728833b05e609741bf41bb944a052c0dd43bd93961d321a6cdcf0c5a28c41bc87ec83e7287c34981f3069a16f44dc43af8c0214ba180c99f1cae142c32a88c909b238c42268e43075d06a65588b1e833b240c3dd40cd83ee0d5a028c085145a067402889ef01990676512814f0ff903360428a25145a04cc0dc8a2a80e70fcc5234051945a0214512813300a20c940e84051810a28b45128133154201440428a1d145a289404e8133038628a44708a2711ea067450f8a2714520d5411380cc80a328745138a2d09ba0214512809d02661c1c0e188f5112a01cc51189d30892287c0ce872310c601440428a25145a04cc0dc4051835201440428a250266203a028c79300a224a20d4c93903520ef41e2830089bb02145128a2d026606e451540d39bb6377412f82630ee5033606980cd157213722afcdb914be182c5938a3e8577190c3d68646855b187c310881e84bb2b7412e4273861a0aea042c08508dd038e6e580e284df195431687ee842318a4305837914321fb2098cc4301ad02160428a2d144e04c41128229026a22e2098c085144e0ab45148a2d050222e4136827302621b1c1088674810b021437a826e89a722843d480da885f199c269426f943a289c140809f04de28b451380850e0e10bc1128229026a074418e80c514c910be50e8a27013e1c7a1f7ce31089a1f2c3db8619085d0d4e1bf833a806700cc33387db0a2a38f212ec8c90a1638c43db425b9c621f2a054cd7b07e6193a042ca27145602141568a290d3e20240098a34810b02143858a2a810b02a450f80850a86157a101c7010f7d02a650e8dcb015228ac04f8bcf055a28a46dc80850a2a38fc72f8ded1c5a1a6447a8c93040628ac04285cf143e1c2c42342038e16310c06b8c9d195632cc6bd83f31ace0b0436f861d0f1a18bc32782a1143e33544f186a301c636fc4b88d6f12a2013c1018add0fe502a651580850b9e287c38580a881c718a46e784d90c4e197c46e8619133e0d4c72b825a8153211c511408599260ab451480e30cc60214716804f145a372c6dc800314561a646218a1f0a2a38fc72f8ded0ab620141408a2b063a0d5447a83ef044e25cc4c087c701521c242118677004e07a412e48058e161fce16080a10c3a0fcc6b38d7b19aa2c841fc878d0c9e278c15086a30ca6) (q (ReplayFast.packedGroup 6 0x101c6498e3f0a2a0cfc32f85b68063000c0048a1f1442288c4bf86f7006222a401c4031944a01c411f400380062884511819f00e228b4004897312fe260c51280b510820abc018829f027204ec1d58219003a28ac1d88a1f079a1a440fd8a2680630abc4208a25016a287c51180311116289c11388e700b20edc51540318762210451280b5143e0f343b18adb0f0628543c486c700b2289a001ca211446287c3488a2d033e01c4004897312fe260c512825710f222a408b829f027204ec07282af0dee00c4001811b07ee289c3e9851106aa0e5c159846b03de07a4083881301621ca4031884f13e900c6454897f0061045e004825713d627945108a2310f2287c1e68691145a067c4c181b10fa6242458c82ef022e11e40e0880302d228aa018c879079a00c429741178282045a12bc071144a08fe3db8a26822f045c126419f9452210451040718c56288a016c739054900260168a21033e1a142e78a1f079a153c420804f138a28b45148a1d005601c451088411452287c0cf85430012118454285e9144613d45134009943e067c2a18a210b9e1a140168a2d108228a40158af7144e02ec280822715de1f4c49f893307ee0dcc1b583990b96288c20088ef0df61a9445989850c7623c40d580090b1d01c6515823f06b20cac0388af7144e10641138aef09420dcc44582990e0e0d143ac8775076d00ee099803a84631ae435f82448053287c3858028824b077409241c983ba153c24d8345135e2bda0cfc02d1442067c0e48a2b143e1a4437a8a1d135a0a7c3e1802d07e635ec66b8d6717720c2452086df0c3a0fe43278a1f188628840cf81c9145628b442086f5179e28743a38c5707120f5c23f89e312b6291c51280b504620cac2aa83cd0d2238f45138dcb192618f4080855b1ade1a342ee875f04ae1c942e488f1003a036c20c864284af372c71685551772397c10c80bf127a137c6f6837d11ba28fc4cf8dc11b9e09946dc421991e20eda0e4c19f144a28844208a2909ea289a0cfca211446171c0e48a2b04321dc40e088db0042067c14f83008433288c0e48a2b005a28b4512893b09e20864392849d07a2289a10cca21005a28940e48a230b8e28ac4e482af0762287c4a6852515ca1c1c49d8a15142e289c12682270c3d07265168a211446171c512802d057200ac0e48637139624ec5068605038210e40cf8a1f0e220c020e4c2b90a2a28b401683f31af6335c6b38ca917720c245108a230a6e13ec1fc864f04ae16f436f891d13c6256c5238c570b8e28944208e2d139624ec3158a1f188615541c489d9141635bc34685dd144e1ebc6e58e5f055e0be4391872507a237b426c81c91446083410c85c883932f3c6dc8dbf0996373c46e87db03920cac24e42f9944200b451682b90056210450f82f9179e2894511893b1952095c1f98d7b19ae359c5dc83090a6e13ec1fc864f0b7a1b7c48e89e312b6291c28a855518ae310c1c489d914161a346b785dd144e089c72f8dcb0f5e0f34348862b1c5a0ec402c829f03f621e414c8db91bda0edc6df84d91c7e132c6e7865f11ba0722180c6970f850abe51184330c7218120fdc355143e272c3b480810ec607bc3e9893f129e1fcc17085a70e721bec0fd84f3113e22444cb40598762089c1f58367055e0f3402c830110f20a645688a150f822072180c7690ec607bc3e9894f057a14f217cca23041a08640f38244857328844208a28855f0d3c1b0834a84af28b451187490c55065e3d083b10896065a120c3c902e903a64e985250d4a115203dc07b01d107e61208a28839338b45dc8e3f0b6e0c043048773148501d626588dc805b28b45138a21044e00b40e48a1d052624b41578a27044e072450e8293125a00b45108685039a01d44208a2080eb28a41f585cf12aa0dac5228257159e28ac33e869d0d5a287c02783cd065601d414d816b0aee00e4435888d0bbe266442488f7077e162c0fc42af944a26b44d480b5053e287c4208691079a28a40b583eb06aa13d41b98a2b159e0cac01c823908ce217431082450ada1c1437c81ef0eea203a11cca1f0d220f340b58039108228a414f868b09420ac44da8813000207a40fb82450fe608e41df80c70ae215ec3fa41f9875209320e4ca2d03f228a415c8a21144e28b401681c9144a07e45148a1f1b720da46e5822709ea28ac71e820d065620e415782f919ae359c5dc830915e616f436f861d07f2155462b8c430712276423f89e310360a8426b87b7179a294c1c78d6f1bda38b472f8321143e04e422f879100020eec122432184da09fc0c08c9306fa26cc6df84cb1b9e23744cf8265097a19dc65542f999ae359c5dc8309144a28a457985bd0dbe18741fc8a1f0aaa315c621838913b211fc4f1881b0542135c106832b10721edc5e68a53071e35bc6f68e2d1cbe1b840d8830b0302324c1be89b31b7e132c6e788dd133e099425e867719550ae618a83070ae907e64208a20839307342e7882f143d01a61a78362805b28b45138227039228745108a230b8e0a4c12b8a13016a10c449689cb11522b3c50f88410d220f343a5829b14521d241aa802f063e0c6c1908a2b0a4a0cac01c845110d6222434584a1056200b414f82f90f8601a450f89bf07520ae41d689c080d3093439c859c805b289c1aa822707d6016422781b10f8201a4016402f943e) (ReplayFast.packedGroup 6 0x1c8c43c8479038228341d88a1515b61d8a08bc033022e051c076ca1f0656288c29286911396171c15788a902ca03b418f819f0a8a0efc3e1824d0dfe179c10081fd0dad067e1d981e28317287c3ee8991010621ac4cc85ff0a8a25e20b2ca2d063603b20a3ca23006628b44e585c714560c6c07641178006288c2e380330fba10345118033145a272c2e38a2b063603b643c802e819318ac5114099979e287453d853a80b321e434883cd02d62a4a019c03119ae28940018d6717720c246f68a2d1cbe287c621884114821a442aa8e2d0dbe18741fc803301da278c40d80991af60fcc4ad8a4700b202d43738749053e315c3e1838913b2289c6dc86a3019218f42ad8dcb0ebe1eb46e78dbf0d1a324c08040c99c5a335c5158e3f0a2a18046df868d1926040202cc3f31ace2ee418486df0c3a0fe440d8d7b12b6291c2aa8a1d022e1bd46b7868d145638fc6dc85db00b1026651280990f6e289a04cca1f10821a440648003143a02641068a2b076623042a287c3016100ce66b8d6717720c2452086df0c3a0fe44208e2d143e15546218a2d1cbe37b40018a23195224744f1881b028e35ec1f9862b12b61d245238c57071227645058d6f0d1a17746dc87af1b7e136426588dd075e00cc37a8657179e28fc52187730f5a372c6e74147944a051c3db8a26828f18ac5114107945a141c18d829f14cd03264208ded0062335c51280031ace2ee418480c91af60fcc5168e5f143e310c52086910aaa1b7c30e83f90c9e041c07689e312b6291c0a380c907e635ec66b8d6717720c2452086df0c3a0fe43278a2d1886287c2aa810701da278c4ad8a471cbe21047168ded0062000c10686f5145638fc6dc85150d4618046df868d022e1b9c3a3829f18ae0f8c1c481eb040613f20a3ca1d179e1b9c3a380b5053e315c3e1838913b2372c0a38a270c7a156c6dc86a30ebe1eb46e78dbf0d1a324c080414798862ee450f86910f860fcc6bd8d670612290436f861d07f2193c4ad8a470aaa38b45158e3f0a2a046c5298be517c61dcc27584e50ca6145c6dc411b9ace35ec4ad8d6f0d1a1df208bcbb90c561ffc0f5410781920fcc6bd8cd71ace2ee41848a410dbe18741fc864f143e15546218e5f145a21047168ded0006288c654891d0b8e18ac4f1874912b636e462b8a470d460e243d789d909b2282c3468dbf0996237401983af0cae0fec51f8bcf14861dcc3d68dcb1b9d03b65dc83090dbe324c3c640c9944a032450f88410006083404c8a2b065602c428d8850819328743db8a268163271c2e4879f03ce0d1204cccd717720c2452086df143e15546218a2515e6315c1c489d908fe278c6b38db909ae28b451387b7179a294c1c78d6f0c3a0fe440d82a11cbe1a446f6831b15d229444d287c30ab6372c3af87ad1b9e324c40240099b7235bc1c7800880b314543d44031908228a200cc9a1151900266c1869280072884001804f1442000c3428009145a00c44f8801900560164513822715de02641b58a2b0e861bd420c8a1d0162222c4d540b189420f3450f4099944200240018a2d006201645118a85003200ac4bf854f09fa287a02cc03100060d645158a27044e0d543e380090062000c5108a2d08c20064015846512fe288c27e8a1e8033000c00489f1144228b401880990032289c11383550f8e291402c888b019226ac34781d71439006600489731302000c56989f1144200c43428a23144e089c0e68a450d4a00645878a1f019204541e6874b031606dc14a405997720c2456980b11c5a01645228685064a22e450f8a690d360f3453140598b7a1b7c30e8c57148a38f45158dcb0d0a289c4f88ded1cbe279c4b9897f130227b46b38db901da107c07284df00c6016422c824d10661edc5e783c9053a2c3c5078285094e0fe434e8cab163e0b1c0f5822109d2206c6b7838f05421ebc26c865f143e310c2ef8383091e26cc64982aa81db12841e68a1e81cb291451589e713da1a1437f895f03e2178c50e82d310662c3c34e8017040a287c1e684a681630734513409990822882038c095017e051a031ca1d0c061aac04c40598c061baa018ca21108228a200ec6030589000e5108003143e1a441e68a1f0a121f0c21487d31535000e00e8a2d000600244b9897f130228940188a21144a00244c08003145a287c00e897312fe016414f8133027204ec1d58a2706aa13d4515832b00c60f34348895f089601c4515845d08ae09ac38288a30bc60c3c40f84b9074501c62538a9d106a0322031ca1d0f6e02d443c8869047101665128003144200244c08a1f003a25cc4d68a1d144e13d4515832b0f3d00c6018813902760eac51384f514561bd43838a1d0bc602d431e88f1061d00c651289ad143a289c27a86f51455007651088411451000e004898312ce288451180030c6e287c34885090965000e5168a23001225cc4bf89831302289451080710006287c39287210e920abc27e8439003a0a7c09c813b075623c41de83f50ef61ff200ec00300621c8c6f68a2100e2067c0048a2d144a210471683f319ae359c511853717720c2465484fb07f2310c01b86df123a278c40d8d7b12b6291c6e58a1f0e92155462b838913b2282c6b7868d0bba18a426c898112e61c844bf872509fa10e451e8983041a2f3c05a801d079a1a4472f8aa1004203b40e084eb02ca))) (q (ReplayFast.packedGroup 6 0x35ec6b38bb90612290436f861d163e18bc32789e312b6291c50f8555188628ac28a8e3f1cbe046c0f5838918ae36e4064c3f31af6359c5dc830914821b7c30e8b1f0c5e193c1508c431956288c72f80c9020904de2d48174807700ec01080031442045e2a78669022d00ee01080331442287c00185cf00960fcc6bd8d6717720c2401d85bd0dbe18742aa8c5718860e244ec847f0c5e193c4e28bcf00c637b472f8db90542372c09786a30e06324c0bd412f945228ac28a8e3f1c5a1ebc11987ef0d1a1d7c5dc8773192614aa092c063179e00cc5148a2b0a2a38fc0258d7b1c5a37b40018d671b721a8c049403b8042153c0018a21007619a408b403b9456288401085cf0d0a287c02783cd0a8600ec0108a1f144228ac34281250e1622f2092c04b07e635ec6b38bb90612290436f861d163e18bc32780631b9632ac0018021006628842e78a1f138a2f3c2a1804f18861a147168a291bda397c064895b148e36e4082403b9446272c45e86c1055e00ec23080bb134a041a08bc5cf0d0a287c1e68543065623a41a288bf0766293c40a8419133a266434084a110fe177a083c52d15ed04163518a1f0aaa2ee45208c431456145471f87af04661fbc346875f0ee6156c17289a503d600ec66a40c999260322049ca7b0125018e3158d6717720c2452086df0c3a2c7c3178c430ffe287c2aa82c7103628740198a211b720a8402586a319562f3426b83951966289c00180210b9e27144f389ed14521a1435580af08b6397c3018e2d1bda045403188a318ae100c13388c30d1a36fc32340639cbe28740198a21143e36e41e6804b00422284001820d08b6173c3428e2d145237b40828a2b1c7a031438383930f0e142c18f860103a236fc09980630d1904164508a1f020a152c1e6845b0d0a0c740e88a510d3602ec0c78593048a17240cb85b8820b152435c8a5d0b921c0418e80c50d89018e66a842a809700840198a211452012c03182930d4a173c3428a1f015e045451340a382be147c2d04063804200cc5148a210096289c50e845b0d0a173c3538a1f009e20bc057811511460a54542843b1396110c1f087e312f613f2025cdb917720c240318293144e039c66a8a410622359c58f89e310360a8450f85551886000c0108033145228841e6804b145603c462b838903d60e3c3d78d6f065638f472f8025179e150c65585cf0d0a38b46f680a313da279c41981cd015e1a7428586010fde36fc4d983830ee6372c3af40f1943e0cac2a185cf0d0a0c940518833015e15e45348486814721c42f483048097000c01080331442018c1498a2701ce397c6dc8bb90612335452083111ace2c7c4f1881b0542287c0128bcf0a8615541e68c431956288c2e78685145237b418d85150d3e073c0258c57071207ac6b7838f043a27b44f387b114d20c2c1838487134a16ac09b8dcb0ebe23741f78dcf1b7e26cc08283828097287c14981cb0096273c051814880c7008450e845b0066288434280030b9e1aac72f8db90c06135c5e68cab1bda359c5dc8309143e310c0278a41079a2cd436185550ffe1b7c58f8af313da279c163861d0c5e372c62b881b1466018c13382a10ab606b46b7838f0ca62c443af85170f5a38f46e781071b7e16ac4d989bd19260e1a073c0b50229007e00f81a281bf20ac11940d992e21df2064cbb9006e32746598a4b06ca188c27f40338066287a004cbb9006e0e244ec8cb31b9618a400487ef12221d7c3b985048127372c3148bb900121fbc2fe826681032f3c6558bb90712324c4eb8a2301e214aa019c0211442197420c812480632bc44c84021944200cc43c8a1f0d220f340b580310e4600840498021144a00cc22e8a1d037a119c43c8a1f0d220f340b580310e46020414d87dd08f20a7c03d841f118a138c270815f025e123451e40938d16223c03d829f0e221b9c3808a1d151e0f9c21f8adb0f0d01ee50f86910f86225439183b110f613cc551870107fa0914280832c8063008400180330fba21e40188a2500f6287c34883cd145a226c345816b0942289c15880c9138e0cac01c80d913d6037c50f8a2d0d2221e434583cd02d60cac01c809281bf016406f40c9806601ec50f869110f20f340b5868b145a00c4515831b0192045a06fca1d144a216c05a86e7052606640e3839b136a204c063c00103d209140fb80c7103e0fa403e86d280b321e434883cd02d60a6c23983b300b1036650f832b0072271c14d83cd0d221f7443c808310d6062c08b88390a8a031c45188970be228743e183bf07d210a406f80d9016a093407385c50752066a049ca1f079a024c3d841178636287c1e688790aea024e08389090e7101664e3889b00b20bec38284d50bc501ee0198869000600cc2338463145a008422e8a1d08be1f74018808314560a4c18d8a1f079a1a445128a1d037a21e40838a510b52289c21f869f012601ec40440c9943e1c9c01c85750e222aba010c0331446171c4e58117055e05c414f80331446171c08b80c913960abc0a38a1f079a1a4451280b5112a1c8c43c8021038228340d08adb142905c650f896f0d22225439188a90f860ec450a84f315461c041fe82450a5e05c419641478066045c0188a27143e0f3434888411446272c2e382af112a1c8c3ee887910d21a540a3829f0f860ec427987670df607bc4074147912a) (q (ReplayFast.packedGroup 6 0xee0258e5f1452132c6dc83f31af6335c6b3830910420fe432782a1144a14543858c570dea15541be8a3f0075012e37a8a2a80771834108402d8dd200b2018c03719263272017c02f145900b6371802c805f00c4513803b06aa287c1e68a21005e2894342800302a207340258063044e15643e289ff144628740a98293074a107402a897312fe260449681e9083e03945864063805e2884509404b9082288201dca2910822882017c031144e28840018151029e05640ab8a23143e0f34348803b14520d54017831b00960b5a017ca2b13a627bc29282af143a1edc43c88a9005e0c7c03187d3089e2a6c0e38813072e07a40fb85870fe616a43fa4063943e10a415385090a021ce41268039090e043438881d903a5012e11687cc807721045104033916a238a018ca21006228943428cd5007637b40198e2d145236e4513800302a2359c5dc8309039a25544f689e71cbe012c6558a1f188629041e686c9004a155458f83110d3a28745e789e310360a8402a8a2b1c7a142c0788c57071207ac6b7838f0f5e18043f78dbf0b660e0c3b98dcb0ebd015634f816900aa0e92025ca250d0a07343e28a1e806300ec6f680331c5a28a46dc8a271442000c6b38bb906121edc50e8bcd09ae0834018814d192602844108e5f15e6012c62b85bd145638f4403878d0c5e287c6218555065602dc295854d1ade0e3c40d8b11166202c404b809b009e230c3498cd709a100c63db8a1d1442000c51189ef13961ac451585f30636287c1e6869114a20d1c03688a30062045201dc46f0fba21e40198a29144e28840018151144a00ec53b814b029a012c51589c7143e0f3414d8691065605ac01c8063143a0a4c05a80930942062c42d80c5038a204c1cd80c6818b018c51587dd042e0742049c7dd08ce21a4041406394421a4443c83cd02d628ac195803908ba11cc45589eb00b1012e18d869f101100ee3ee8a210006054451189cb02ca28ac20680ec80672104510402d8a1e1a443888143005900c60c88506804700c44c54003800628b2010c6530699000e010846f144e000c010803314421a1402580c9143e36e45dc830914821b7c30e85430aaa013c621803b1cbe279c4f6806307e635ec7168a291bda359c37a8105179e02bc6558b1f023218bc71e864f0542024c00180210066288402580c9143e0cac6dc83f31af6359c5dc830914821b7c30e8a29007602bc58f862f0c9e0a8408c8e3d0dea2f3c2a783450aaa013c621894d1cbe279c4f680630b9e38b46f680c5080a22440978cd513c61a8c0118a1f079a013c3428e4f1ca2088448b89230d3a084c2d383cf0c822522011c6011b7e1a340f582e517ca2f8c26f84ed004604dc2c686c88127315c1c482c70d461ebc26c8147004228843428a1f1b722ee45208309145202bc58f85551886315c1c482c70d460fcc6bd8d670dbe1874317864f054238f437a8bcf13da279c0278543020a397c05a866f0c7a359c4ad8db9144238b451480210006372c04985ad044219820a3ccd503d61a341378dbf1ca2132c31688dd0706267c51f860d04b904be4a6855301cd02be2a78a1f06560d1402785cf0d0a1a94057863d01d204dc54283b3025e2bda09bc461102a0ecc097c5c90df104660198a290a2a012c064802114421a14001803b13da279c0278a1f0a8604146dc8bb90612290436f861d0aaa310c72f806307e635ec6f68d67163e046402583f31af6359c5dc830914821b7c30e8b1f0c5e193c01980c90dea00840018a21143e1a1401d89ed13ce013c2a181050aaa310c72f8ded1b720a843858c570712372c16386a30ebe1eb46e78dbf01021a3208cc62f19aa193c4f182a10d4604bc001802114421a1450f832b1b722ee45208309163e278c35183f31af6359c36f861d0c5e193c1508a290a2a1bd45e7854f068a013c2a181050aaa310c6e581371446072c4e38a1f079a2f945f184df0c5a14c427684ef0bbe266441e85d9147a061403e8118826f1d7c17288dd03d610bc1f7412f98ae0e240f5868d1b7e132c46e83ef1b96373a092c3f31af6359c5dc830914821b7c30e80ff0c5e193c4f1895b148e194c3f7875f0d4636e2064c125143e00cc510803b004219bc6dc804b07e635ec6b38bb90612290436f861d0aaa310c0018a2b01922a143858c570712276423f862f0c9e0a8429b8e5f00c637b46e5812f009e287c4e5854f0c06228421d87410406093427e897b07e904be5e7812f0d46292c649817a824b335409289e300960fcc6bd8bb90612290436f861d1ace0fe4327895b148e00840198a210d0a000c01d89ed13ce013c50f8543020a28a451585151c7e397c7168ded1b96194c3f7875f0d4636e2092cbb90612290436f8c930f19041650f83cd1bb637742ad883b108616a41ef87a707fe139c2ef40c9806628a4001802100c6012c51085cf0d0a38b46f68a1f009e150c0828dcb00960fcc6bd8d6717720c2452086df0c3a2c7c317864f143e00cc51080211b720a8403185430aaa013c62180031cbe1a147168a291bda032402583f31af6359c5dc830914821b7c30e8b1f0c5e193c50f8033144200846dc82a10aaa0f340278c43145228ac28a8e3f0006397c7168ded0e16315c1c489d9059e1a8c3d787ef0ebe04dc2ad40c9979e032462b8389024a2764167410599aa22c45e78dcb07e6) (ReplayFast.packedGroup 6 0x1c8457085c9102a1064209801b0b6a21fc39b89a5090e09342d38527002e048200ec02f006e0024510854f143e0cac1a2811713da279c237800302a20074020802f00121c1c4a68a17143e0f3401b854f14421a1400181510122118420c8a7f0826006c4d383b1142a1734126887f0d3a144c40b80170ea61752020c54f143e0cac1a28543079a007c51489c70d0a0ecc122898f06be28240ed86db13321fcc58685a70b56127c293402d8836106420987f5056d007637a8a1d129a015200dca21006e1a145914009944e00bc1f98d7b0006002400e814f19aa359c5dc8309192620841fc864f003616f4050878d15f2256c5238c9d006e153c62b8e5f1c7e28ac510815108de37b450f8c431082155401683891c5a040428a8d6f0d1a17743d784d90cbe010401b801d044e28b4515800900060cf4237801b029e287c0128a1d135609dc13f8bcf02a228842a7802d0aaa150c4208c4318ae324c66a8a790d0a2ee41be809917ca2f8c07e853102060b7408e82d5126a1fac1258183010d010651f8dcb0b6d006e0018009003a29e45168a2b0246220c384831d00ba220401b822702aa053c510868502a20cf40dc80a50aea2ba4077800100b6287c3e98a29079a02ec16f8815149a006c34d816f153a25cc4c081c113e6010c2118a3d1052092403e88a3008100765138bb90612290436f861d145628844208a291c5a287c2aa802f1cbe38fc1f98d7b1ace00746498c9d0f1a18bc3278063005e0fcc6bd8d6717720c2452086df0c3a324c3c6862f0c9e32745108841145214547168a1f0aaa310c01b854f08de37b400181930e162a8462b80bb071202bc2e482cf041a256c0408a471ade0362031ccd5004a278c50e8bcf12b6291c6218e5f011e36e200ecbb90612290436f861d144221045148e2d143e1554621802f1cbe0fcc6bd8d6700c6007466a802507f22f3c3278c93193a1e344f1895b148e36e4047ca2b0a2a00dc017846f1bda38fc5dc86a30f5e18043f78dbf0d1a040417287731b961d7a00eca2b001228b4017803700c6073c5dc830914821b7c30e8a21108228a428a8e2d143e1554621846f1bda397c71f83f31af6000c6b381950326324c64e878d0e16039c1e881d10afa13e43178c57051e2854189830b003a193c1c48181017e2f3c0bd8a4b09be14ac4ad8a47023500b651489a1005a1cbc338402d94522684204872f0059018e51080370d0a00bc50e859b08b6065c37d8acc8013289c5168037144600bc0048a210006024c4208a29143e153c34280af011e02ec031844f032622f2057c721068a26bc2e44093943e150c511815113960abc51b86850c561a9441383b107a20d742e28a1480c700ac4bf84fc8053154441383d080371a140a88a850036064c0dc401b943e00a435c897f12ce13142c982310a020fc430784b28013289c01b802f144628840e48a29015e00dc51180091cbe335471f802f144228dc0018151039228a42a7801b0a2a38b4352846f1bda1a1450f85430f360dbc4f681051b960492004c02f1446288429b8bb9061232a427d83f31af6359c0048a4100c5002671f8a23005e00dc51081c91452153c00d85151c5a18ac2378ded0a6e32a46bd8d6717720c24049845b1cbe2f3c50f8c4314821c2c2aa86df01fe315c6dc838913b21c6435180088127288c017803714420724514854f0036145471686a5146e11bc6f68685000605445dc83091cbe287c6218a410e16150c2aa86c30dbe03fc62b89ed13ce36e41c4810513b21c6435187af0fde372c3af40638dbe03fc6dc84be806f288401b8a1f079a1a4428489b108520a7c550403b8e5a106a01bc03b00060d040178a2d144a053c5118a21143e23c401b8ac90656127201bcd67005e35ec66b8a210006289401d814f17720c2464980a1123a278c4ad8093188600dc3fc868d1ade177450f80b11cbe0fcc41083f90c9e291c5118537195228ac71f88410a2a1c2c716838b12fa28fc0318ded1b9618a424b40639152018a058ca21144a000c01d8151029e288c4e582ae812728844208a2880c725bc031406d94461a8428e4063912a1c8c50a83b1163201ec14f8ada807736e45138cd7144a00bc1f98d7b1442359c5dc8309007602d450f8c43079a1a4401b86df0c3a0fe432782a100c628ac71e89c70e0e210431e894d065638b4018847f13c61a8c3d783d115920d143ba843d00da1f0c284829f154210a2036cdcb0ab604fc3af87231bda397c3f740639b7200bc1f98d7b19ae359c5dc8309188600dc36f861d07f2193c1508a21143e1a441e68a25007602d45138e5f00c6271c38388410aaa18f44a6832b006211fc4f186a319260f443858ac918ae0d141c481011b961dd43468dbf0996373c03687c30a120a7c229842880db156c43d8ded0f59018e72f8db9005e0fcc6bd8cd71ace2ee41848c43006e1b7c30e83f90c9e0a845108a1f0d220f34512803b016a289c71f88410aaa28a471680310a2a11fc4f186a319260f443858c57071204043468dbf0c0237b443c872312de05ac3868dcb0042376c6ee855b108a1f0c21f87d31535015638389c7016a0f440738ac9068a17d2025c9cb0e0e253445a85250c7a239201dca21143a135c5e68db919ae00bc5dc83091926028450f8c43006e1ffc1ca80b70f1a1c0c21586a30d1a36fc01d88411441)))) (q (q (ReplayFast.packedGroup 6 0x146431940b99b96024a009c329037e0a42006c00d002502de72c8a5a8163395c30d40af9cae296a056cd711621029672f8618812719443144091854218a2047ca470ca5023652386548113276423f40878b5e3702040c9dd1b8101de2ef8a1e80bb01745104073901a1fca038c5330005018e2e080e880b7067c5154057901228b202ac071144100563df8a2c8023004400a4029811a0222011c3810151006e00b8a27000628b44f08a2b0036288c1b5802310822882011ca291442164450983eb045e249c409817e803728ac001801b0052000c00b8a27003628b45158a1f0636008c52a8a210b8e1a4447d88a9134210a41ec8ae9096a0f1c1e082cd043d00a61ec8a2880470a4c4fc401b944e005c0018a2d13c22884509801b1452008c1178927102605fa011ca27002e000c5158a2d003628a4186897703da27845108a13004605640ab88e10f9e071c15f85988047006c5148a2b144e005c0018a2d061a25dc24282bd0f9d006e00b8a27000628b44f08a21115222544e587dd143e25bc47d86910b8e2684281884b0ce21d3425a899b13ca27ac17f870109e626842e3850d095e093425587b50c69005e5108a270046335400180731bda397c031801b0d0a173c71f8a2b17720c2413e8dcb13560894114805b179e287c6218a410a86155436f861d00ee315c1c483d708fe278c1c0802900aa14541ec80a9079a22dc0408e2d010e005c04789e713da015a047c01b143e023c00d80031456018c039827d135608941148a1f0046122435685cf0a8638fc72f8ded0d0a01dc66a8bb90612290436f805b179e310c62b838907ae11fc4f1802900aa14541ec83cd116e02047168555010e18741c080a9002e372c02b408f927e12b2043cbb90712324c080408191a6233455a4055908228a2014cbb90612000c515801b00c601cc13e89ab044a08a452086df0b9e1a14011805b179e310c50f854300ee315c1c483d708fe187466a89e3070215546e58ded1cbe38fc040851507b202a41e688b7108238b401481eb002e01544f389ed00ad01560118cd517720c240018a2b0036018c0398a2d04fa26ac112822914821b7c2e7805b179e310c50f854300ee315c1c483d708fe278c04083d91af6155401481eb143618741c080a9002e32ac4208e2d03da0c341e688b70a2a37b472f8e3f09121c6c085842d0d5a26744cc805480af36e42ca87af020a1fc202ac0570d9e14c432580de8053000c5168081061a01cc515801b00c618ec13e89ab044a08a450f83cd0d0a150c03b87e70046173c4e586a5108e1f1437b833506de00a44f68815133209cc168870105c214443ba81ab00aa15ac41b8526810321045144077945a04d41744023944e006c011866d000628b40398a1f0d1e1a1419b8031044a204c2be830d106228a41e089a100ee1cbc3384077800628b4039803100361a3c19b8225102615f41868a291342173c02e4023944e000c5168073143e006c34785cf066e00c4112881302fe2a8451485690a1e1fec011407388de006a031c01b0d0a173c0018a1d0d5628b4031830d00b605fc2a8868f027204ec198839d144d018e4208a2880b7116c3558689143d01063f188bb0669006e5108063144a016c05a8a1f0d22010400d8003144e28b418683cd0afa2a6c09d8139073a215c434896f02d6050403d405d943e28a4287869100061f4c36586af00b9018e4208a2880b7287c5168a2b00c628a4001830d144e14547168cd717720c245e68a1d09ae04c436f8c930f1a278c0208db900b618ac62b8807056a16541f385551cbe257405482a114421a444508d7b0036289471f827d0606310c55b83cd02fe2a6c1be88b7027204ec2dd844b073636fc05e86010946215c6f640639082288202dc05b145501761c6842880b728945168133063a03aa020ca2b000601043d28a288083210451040318172181a010c5c71549007638987928037016c0018a27003a28a45108a25003602d46dc8cd714562ee41848a2d1cbe1e94020830d0332287c6218c570b7a0f4454d8dcb0c760f342be8c930aaa00c41c486df116e04ec3c6895d02020e744f18631002e16546bd8a2b145214547168e3f17721c8c50a813d012a02fc5e7855b09be008202dc01d1442289400d8a2b1446272c2e382af1442000c5138a29145a1e941868a9b0afa04e409d8171136d015648689e90499007600e8a2c808718444be401d9442000c5128a27003602d401b8a2b143e007451181990086093c09d88eb0045010e1ce801d144606f450f850f0d22268405a896f00861994222841900ed010e405802302a2175c2e988eb120619c44cd813b00021aec3bb839b046a0e7c05684a902f1008e3488077083213da00ec9cb0b8e008a00dca2117722f3450e81311456000c6218cd70ffe397c71f804118ae18ac00d8841145238b428a87a5003a04f46f640378fce00da020c70b144900de3ee8336803b36e45dc8bcd143a135c0988309163e278c1888631054232ac6bd859501c629ec00e40218c4a0082017c56903ad00763258dbe803729ec0f540179af601ca004c691079a21e40b54003806e28840278a27145a00bc00486f5143a00dc2a78a210006089c50f83cd08de02cc19582451356222c00d4003806e153c004870714421a140018151143e045c1e685430656279c4f68345003a) (q (ReplayFast.packedGroup 6 0xc7471e83f300a201747168db9110e132c1bc8dcb127a373c21e8058811727240188a1d0fba10ec3244071806227bc50e406987e636e446c855e80bb01444d087dd145a00cc4b08ac0807335ec50d859500ba0244130803880b328c40584045896e24f415683b106e2125429a403d8fba11243968082806302740e18a2d0266021401882810ede10d43c5803d02961c7c416822b008a250406081d1063a28ac38389c70dea0c9a01eca2d010a00c40998c93050210d4028809d0cd637b466b8a2313960abc01e8c430582028448e89e31af6288c29b8ca913de2f3c06b870f12a2286c41080230c7a0fcc025843d145238b434c8d670f66136c05c809509b22374058870b1c7900f65158a2d063a04cc0e840318db200c449e809d145a04cc042878b0d2e22544a6885f0c7a1c8c35a85890f8500ce4d080328043272c010403792b6082c3d983f3006d00e626c875f020100c65168a2b063a04cc0e8401b9396185c53640198182029a004c031002e002451088a900321cb41d940198012005c292801b000600f45108031003228a43d288508063002400d8a270f6e18aa004c01b0006005c5168a2700b2287400482fd027604e45654009944200c450f8009002e00f41958039079a21e457189f100b228743488a23000628b400d89c7144e02d4149886900e2066413a84a1076a093c2ff856d0eaa10a202cca210062083400b80590e5a0eca02cc003003600f45108031143e117400b80690f4a2b8c4f5805880eb28c40854031800628b4034830d0036289c0188075027604e4409839b0f56083c2ba407582fe000a038c003145a02d414986e7033204ec13a4037817200da034ca21108228a2030ca2d0006004401887ca806f136444380750161006e01b80b5144e000c00b894d007a018439687dd003628b41868707138e28840bf8a9b143e04ec09c8691079a09d445b80690bea020c42a816a80d3225400b870710ca04fa030c037144e000c00d8a2d002200c4409817e806f287437a80168037005c01e89c7144e28840018a29116a006c010893b006d01766bd80c7139a132c05c8118803728a400d80610036288c5108003143e1a445168017145222d44e38a27129a1f5c2b0805d053e04ec09c880b073a0e6c4db824d08be23c406c405d944228a450f850f0d22000c5168017116a26842be8aa100ba0e9c21481510b9e0f043738903143a07543dc4061807a005c51089a100661cb4481872b116a1f744e38707129a1f5c596401b802e00f451488b5144601843ee8a21134200cc39689030e561aec4e383b5112a1c1c4a687b90ac6287453088d5125e287c348850f0926107c33d801b0499018600b8a29116a28844d08a27145a000c0188a1f0d22143c03087d300ba0e9c21481510b9e0f04481800103aa204c3dc86e7143901860018a2d0062005c2be8575027604e440982cb0736079202dc5d70fca263a01eca27144228b400b800302360c344e3803d00c20bb439d8a9b143e1a4447d80710b8e22a45108003145a287c47d8691065a005c292808b00b60f042b580690dfe1c54078873880d328b400b80030b7e179c4b489630369018601e8a2100c222a450f80ec80c300f4513800313c218aa01ec11b007a1a64001403d944e28840018a2d1446287c47d8691029e046c00b8355138e07b4186811d13c206f407e82ed15360cb439d81b10aea04ec09c8315072e01a4195803d145a000c5138a23023a278408d80fd061a06c409d8139029e0e5c1f5873b1442287c47d869115360cb400b82ed138e22d407c403d8f7a03542c38111022604a417b8127007a018450f8691002e000c20f8879031200241e185e080c302641788969130e0bd42ae806110e903f65138a210006287c08e89e101f904765138a21000628b450f88fb0d22046c00b89c7061a287408e82ed15360cb4017807108ba226406c824d0dfe258c1ab873b0bc622fc549411d943a287c513811b145a005c4e38003061a2884383894d07ce2a6c1a1811d06ae03b208eca1d1142005c4a6870707ce1e54001834908be03641d840718006287c1aa8349044e0f3422f80710851046e5148841144104166bd842b0f66041207cc895002e1c1c51086fd0bca244c07c824d083e2684249411989b2040208bc2c91c79043634c800282170de4058c99f0fb602c2081c75f0205040632f8100819f096c0674101814a2374080833a808729ec021410587e6221a058c0af01620bca067c0b7019e38f428a81f881ff1acc1ea4043979e324c5108bb90085033e22680fe816f170c33380a506760dfc05780b7019e1e3a081c8dd020303bc1bf40ff814a02bc1a940fd801203b64b780ec81e3107c2fc40ef933e02ba076ca2d002e02cc54840cf8e6238b2005cadf001503160b1864c8103372c040409589960312040c0810996373c562404d812a033a01ec03d009a05f2075cc93104103a63ba8a6e81cf225443b40e587e6023a071c8630339026612381df0499010e1be80990085037e4e384f10515036650e84cf0545032603e83ec818f35ec3f640bf8c8a247c29f402f86862a7c197401b8a36242a00bca21002e02fc00d802f1439005e5108a27002e02fc00d8a1d0006287c23a868f069102fe5158017144a02fc5118a27144213d44208a28818b36e444340bf803618aa05ec715049a) (ReplayFast.packedGroup 6 0x15c5134007945a00045118a1f000e2874239801d02d2029a00eca1f144e22644e387dd053e007409c813b01560e6c05a8251029a2a5c0648a92803b287c51480e91272104405f856e8003001c4e387dd0062288c0558a1f0656335c62b8c430582155457d84dd13c60c446558d7b0152039c4a6870700b228745e781bd14c2281c06e8c931436275c02d8007145a02ac00e805f14520c342be8a2d1446001c0558a1f0656016450e801d00be28a4383894d01ce271c3ee803b127a1924513878110260004122887b023e249412982730551016e6b3885f0e460fcc3d983e907be1c4c26d81610bea372c07985b1019a024c33f897d0ebe28fc0438dcf14620e4402d8e2d019e0e143058db880b7016c071405f8e0e25344e387dd116a1f5c01d8b2d10ca1eea00eca2d14461f7450f832b00b2287453081bd0e0e22544a689c7003a28b451181bd143e268445a850f076a05cc584857515d22954084830d127a15ca00eca29061a05fc2ba813b02e60b2c0a8814f0f0a078406f826910ca007202cc0e70f721cac2694057873628ba003ca2b144628b451380070636004c3c08a2f044a204c0354013943a226402c8a2d14560c6c0098a2701560a2434f80570aea08a40a6806500be1f840d7880100fa0a3416c87c104c60ce40bb4059908228a2003c00713d62794432885b10ae335c5118a2d0156310c160803118ae287c2aa8afb144e36e471f8a2b01aa03f428a84f500f61e040cc8dcb192601645118a2d00f6289c3c080ab033228ac07e800713d62794432885b10c2287c18680f902fe019c54d85750276204c1ef839b0cea1c2415f84f304e61e843a8874f0446034c154824d025a051403f405981022f3c1f38059041a03b202ccc430582287c2aa8afb062213744f180a90d4602441f9870d1ace35ec1f38779016207cc4208e2d00b2373c44387b312a232fc66082bb1631020604088411c5901ee5158a2301fa001c432885b10ae21a450f8a1d07ce019c1dd8691079a083406c807b053e2b0c388824109062b6c21f407b943e0eec50e820d01b201ea033ca2d144e0a24055830d03da05fc31d8575027604e43c9831306320e6c13a87090f56204c3c28065155606bc400835b00ce28e207ec8411451001e5138a2b1446001c27a88411451001e66b803118ae310c1608a1f0aaa2bec0038e3f145603546e58c9301fa14544208e2d010204f45e740b1945a171455084250276204c384839b0ce902066dc8c430582315c50f855515f60c4426e89e301521a8c04883f31ace35ec5138cab140e037408287b30996373c1bc80590162098451f808081fb210451440ed95ae2bd43884007800e21045144007945a289c5158a230156287c18681ed051213d42be8575027604e41cd827511461f7407c80fd0f0210c449887ab0e120afc13989911376270c0038a23144e28ac516830d0afa1f7427a80ab143e03e42ba813b01fa1e0449887ab057e09cc4c889c31376263409c870904ea228c54d850f119a0a6c39184f30ea21e8c080400781da001c3918a4909e50406293856681fb04f450e40f9815628b4186857d027604e413a88a3153618ec2e985d7133603e450e8781126200043d581f5120503e62e985d707ce2bd435b407192b61ecc03840e990c62a4a05cc3c70e2d01c626d8095017201c201bcdb9006d00ee515870701ce271c27888950fba175c481803b04b2266c0d9851b01d103c64e588950fba1bec07583bd133503b651489d508821faa075c6fb03fd017602e8a2a81bf0b0c1398a4e81670cac059872d0489017671f805c81bb32ac62b8c430116281c21540d59956324c38740d3943e14243b240bf943e0f2c2d4871d017d031e50380c4818728a450f85430ab62b741e585a906da121c16f879881831a0c2e787dd13961b0423d884a817f034c50f405d945238b428a805c813b108406340979446146437680c10d62241a02dc9a115da169404d80971272143c45a851b138e218c33d853f00b61694287809b012e19ec28d853f0c7e268449c88b511da02fc431832b13d627945768983013a287444c8a930fb210dc25886a901ba17dc10487d101aa28ea02dc98f00b6240c2f58711078a030a06ac745050d034e1e58a6a81a31ac43e4409d809e0274066c1bd029e1cd4584829f0f85031e0ad8242818318dc3b5884c806b034401a40b5902600040f480cd1525029e51589c7129a1c1c06f83570a3600ea050c5250b8e1ac448a889909220f6c00d40998b8e1ac448a88990746006a046c9ef143a288c31c8433055e0bac453406d912a1c8c51189cb0b8e0abc07384490e0e0edc33184f3123e01b4223403f8a4a112401f885081172c5462b8a1f188615545038522806300c45134075820a373a038c8dd00bb136405840598c4e01d2028c449007f1cb41d94031945a00c4515831d0db900c60188a1d145a04cc0428071007e02ac0dd871f0ba220b411588a3049e271c11b8707086e0ecc0e8831f063a208c1bd818d061e0f74532403f80e200fc0288a2d02662382028c05d145100fe6b38af31af600c45e689f7011603ac0428cd707f20fcc3278a1d113a1c8c3668a2d195601c40998c93014202ac2408c4303a2035c18f8323062e2044387803f01a6278c4a8895b0f66136c0468a2d026601c404281d1064602ac240831701a6))) (q (q (ReplayFast.packedGroup 6 0x283404b86b30d4216142c189990f2d00a6391829b0b8e272c157887b001e254c4a385850b0221bc2f6401d8002171c01889cb000e02ac50f80270e6a0abc3ee82270502239c391801d01d60934180809c800b289c00380ab11ea00c414f80011396171c5158a1f004e0014157817080430a7c00cc87b049a171405f4005800e287c27a814f000a28a2003c031143e000400c80070a861a9429283330b561f7c1f2894d0a5203ec4e4875b0092018c1a280210eb60d1435285c7005200bc4f682e2805f020c23086c28053171c52786870cde22bc1d9402191222b9a00ec02f143d006651380071456006401080291ace35ec0188c5718860b0450f855515f62b7c000892b0a6e00d45e780391496256c1f9800b0c5e193c6e58ded00921a0c01e8a1f0d06007201ec0c3011e017446e875f0d4636e2017c02f121900e662b8c43140e0b0450f855515f6324c0b140358002272c2e380ab0062080c01a87e70e3d00d6450843b143e01242a186a507ea28f401a8a1f0a861a940af80bd005e043a01acb0108da147c12a8454805f2b6c05f40298002272c50f803100921a0c2a18a2d0156268c141857d0fce228c3e9830d1452143c4d081090cb60032010ca27145a04e409d8019015620b200cca1f0002001c35285c70da9003e2e389cb055e0ec443d84f315b612ea003c0010062315c62182c1143e155457d800b19ae00bc4f183810152003c33b8bcf140e00d401480190052001c5134019944e35ec50d802107e6359c3d984db1b96024c6f68001139228b4055809511ba0e4400c8ca9011a012c71680cf19ae000429b8c9300d100860008a2d05fa268c3f3857d004219ca003c007145900a650f800f000203fc195894d0a4a27242e3893d0892014401e87070fba2254078899b07a61f544f28a8900521e7439c8919040e0ee451d804500d900d662b8c43140e335c1608a1f0aaa2bec64980c4801f003c513402f85822bec56f8c930f19009e50e86d1005e080c2a087d8801f00c462b8c430582287c2aa8afb0016335c0138a2b007205fc6b383f91af60fcc32788411c5a0a0428a8e3f15be000429b80ab0c5624ac4f180350002009c516803909f218ac55080ab07a2272c2e38a1f0fba1c8c075805b145a07441448a2b000202ac13c8775055e1c240cc86e7090205b40b381a50196275416e8431001e0e6a02dc87b0e72142431b8519109a1a5c20a40359bda26ac2e88071044a25446498cd705822bec062870f140e32a45e7848106ea038401a4039945a0a0409d81390736103c018829f0002272c01385c7143e02ac41687dd005e05c401bc13b02720e6c3ba82af0e121e04559402f8fba272c50e84c30da2080c358882501a2129405187d8804f2104514400d849a1bec26386f2800b268428780310002140c2e38a2d015606f437387f71612050c14f80070eda03c430a8613099100060008a1f000a003451380ab05022c1c4ef8a00801b00340028001144e013c50f8227065602ac47a87e10e46228c02c400d944e288c51580050002287c27a8046800b288c00681bd000a0a4c50f8037000228b40558a27022a28bc3c087dd08ea0894409821700d500360188a1f145a02ac0008a1d08ea00dc2a1832b144e003438f86e5044a271c4098417005e1e7a00fc027003d00de0028a2b0002289c00f8027945a0c6c00a87b700ae0714283401f943e28b4055831b002a287423a89fd0276141a002ca270062315c01c8a2d1446000437a8bcf162a13743778c43140e287c2aa8cab011615341c080a9015618f4027832b143a007c7168a29037a1c1c4e3894d1af60f442128ac907d20d1406d8079064e17bc3ba807d11f203cc07b80f5004e21ec1268713030e37b4003800500d60a5c1d08c930afa05fc4eb87c11ace24441738117006d016638389c7129a2b2401dc345027d00a63ee8b2c803f00a400f4039943e000451580390076359c01885430aaa0fcc71f82811af6315c3778cab144628b42be8453008e0a240e88515060e0c64621804f017e0b0457f84dd0c5e193c02d8c930e1e210471680591bda109c0c08a4b00e224444eb8a07179e0f3405d84cd041a041a02dc0010072013c0e8831f01560f4450e86ab07ce109437d837680b311bc000404794521a0c00e403b8d06150c2e78a2d01560f442be8453061a20c405f8a290eae1cfc3a889a10a1e14e427986fb036900e651680ab027604e4416800108dd00763b08a1e8003289c05580010072007408a821503a100e65138039144628b400e8001003302ac240871f0ba200343f382251146101411b86f507d201f450e815d0332006201cca270156000447a8db91c7e28ac66b8a23145a02ac62182c10062315c50f855515f60c4426e89e30152007424081a5034e1a5c0008ded01aa15f46e5803903a20c3412f8d670d461dfc3af88dd0722017405b87d1119200ec03a40399c7e335c51180ab18860b040188c57143e155457d831109ba278c054801d0902324c34b80011bda03546558a291c56268428781dd0fa20f2c1e2803b1206193401c81430fd100ee6218a1f015600c462b8a07179a23ac24c8444803b000451680ab027604e44fe8a26800f04e409d80ab105900065138a2d000200745118007015606640b48481037a015c12780a7008d00765118007000228b405581990276) (ReplayFast.packedGroup 6 0x16439e851280170fcc6bd800119aa004462b8c430582287c2aa8afb144a150c3418007003a0c443278b1f13c6173c00c8a1b003627b4012869d13e2003c6e580e51bda210471684d9002e23743af8a031b71001e0098021000600045128477050200ac1388841000e00045128a1f0022310c2aa854319260032003c007000228946ed8ddd047a08ec41f88451619001e4208e2d1452001c0008a2508ee000c1408a1f002200ac13887e71b9637b462b8c430582155457d800b0dbe009c0448cd513c6008c1f98d7b1436039426c80290002289423284610006122c44f8891143e173c3418543138e0cac04183b3102a279c4c7835f03b6266429380728053005c46e875f09b61ecc0028d66800f21040008a25143e00440038a2b1b9637b462b8c430aaa009c3418543009e38b4061802909b2005c46e875f005a324c006402d943e00440008cd518ae310c160855515f61b7c51280270112278c2ca8db8805721040008a25143e004445180071456372c6f68c571886009c341804f1c5a030c01484d9002e23743af8a1f0022000466a8c5718860b042aa8afb0dbe2894013808913c6150c6dc859519260032014cdcb143e00440008c5718860b042aa8afb00161b7c0448cd513c6008c2608db8800f0004512804f143e253419580070b9204ac56480da802f38b45148a2b1c7e145400b40279626281a00bc65f01de005a007c7c3001d006600080110031004e51680130005005e00b8009014900960008b34803f00040eb401d8002283a00dc00110a5005e00b833a80030004001401786fe00265168008801b2c8462b8cd5144a006c0628bcf0d56005a004c01f001a00245398a26801b287400e8a250012287c510800d0b9e1a0c4ff84771402289a00fc01f00262882010c015001a288200fc0031441007600a80011441004600880028037035c62b8555018d005e503894b179d00560018a20802300040428a2480132884001c009144a005c1ac800300122892001c011144e007c0018a1f002a28744508017129a0f9c55b801a80070074001827d0b9e005c4e38685145a26ac115859f14520c340f6857d0aea0b0c23582b704e6014c20c833514e226da008c0210022287a010ca1f00060084516830d002a287445080170cf215442ba831f0d5613341f380248023005c00f8a270b9e0074001827d145a26ac115859f145225340f6830d138e1a14383801107be0f940308b350b1600b2008c01f144e173c00b801d000609f451689ab0456167c514810d0a86155400a894d177216f462b81ed061a38b46e580111c7a36e44e386851bda0c241a1857d00c2310c66a87c5166a214c1c4831103d62c7c34e86ad13ce0b1c05485950122136401383d11122155c48b80530cbe0acc052823d0676376c0814027802e005438387950eea0ec2012cab70a8d008650e801f144e005c001801d1452167c3f383370d1e009200fc01f144d006e00b894d143a006c2cd86ab0b45006e50e88a10035007e00a8017000600744f086f5143900760048a12802b00540048a24802b289c00a801f003a000c0e6857f13c228741a88543143d007e51380150042007c13d8002804311a4342801d12a9007e50e8a1f0d0a0074004840a803b289c00f8a1f0a860054001801d06921a3c4f08a1d03ad007e0048a24803b002451289f0802b00540048a24802b005c4e380030b9e289c00e80090029007651480330b3e2684020822b0fca09f413689ab0d1e1af450e401b8136013200ac015143a1a142e78a590cb100560048a13002a0a4c51385cf0d0a000c00b88190456167c2b486591c5a2ee462b85bd052637b466a8a27000607b4516830d0b9e1a146e58017138e086c1848011039a20641ec83a5045638f42b4817f143e310c50780530aaa06a41c48a2319560c4400c82d10566278c3188c93131e08f44eb8db91bb6010c26080ad09b2280c3af88dd133e199c052833b06fe015429080ae802b1a6400140138002289400a8a1d0b9e004c3ae4019943e28942a18cd501ba22c45e74015801a027c47a8a26802707740158a28801f287c6ed8ddd0ab620ec42180bf079624fc03b400d8002289423740078e0e1e4c1f2832b138e00ea002c8a3112a0a0a000c005001e001c0068001144e00fc3db400f943e00040188007143a27bc2e389150d6202ac5088525001e0004018800713de28b40558a11053e04ec09c809913fa289a007c417014212441ed801b144e228c08a4007800e28ac006c005145a0c6c00a81d10276015c5134007945a0014515831b03a20a7c52880bf027600044e58a2d0156001450885c7143a10ec3588a2b063600545138281003e0e6c416847100260b6c0374005945a000450f8005000e003451380070156089c38f400d889202ca002ca27000a001c05582270e3d0016513800d0e46225450f80010062001402486a50b82001c51589f10fba272c02386c301d613d442c82db0042003a006ca27145a225450f80010062001402485430d4a17044f880270fba272c361847d10ce03040758a2902fe00dc00c4005800a289c00380ab11ea001c113828111ce00044e585c7143e02ac01880270e6a00740148a1f0062001c516801d158600042e389cb0156009c39a82af0fba089c14088e711f605fc2be8aa11452268404b80b9001900a614d87230052)) (q (ReplayFast.packedGroup 2 0x4545134003944e00240008a250022287c2a18683000e00741f98d7b19aa315c62182c10aaa2bec188864f163e278c02780030b9e006c01289ff003227c44f6869d143a286c6f6809f1b96003c07288411c5a1364005832b000a0fcc5018db8800b1d7c46e80cf1192373c6dc88870f66359c00283cd080a) (ReplayFast.packedGroup 0 0xa21000628840008a25000a296400f4005802a008450e8293013e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000090a000000080002000000004000004084004000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000090a000000080002000000004000004084004000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000090a000000080002000000004000004084004000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 74, 86, 91, 98, 122, 157, 175, 205, 207, 212, 215, 234, 243] 0x804000090a000000080002000000004000004084004000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
