import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da374688cd)) (.fork (leaf 0x1b616c2981b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2b44688b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc9d8c240)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1b434865) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc71873)) (.fork (leaf 0xea1cc32835) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe45c1380)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1be17c2781f) (leaf 0x133836))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x720dc1a833)) (.fork (leaf 0x1aa2644a893) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xd8daa248)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a859)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x125643274))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb9d6c236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x102a03) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf1ddc256)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xba16c2a81d) (leaf 0x105603262))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x13e25c0f817)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e63ac718a3)) (.fork (leaf 0xda1942682d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xd1d9c244)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee3646b897)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb1d5c2b6)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xea5cd252)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe61ac32863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xea1cc32863)) (.fork (leaf 0x1422644b889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1e61ec39833) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdf5b724c)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21a432829) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xc2d7e23c)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x87)) (.fork (leaf 0x14622c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12e8ac)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 0 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3746688d)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x19222424809)) (.fork (leaf 0x19e2bc4888f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xda1ac3282d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcdd94242)) (leaf 0x1de2fc5788f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1a432845) (leaf 0x13783e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ba36c6a8d3)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d42a835) (leaf 0x14c691520))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e234466851)) (.fork (leaf 0x1021842e851) (leaf 0x10de14426))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xde1ac2784b)) (.fork (leaf 0x13e2644b893) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61d439853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdc5b124a)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23646a899)) (.fork (leaf 0xe21a433849) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x102145) (leaf 0x11d88a)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x2022043f879) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 4 1 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xea1941a825)) (.fork (leaf 0x1a22c448889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xde1ac3382f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd55a3246)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xd219c23827) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb5d64234)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021e434859) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xee5d5254)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e635c698c3)) (.fork (leaf 0xe619c31843) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17627c4d893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023c4778ed)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x144858))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe25bd24e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61b43582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc658523e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x6a054)) (.fork (leaf 0x15226444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xfcdf23e2)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3446684d)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x18620c21803)) (.fork (leaf 0x13e2444788b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be35c4f85f)) (.fork (leaf 0xe21b435865) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcbd9031e)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1a432845) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1a233c668cb)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf21d432835) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe65c5250)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1a233c66891)) (.fork (leaf 0x10c15f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xda19426845)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021c436831) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12589a)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a433865) (leaf 0x126e46274))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbcd722e2)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x10ea1b)) (.fork (leaf 0x1021f43685d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf3de0258)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de3446784f)) (.fork (leaf 0x1ba1742d81d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14224446889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ca38c62865)) (.fork (leaf 0xe21bc3384f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x123816)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11a804)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12a8a4)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b635c698c3)) (.fork (leaf 0xe619431823) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e440879)) (.fork (leaf 0x1b22644a889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3ac678af)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe05b9370)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc4581300)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5702e)) (.fork (leaf 0x18628c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xfbdf025c)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xc21742d855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d639471863)) (.fork (leaf 0xe21b43284d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x122814)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ca1b432825) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac728e3)) (leaf 0x1be27c4781f))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x129822)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd619c32863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xea1cc2a853)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdd5b324a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21a433829) (leaf 0x13c848))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc0d7a2f2)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023e470881)) (.fork (leaf 0x2022043c841) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf85e925a)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xbe16c2781f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x620bc1682b)) (.fork (leaf 0x16625c49883) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x124818)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb7d68236)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b8a6)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e636c69893)) (.fork (leaf 0xe61ac31823) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfa1d439865) (leaf 0x148689510))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc7d8830e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x13623445883) (leaf 0x14c868))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xfedf625e)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3446684d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820c416811) (leaf 0x12620c09803)) (.fork (leaf 0x19a2b44888d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcad8e240)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3544a855)) (.fork (leaf 0xda1a432825) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba354668c5)) (leaf 0x14227c4d88f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xea1cc2a835) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1288a0)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1c2344678cd)) (.fork (leaf 0x10815f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xee1cc1b833)) (.fork (leaf 0x1aa25449815) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021c437869) (leaf 0x142854))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xd9dac248)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c64859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xbbd702de)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x112a23)) (.fork (leaf 0x1021f43d875) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12c828)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xba16c2681d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720d412815) (leaf 0xba16c0e81b)) (.fork (leaf 0x14224447889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da39471865)) (.fork (leaf 0xe21bc35867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd259d338)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae34c63897)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb2d5e2ba)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xeb5cf252)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e6354698c3)) (.fork (leaf 0xd619431823) (leaf 0x11161b268))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf61cc35863)) (.fork (leaf 0x1b22644b889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1e61cc29833) (leaf 0x145683286))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdfdb824c)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d21a432829) (leaf 0x12de54278))) (.fork (.fork (leaf 0x107147) (leaf 0xc357f2fc)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x4f01e)) (.fork (leaf 0x14624c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xfb5ef25c)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3344684d)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xba1340e80d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xced96242)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda19422825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be36c6b8d3)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021842c821) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61dc39863) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdcdb224a)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1d21c434867) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbfd782ee)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2022043c871) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x102159) (leaf 0xf75e725a)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xc217c2d81f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde19c17827)) (.fork (leaf 0x13625449883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3b47586b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x141852))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd5da4346)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee19c31847) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb6d66234)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeedd63aa)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635c69853)) (.fork (leaf 0x1c61cc33863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de33c5788f)) (.fork (leaf 0x17627c4d88b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21d439865) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc758723e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x79072)) (.fork (leaf 0x1922a444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12f8ae)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3346284d)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1322240c809)) (.fork (leaf 0x15e27c4888f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1b435865) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x121892)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ca1d434865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac678cb)) (leaf 0x17e27c4d88f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e638c698b3)) (.fork (leaf 0xfa1d432855) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe6dc6250)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233464851)) (.fork (leaf 0x1021842f851) (leaf 0x10d613424))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xde19c27847)) (.fork (leaf 0x10f195) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdbdb024a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646a899)) (.fork (leaf 0xd219c32829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbdd742e6)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf4de2258)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1de33c6584f)) (.fork (leaf 0xba1542681d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea0d412815) (leaf 0xda19416825)) (.fork (leaf 0x1a224446889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd45a1246)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde1a433847) (leaf 0x139842))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb4d62234)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e43a869) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xed5d3254)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1b635c69893)) (.fork (leaf 0xd619c31843) (leaf 0x13583a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b22844c889) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x146685286))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12781e)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11f80e)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5d03a)) (.fork (leaf 0x15224444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xfc5f13e0)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xba16c2a84d) (leaf 0x131832))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0xba1540e815)) (.fork (leaf 0x15e27c4780f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b43284d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd0d9a244)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be3646b897)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb0d5a2b2)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc33837) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xe95cb252)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae35469853)) (.fork (leaf 0xce19431843) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x20238440861)) (.fork (leaf 0x110197) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61ec39863) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12689c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xe21a432829) (leaf 0x12be50278))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x11e80c)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x85)) (.fork (leaf 0x20220430841) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xf95eb25a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1be17c2d81f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xde19c2782f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd7da8248)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb8d6a236)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0xfe1ec3585b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf0dda256)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ca19431845) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1d439835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe3dc037e)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d61ec35863) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x120810)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2444688b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xff5f725e)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3446688d)) (.fork (leaf 0xf616c2581b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x11620c05803)) (.fork (leaf 0x19a2344580d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xca58d240)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1a432845) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x14227c4d897) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ea1d439865) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb615429813) (leaf 0x128820)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x108a0f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xd95ab248)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646b859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba56d236)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x104a07) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf25dd256)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1742d84d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x4207c0e81b)) (.fork (leaf 0x12223c46889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1b42682d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd1d9c336)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be35c698c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb255d2b8)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xee1cc33837) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xeadce252)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b635469893)) (.fork (leaf 0xd619431843) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xee1cc33863)) (.fork (leaf 0x1722644b889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23bc758af)) (.fork (leaf 0x1e61cc31853) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdf5b736c)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d21a432849) (leaf 0x12d653278))) (.fork (.fork (leaf 0x101147) (leaf 0xc357f23c)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x4e01c)) (.fork (leaf 0x18622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xfadee25c)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3746684d)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1b43584d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xce595242)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca1a432825) (leaf 0x1378be))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc6a8d3)) (leaf 0x13e25c4781f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e634c59873)) (.fork (leaf 0xea1942a835) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x101153) (leaf 0xe75c738c)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233448851)) (.fork (leaf 0x1021842e821) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdc5b1360)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21a433829) (leaf 0x12964b276))) (.fork (.fork (leaf 0x103145) (leaf 0xbf57723a)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2022043e879) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x12d8aa)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1de37c6784f)) (.fork (leaf 0xc217c2d84f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7e0dc17827)) (.fork (leaf 0x12e25449883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239454869)) (.fork (leaf 0x1de1bc35867) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd5da4246)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1bc33863) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb6565234)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021e42c839) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee5d53a8)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e635c69893)) (.fork (leaf 0xe619c31823) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1b627c4d893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe2dbe24e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61bc3582b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x6b056)) (.fork (leaf 0x19226444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12f82e)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23344684d)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12222408809)) (.fork (leaf 0x15e2444788b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x116a2b)) (.fork (leaf 0xe21b43584d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x121812)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1a432825) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da3ac668cb)) (leaf 0x13e26c4b81f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21d42a835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe65c5388)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1a233c66851)) (.fork (leaf 0x1021842f859) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xea1942a845)) (.fork (leaf 0x10e195) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdb5af24a)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xd219c32849) (leaf 0x13b846))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbd5732e4)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x110a1f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf45e1258)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19e32c6384f)) (.fork (leaf 0xc21742a81d) (leaf 0x107607262))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x14227c1081f)) (.fork (leaf 0x16224446889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ca38c52865)) (.fork (leaf 0xe21bc3382f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x123896)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c63897)) (.fork (leaf 0xee1bc34867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb4561234)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43b859) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xecdd2254)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe61ac33863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023f44087d)) (.fork (leaf 0x1722844c889) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de33c5786f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe0dba24c)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1d61b435863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc4d82302)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5b036)) (.fork (leaf 0x13224444809) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xfbdf03de)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xc21742d81d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x7a0d40e815)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6394718c3)) (.fork (leaf 0xe21b43282d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x122894)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ca19422825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc728e3)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39837) (leaf 0x14685c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1298a2)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae35469893)) (.fork (leaf 0xe619c32863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf61cc2d853)) (.fork (leaf 0x10d197) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x143856))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdd5b3364)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d21e434867) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc157b2f4)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5)) (.fork (leaf 0x20220438841) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xf8dea25a)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe17c2d81f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xde1ac1782b)) (.fork (leaf 0x16626c49883) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d638c6586b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x124898)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13a844))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb8569236)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf05d9256)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xda19431845) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xfa1d439855) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61ac3182b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc8589310)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfedf63ea)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3446688d)) (.fork (leaf 0x1b616c2581b) (leaf 0x130830))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x14620c11803)) (.fork (leaf 0x19a2b44680d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xcb58f240)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ca1b434865) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1be35c678c7)) (leaf 0x1be2844f89b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xf21d432855) (leaf 0x1458da))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe5dc4250)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1e2344678cd)) (.fork (leaf 0x10aa13) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021c437831) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12581a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23646b859)) (.fork (leaf 0xe21a433865) (leaf 0x126645274))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbc5712e0)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43d86d) (leaf 0x149862))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12c8a8)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1742d81d) (leaf 0x106605262))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1a224447889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea39471865)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xd2d9e33a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x10210418821) (leaf 0xb355f2bc)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfe1dc33837) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12a824)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1e635469893)) (.fork (leaf 0xe619431843) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023c440871)) (.fork (leaf 0x1422644a889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b924c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1b43582b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc3d802fe)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5602c)) (.fork (leaf 0x18624c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xfb5ef3dc)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3344684d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13e23c4580f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d6394718a3)) (.fork (leaf 0xda1ac2682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xcf597242)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ca1b432845) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe7dc838e)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae354698c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x134838))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xba16c2a853)) (.fork (leaf 0x1ae27c4b817) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3ac6686d)) (.fork (leaf 0xee1cc29833) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdcdb2362)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21a433849) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc05792f0)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc70881)) (.fork (leaf 0x2022043c861) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x104159) (leaf 0xf7de825a)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 4 5 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe17c2d84f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xee19c1b827)) (.fork (leaf 0x13625c49883) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3ac7186b)) (.fork (leaf 0xde1ac2782f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xd65a5348)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xce18c23827) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11b806)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12b826)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e636c698c3)) (.fork (leaf 0xe61ac31843) (leaf 0x114621440))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c4768d1)) (.fork (leaf 0xf21d439835) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2102202402803004)) (.fork (leaf 0x11e23445883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfe5f525e)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a3144684d)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x15222414809)) (.fork (leaf 0x19e27c4888f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x2023846e8a1)) (.fork (leaf 0xda1ac3284d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcd593242)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219422825) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1b235c6a8d3)) (leaf 0x1be27c4d81f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e638c69873)) (.fork (leaf 0xfa1d432835) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe6dc638a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c234466851)) (.fork (leaf 0x1021842f821) (leaf 0x10de14266))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xbe16c2784b)) (.fork (leaf 0x115195) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1e61d439863) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdbdb035e)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1d21a433865) (leaf 0x128649276))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x11d80a)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf55e3258)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1742a81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x15a29416825)) (.fork (leaf 0x16228448889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea39452865)) (.fork (leaf 0xde1ac3384f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd4da2246)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1a433847) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb5563234)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021e43a859) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xeddd4254)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b635c69853)) (.fork (leaf 0xd619c31823) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3345688d)) (.fork (leaf 0x1b22e44c889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1121ef)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12789e)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d61b43584b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11f88e)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x6704e)) (.fork (leaf 0x19224444809) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xfcdf225c)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1742d855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19e27c4780f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x140850))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x138840))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb155b2b4)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39867) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe9dcc252)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b6354698c3)) (.fork (leaf 0xce19431823) (leaf 0x110619430))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd219c32863)) (.fork (leaf 0x13225c4a889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61ec39853) (leaf 0x144681286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdedb624c)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21a432849) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11e88c)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7)) (.fork (leaf 0x12622c41803) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12e82c)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe17c2781f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2644a893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xd85a9248)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a899)) (.fork (leaf 0x398370680ce18823026) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb956b236)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf15db256)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235462895)) (.fork (leaf 0x1ca19431825) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da394568a5)) (.fork (leaf 0x17626c4581b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xea1cc32855) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe45c124e)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x120890)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2444688b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xff5f73ec)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26fc4e08a008bb3128c52584a48b9b27d410785cc8baf27cc45a8a97115d17560b7853103c5174e4f78837151220d22e8c77913d917362c0856e8b931e3c3ba45c792aa17164b485c38fae25021a9c9ef06a629341a7435386a627ba2dac31f0b69029e05389ea8b6715ac4fa45b193de0bcc2aa87bd107916be24f84a701be132c17845ad93d205bc29883768b570be43a586c10d7116960b784b88b2327d43a5858b9362265a2c1c7350e7614ca2bec1db13d115b63af85548acf26c44da83b48aab212442182f28a93168c2b3454791e623ec50045458b4a27aa299c8bb0a65150e1c5838d05d914ce45f82f28a4727ac2d18517814a094a28ac12102460bc227fc85710b60bba27dc9eb04ba28dc12c44f9814a27aa279c83b13dd0fae1f584e987060dfc17644e7812603921f5c30707d50e1e1c4838705d90d7e1ac835f05e113767398e8286fb0df465c44db86fa32da26ac37d196912ce1be8cb289570df46584105820a2f4224dc105179d125e0828bcc892304145e5447d820a2f22193c327178511e61938bc088ef0c9c5df4455864e2ef2229c32717750cce1998ba488a30ccc5d1444f86662e82226c333173d112e1998b9c88930f5c5a1444587ae2d02221c3d7167d10ae1eb8b3c884709fc590439187222c421fcc391161d0e4e1c98b0287c70e4c580434595e60f8c1a28ae487e70f8c57042e193be0b82033c9df00cd01164ed804487d7107420643e78cf21dea1e9c7230d8e1bda1beccad000232ba1bbc1d713d10d1e049808c866f247c49082ee86672e6417c8b9a864f2edc5dc817182e227aa191cba7145e2ea2082cbc506022f1a079c0f316dd002e0058b7f16de0c8c005834907ae2dfc0828b3316862d540058b8116ba2d9a191cb4714522d22082cb6f16522884595400b87ce04141eb8b4506922cdc1e98b2707222c5c1998327066e0d1c1bb832300163a0473f8aa68017002c55a432386462b0a1bbc37715990d1e1a38ada866f0cdc5754327864e2bea199c37d161104161eb834904fe0e441c98b5916b62d1c5a48b4316662cd45948b2316222c0c082834506662b8c5728adf15a60a84568410595e62bb408243e796ba2daa1f1c3e3159e0bd456843e386662b4a1ebcb3905fa2cea1a4c27f07a62c9213fc3d707c60d241a2833315ea2bdc5778ae315ca2b7c569827f15a10f8e1c98b0487af0e4458943d387a60e4c1be8b0687a70e4458a439395fa000c57f439196160bdc586437d864e0d2457c4327866e0c9c5744337868e0cdc56c434786ee0d1c565437786ee0df473f8e7d15490df60058ab286ef0c8c5604349864e0d145734327866e0c9c56b4337868e0cdc5644347868e0d2473e8e7b15450d260058ab0868f0c8c55f4345864e0ccc56a4327866e0c9c5634337866e0d1473d8e7915410d160058aae866f0c8c55e4333864e2b1419983371cee39d454e433780162aaa199c32315710c9e19383331cf239dc54f433380162ab2193cabb0647277c55b400b93b62aa2004c00914da002a190c00914d6002a18fc00914d2002a185c00914ce002a181c00914ba002a003c009148e002a002c0051422001a180c005141e001a17ec005141a001a001c0051416001a000c0011412000a17cc001140e000a17bc001140a000a17ac0011406000a179c9e113ba27f2178c9df13b627ea177c9dd13c227e2176c9db13be27da175c97700150ba64ba800a85cf25cc00542e592e2002a169c90d00150b463e78006859f1f3400342c58f36002a15cc6e3000d0ad6370800685671b7400342b18d6e000a157c66f000d0ab63328006855718ec00142a78c5a001a152c62b000d0a8e3138006854317e4001427f8bee000a13dc0070bea001213ac0070be60012139c0070bda0012136c0070bd60012126c0030bd20002125c0030bca0002116c0030bc60002114c0030bc20002110c0030bbe0002103c0090bba002a102c0090bae002a100c0090baa002a0ffc0090ba6002a0e8c0090ba2002a0e7c5c9001107362e380088397171400441c98b6600220e3c5af001106c62a48008835f151c00441ad88aa00220d5c453001106962288008833f1134004419b889600220c2c2f90009060e17b800483030bd4002417f85e600120bec2f1000905ee177800482f30bb4002417785d600120bac2e9000905ce173800482bf0ad40004143856600020a0c2b1000104fe1578000827b0ab4000411f85560002084c2a5001103fe151800881ef061400240e18306001206fc17f0009034e0be8004817705ec00240b982f2001205bc177000902d60ba8004816705cc00240b182860002057c0bb000902b605c8004815702dc00240a9816a0012045c0b3000902260588004810f02bc0024085815a0012040c0ab000901fe054800480fb022c000407b8112000203cc087000101de042800080eb0204002407380fe0012038c07d000901be03d800480db01e4002406980ee0012032c0750009012e0398004807f01c4002402f80de0012016c02f000100ae0168000805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xbdc048808c8f5325542e146d193da1e3c36847a7935e26d416584a68f4b0bdc05f80a5011918a617c86288ca70bdc33545cf899a194a004c00913a915be4e185a513d50f4e1e989e68a6b14d400484370b7a173a0c3c301099a05940f28153030d15ae4fa856f14b615aa311c623023517b62f689ee8eeb1dd44f640bd85fa02f23d1c56f13e915c62b889f48df31be44f347a180021e9a18fc31f138d1e7e41a89ee8b970c842e5479d81d2278a3bbc77713d91dce3b989ec8f3722bc4f94799916e27ca15bc001056d1e5e18189108f2720fc4f74789907a27ba3bcc83713dd1d9641c89ee8ec70be40a244578606115a3b0c2f70119038e07189e281db03b44f140e581ca278a073c0e713c503ae07589e280630bd401841dd83ba27a217dc00505f51b5e18081868a970c2c2a541d983b227a20dec1bd13cd06de0db89e68107000c04141b38366279a0dcc1b913cd06ee0dd89e68d7305c44f086d685530be435c425784ae27aa12cc25913d5095612a89ea800f001c154425b84b627aa1a6c34d13dd1bd637a89e68def1bdc4f346f18de2279a3afc321139d0d561aa89ee86970d2c4f74757916627ca3a9c8ad13e51d264cd89f48e7f26544fa473d8ef227b239dc99d13e91cce4cc89f48e63265c4fa45698ad227d2394c2f70c79181e3ba89ec89af1dc44f644d18012173a227c4d109ae27fa221c9e712aa1bd21c9c9e70e52256437a40438086181c4f340c5889e03145c68b851706278c09440c58886278c5ae8b6107262d1c0628b488e5f35c431f8d728e4b1dcc4f641b5836a279a390c31106320bb238fc0cf019a0bb2214c42911ca103a38ec9e9032605a41bb416393d2058c0f281e08e37301c3958c088e3327bc47f87d510791c5e23282ec8bab01d403285d48e1b2514545893c8d6f1adc57845ef8bde391a385c5ef1c89110e2218b788d571aac58e41db83b62cb2379ce210a7e388a377c237146208ea376c5390a5227fa1b0cd1f06c23482375cd71118235ca374c4e90842104a373c73104120bcc00282f08dcb324c14f8c908dc7319c6218c4a8dc3347c4258d208817102c51284148dbf27d449c89968dbb278c0728a2301c51b6e4e182db09851b4e3c787708da319e43b846cb8f021dca364c16f09811b162a185728d8727ac12d82530982021433346bf92a21a920efc1df13d11af64d589a514011a364f782ff08721a322fdc2cb0b26127a2a4c8bd11722802222c54913e9108e16384cb09450f5e4f180ed142a03a21a8c9eb04c2096a1a4c537031a141a199c7e5064f180440d429f93da0a7c3c989e88647056c32b427f86a227ba082c2f50bf503ce4f789f3098212e40bc87c305c103c6431885f05dd034668f83711a41002e19186bd020a0c9c1c88bb506661114211800b04fe0d241eb8b9517062e5c5a38b5d01e22d1c5c18b1901a2278a078cb21166a03cc5a38b83165203c2079cb4316622d045ab8b6701e62dea211c42316a22d745b2444596ba11145b38b7d00162e5a35ecbd317b90c8e5f88bef0d7a2f7c1918be08d7b0e445d88479093611465e98bda8723114435e844316fa0e442228b688d7b2e4c2218b7716de2e445c28a2b1705110e1c88b5d16c90e4e1a28b4c87230d142118b52868b110c35e86bf07220e4c35b83448d7f1aac58f46bd83b62cba35bcaed00c22bba35acc9f000e3282359ccd9000a336a358cce70d62339c18b8ce88d6327bc3ed8ce8887b36ac21e8dac8d5f385c4ab8e188d5b398c1908e64889339ac0048e6c888b108c5ab844903b60d245994423888a1ab435584228d5b076c59846ab9632278c04f8b1a8d5327cc3548ccd05be332a354c9ef19961f0c666425384a627aa353c4590b5d076e59480a71655075e68c8d2d1a5e347c6908d1314aa342205ac9e903ae02d40ed46a5928a2a3449f46a38fae253c4a146a18d3e1d842ef469f8ec61d942aa469d93ea2654549899a84bb09744f5469b815e02a411a468d93de0d7c178868980aa0d4a343c915122e0bba342c6f313cd1a0e02d834a8cff082c10682ec8cdf142c28989fe8cdb098c0a8823a8cd7083404640638fd21fbc177406180c601844f446698a22118c24f4667899613341784665909a214c1794663816e03dc25f466184a6096405b865f84ca0bc232ec09d01c9196e14687728cb3253c3ef893e8caf08d450d82388ca7054c2ec464f8e3227a2326c4cd02a61292310c4c3146a12f2031c0630c4227ba325c73f0e762802324c5ad13d500ce01989e28c8b1f74177463f91922314179463b8fbe247c49f46398b260ed231bc8b113e50d3e1a789ee8c6b3034611426998ae09a462c463391fe237a318c8b714f222c2317c4610b9918b64f481e1146a15f2315c5df103918a636186b88c4f38ac1858e2c8c4b0a5c08e4623943e045a30fc40f14ae102a30ecd431aad183e4b487d7128118366dc83031b75182e4b489488bf339342fc460988c215a22ffc9ef0a6e0d3a2f4c5e91cad17e62f48e54856b279c37982b50de117de4fa85a30b9917d61dc8a4b077517ce4b489408be337e42678dfa8bdf39042ca8e428bdb20fc53a883c8bd7206c54488188bd3394418f8e528bcf25543eb89408bcb1d443a782ee8bc321cc2f045e393e623e445a45e190e20bba0f0c1e113d1177e42288471401177637889e68bb7) (ReplayFast.packedGroup 6 0x1e7403480e483db301c0f68c0892e3279c1788853007606f24adc8d3094d18464f788490c2125665d4815b174d18c631889f2929b16a42d18732928712f452684c0926b279c36387390ded24ce6ee8dec925b025c333492992aa255c48e89e684ef025c13b86ee924f055c11949238b0215ca48cc91f123124760ab84a480132594004491b92aa24fa48cc7ad0f411ee62a089e8854f1ee41534911862a0c3c176490f814602f2486c9ef0eca2a1c279460f92aa183a485c05303b1242665d82cd1979241e6cd84311b39234e26488d28d771aec154482194de208209bcb85170604c409b82f0920b0aa4177452b8a5627fa47fcd691afd023e047876091ef35fc6c947bd80ba21e2167c9ef13e61ef43cc82cf0f2523c6210840c854b1bc415286f68c2318444f748ed888629f434248e78872102a470c3c905e1126e71085411c451146359860d0bd21b9422885f90935234e26389fe91a31efc3d789150f41233e2088a4f0819232e61a8c4a8c23232c54389ef0c2225a427948cd903a2a1440f48cb93de18444b48764919303f41bb48c58c020bba45fc4c70a561302153c81b054e208a45dc5850ad10d262888348916f195439445278a4e141a45ac0c701920bb2459c0ab011603aa458c0c701922172457c10505dd22b610c8217106d22ae082833685d70b4c50082e705d62502454c9611296251a453c7810ef5223e2bf888e837b279c0db8a2d037904ee45185e4827304ec09c89fe914b063c17648a38c020412450c45f08ba0bb244fc0350cb911d6491847513e922760a5816b0ec5226e4b4893c8b2b16542bf8732913301b403880ea8ca3194431e4895935e1cc2449c9e9111616b22a7c54f111d1dde14f877691231614447c5950e6122364a889488e2f0c1c064883a88c7118c38b465d93c60a1c32e488b85220a644ff487f813217d243ec78d0efe1dd215fc2bf056d21e601a80c9031600c243bc219042e0bb2437c2c3056d218e14f84d690bf1e343be877682d305a43b1485d88e611c4176485793ce14840ab81b3147206d2429c1e503d20bc2421c09d076921064aa86a4907f15fc2b9483d93ea26b44898730907700dc0ca8030907319c4394483786360c74176483592362474177482f92361efc3d0482b93da1e0439e482793c603b450e80e6903302643ce47c59bb237ba259cdcd1b4212ca3ddcd771b151ed66a58d668f67352c6b047b19a4a34ea3d5ccf91a1d1ad667c8d148d631ad4358477198ba31c2396cc5d18ed1abe3578c468dcf30c462346d998623132356c6ad1845112e2258bfe8d532f945ff44ab88962fe222acbe517f10fe635483f908aa12ac66146a98d5233ea1fcc6d907f21f1464446d98d961eec63946cb8d6e1ed462f46b78d5e1ecc62446af8d5e1ec461946af8d5a1eac61246ad88fa1adc607447d889611f45fd434785ee004c1c383468897114c2258be68c4f27b40c686cb13cd170639682030dcd111e4f6878f0cea1dc21f1c9c50db10126223804887ab17041ea40478b82011a1a2c34516e60f8c3578b8a88a70d1422986ad16e917be31385ee8d671acc2f748179bea381a40acdf71c09204e6fa8e04902337546f3480f9baa3792406cd9709b5202e6b78d84901335b46c247ff9ade360a3fdcd6d1b051fe66a18d588fef346c69847ef9a3a34c23f4cd1d1a651f4624b8d0486fb31f41be47cf98fe0df23e6cc5318d11f2e62a8c6a8f9330ac61e400b8016306a3e3c00b18310d163e38345169d1f1e5a58b628893396c224449b9cb2112223cce5b1cbd114672c8e5e818b031460143f3818a3002005c0c5001630121c8c3f317d103163e38451093611e4062839117651f1e1f98bec8e170fcc5f544499cba11222f4ce4f0bd117be71e85ee8dcb38e438546279c2a189a359ce130c4d1aae70886aa8c1b383c35544db9b52136a26acda709a910f66d2860d087a36ca306c60d1b81125e66484968923331c2484477998a11da358ccc108a91aa625586b10d6632fc3548cce8d671acc66e46b18d6233aa1becc8f06f91136646844c8857322c21546b5990e0fe2255c7c509561ad464286e519291ad635a8ca28f8b31bc3ddcc5b0f6b31143d9cc2f0f6330843d5cc0b0d6f2fdc23ec44b17c5114e5c483e288971abc35b847d08a62eac5c3844a8d6f2f4c5ea46af96e21ab65a58b5e83b72b7c0ed44dd95ba076a224c4dd08921ab47344449889239c226ec4dd0d5e1ab473346af889239ba313c6271c521abc70f46278c4e38ca355c6ab1c4e1abc70e46ab8c4e38c226dc4db087a36da26dc60d1b89135626a843d1b6913563068dc2896712cc21e8db0896718346df4497892e12cc3548cd689671acc67244978d6233ca248c491092e1aa466a44978d66338a248c6b119e111de23b84910d52334a248c6b319c111de3588cee88ab115423b86a919a111de3598cde88ab1ac4676437d86fa11543728c9c88ab1ad4655444d89b611343728c9a889b1ad4654442b89aa10ac3728c9888571ad465343f989660fe43728c9687f31ad465243f387e6125c0628baf08ed0fce5e98bd887c70f8c2488455089a2eb21f1cbd317ad076e21581db0d560fe41f183f30d6d19ae02189e2888311044f7890513e5198633089ea8c830bdc052866a828b0be40c98169028918f617b86410c790c8619089ce811b))) (q (ReplayFast.packedGroup 6 0x21744cc451b8a36131c2534ae5922626b439d4ae390b227d24dcc05b0235256e4dc875e8dab172c4ad46bb8daa1aea0acc4a1094e05644ab86f088cf119c23482ec95c310e420b40cb8196278a50bc119142e046a56fc6f3101d2b7632f825695b703040c589c295b311f4531863503da2fca56bc1191432047256ac07f010a08da569c9e3012e0f5a530cd7b087b29846c7843c95a3008400c8607053e198405189ea959f02a4057823681130224055823683ef07dc00342b985720bca566c021003e006432f890e879f35c41e78d72826f008400f813713c52b260448ac891ef23dc26a436f9a3e0dbc6904acb9a1620cc6844555856a155252ac6e113dd1eee68f8a551a410dbe425836f13dd12ce3dd84b28feb1fd469047fd8ffa33d2322c7e30c892b260558234946713340b389428fb728cc4f14317862e1f6c4f7412f91a604bc09a8666958f06041784ac58cce2b0e119808b04712b066258c6093cb164c04e823c88a7278c5ae845283af075c4f24abf807607a40df490f8a2a243a32fc2630cbd2af61c085850ae52aee25c81790981227e4f1842113c6032444f486d93ea168c107856a90d321a443682ee9573164c16486a6956f0494093844f0a290b3e28682ce956b0a3424dc49b13d91b3e4f1809c82b3056436789e6956702fc06082ec956335fc7008d931be21354557ca5d1bc12ab60b68942955714c425c4aa98a621302553c67d0cf60bba511c2c9076d04560898a2302292a860538752943b27b433e8aa0876f0ef450e83b695471d1c5514aa1954227b22ffc05f0bfd2a9602a86229547051c4f5409f813e278a550c7810ee52a1654289e8828f051c1318656943f00f44fd425793d6096c50f825683bb27a40ee8a1703bd2a7e14382328f831f0425c4a9d93da1d1c3c08724952b25544a44a93851a08ca548c0430bb92a36036802f03b92a2e01e82f0951323ac47283b48d031a0444c4a8580a629fe14b837694fb01c403481b894f3048c4f1478593c61e043c289e70076039a0dbc7810f0a06da53bc1170102044a53ac9ef0dc234a2538c1190c46028c02a866694db27d42d489f310d61cca293c0e50112039a104c5090a4d080e6038c090406082417840d38466034c11b4a6b824a049c4ff49db828e05843b149d993ce1b344a886f08c1327d42bf860892b3143c2fd47c39bd2204c35985e91be2380430686e50bf2276216fc0ab011208c2113c7c305be27ba112c227044a127a229c4530251241e2c0898c901b13a447846ad8cea185445145c98b0a0ed2255c62307be27ea24dc6790b91076e4ac8bf313c6076c5ae84ab13d218d44e886ac872325645fa89e913ce2f840f6839117fa3042228c49b08a11bce483880c89671bcc48384b2887b241c21e470b92b21c2a358c9090d610fe64ac890913b60fe468a4477921211da365c95913b61b2c63b4491921212423e8c9090fa10fce4ac83f294d325641c8444b93b6256422540c592b20312357c95913b61aba35bc95913b61ada533c9db12b212aa532c9db12b21b2c6384a6392b2276c356447d92b2276c23e445392b2276c229434592b2276c1a247c980161f22359c49b0d6517be24d85ee8d57126c355460d89361832408c6f31021203e379880e89ab241c26a44db920e366426d4a618de6374252ec6f31ba50a6e2d3852d08760a6c2de84d094b7278c091803b01d929660b6876294af27b4223878f05de19c426b4a5185e2199c16484a0836b06d403681ba8da71b4c4f64a4d85e2199c16384a0948f05bc12d4a4384d2319251dc5051c1128d61ae845713fd28ce0758a130f3928be432886705dd28ae0618118945305f41784a2193ce1be453f8684942b076451d81e090af279c020828710ad28464f18425006e0392507c2df0f312836182830905d9282e04e85930765282621085f4940f276c4ac847d0c6a1ab438d8bf4940b0a1c072435d86b60d744ff4a0391f2237a4fec35f05b20d524fdc9e301ce286c075423b812e099411d49f993c60104216865c93ef05bc0ef49278b26249a4f8c9ed0c0e1cf433a85e493cb342c4f78d2d1a5e27861b08d1319ea33f24efcd291a560d8467a87aa93af17a437285f913b11f1e04e89e2801725643e389df17e627744eb800a93bf0fcc00549dd83da2f7a379cdc708ea372224dc6f313de388c24d89b693b7076c4f14907920e278a4ecce610891275e1c880c493ab14bc28349d38aaa19941a949d18e362f824e7c52f097127364f380350a22272e0ab81b480a3014401980308a8315042988940928f1504298894682532e140948b828cef108420b46738ce619dc17748ed93ce1c9c47642a791ca0a9a4e4c05b13850b7615b899905ba27bc4e3c9690f3d27164f382ef0d820a924e1c0350061013e019804f006126f629885069253253c49441cf8942127c0e788d2936f25a44f449b592aa25224d9c2c31331266e4f789690c361e7a4ccc2db056d265e07082f090432084411499586ce0bc24c6c5a30ae5262e4f387230d8e0f4c53786f8811f028404742cf8a1227fa004c9c100110ab63a982cf0f320ab41794927813a249a4c2cded1bfd260660381fb181125fe38d8bf508a925f62c685ca868b2d741a24979892613024bbc04301c913760fa8133000d076e26e804303b525d667e8d128e73301c39c8c0892e7) (q (ReplayFast.packedGroup 6 0x1b960198a2689e727bc2798a730f2517e637285f88aeb27d42ba859b0f452d1e2ba857913fd2b662cb89ad093d019e0308066940f2eec5a38ad88f872f0c3e141db968e2eec0ed490997762d1c5034451978611423d8cbc10f610fe65dd8b4712120fe2365cb4717761b2a3fccbc10ff118765e0861c88972d1c22546af968e2eec35746b7968e2eec35b4a67968e299a532cb4717762992531cb471776298a23ecb4708f90d165a383448c6b2eec31a47c997761f22005cbbb001630ac61f45e9978617a22fccbc30bf12fae5e08d3e97d32eec6144be79776309a5f2cbc11a812f8e2cb85810e61182e4a789130fae182a522c9ef120618543cf46a180c224322b6c6a10ada177a513c04d006115c64fa8571148a15a220ac40d144e10525eec14d0ec500e601c8b6282570a4c09581189337240c4cd49d7978617bc4eb4bdb88ea26f25ecc26918812f5e10789ea97ab18045af810497a7254449f472d8e5a10aa597c74f12422cba5e8c957127d2f3e4fa89af15f12f360a78b529797253c489893e95371ccc54d8b2e9793061407b82f0958f02b40398ac6978f055c5a94bc59a121eec6854bc39c921ee47254bc19a6a0e1469b46e398a21b8a2ffc5ff13dd2efe4aa894484e309c44f54bbd829a05a25ddcc1d0422307a521c9eb1886313c5214bb993ea15fc1c08568842308444f54af1845227bc30c8af09463129c51884a2976f197c3774bb580e20bc25d9c42517392ec63c789f0975f0a7c30347ed955e37c23f3c7e70fda0bba5d4c42d175122960c888a4975b1dc43584bab829a17625d4c03d06612e9e62b826f18b12e962c082389747278c04c842d0fb508ee0ab828704752e862098a5308212e7e21c80c3081d2e7621c80c308252e6e5a38b6f025211f25ccc2ef10d21e82578caf112192e5e0a78144972b27bc29b831306952d2632f825c88a7114c5a3cb4701962d225c9cc3718960ae25c8c96b1a2d2e3e3c88a008c1315fc2308609148a15c248ec51112392e3621080c308212e2e2df860897131f7c3f282ee970f055c5904b818e861d141774b7f82aa08d25bec5e513d92dee0c981950a852de6219841b081d108e16384231462129a5bbc2f1059216ba5bac9e302462d825b9c9ed0e8e1c925b8c42b18c231d2541ca830e7d2db60a6849e81530ed405483bc8857242421546b192121ac2226c90908991f3e48487ce86fb24241be4b6b8b26055c24e8a5f093d29f64f38b6705da053453e4a8395061cea5b3c2ed029a2d9a5b4c5970e752d9e45086670bb12d96231850f0a0d2d8e067805900612d864f1803b104d093e12782470ddd2d7e030861306ed075e68c81d68b1727d4430858a96b727d45acc86b0e7d2d5e0aa84cd09492d563758d5c96a7164c1194a6f980e1d0460442b984d23182152c2a505721bda068cd1f1a4203444ca46f98df229bc37b4b5182b6127a5a7c77f0f0e2802002c00505e52d3605c84c281bf037c2534acd812e2b3212cc0ab04b12d2e0b78aaa968b099c13089fe802f005c0088542968714fc2d24b4181462b5a59fc28d0e792cf64f5826302ce095a50cc9ef06aa286413f478b8efa1e2c39e4b3b9296258c4a4474d8e961d341774b399bba26123bdc77d0f161dea332cd1f0cca348259bc9ef0a7a017c1a54b3593c604845694b338fc224fa598c53d0b492cbe4fa88750e7d2cb62cb857f0e912cae21c805b0062036408b490999060a3464040c59212031451f8bfc818b031460a4a3f980e30245fa8a3f17e52ca62df8b27870223c2592c597135a0ee207fc23301fe08d2591c20b08de2962590c09d050e2c7e1198b1d948208c258dc17302ee0eea58cc18502fe0eea58bc17d0769139e4f182ed116a139a16bc2d7056d27664f3878113b116962d185a4870f27d41c388ba939306444e4434795660d1a317c62f13e92b56338867505dd2a3e4f7805f08720d2a0f5c1eb03ce27fa3cdc9f30ea62a3c3cd408981122b3c56a80bc962b00fc03881d896272f8435489e71822304c0f68bf308a92c4621c89110c3d03c63d680f10f412c3e4b48948844f089c4f9487590ea27ca30bc6170c2a0d2a586c6170c2a0d3a585cdff0d551f2e3e58c43189d2c26472886111bd2c1e2cb89ad10d92c163388675066d2976065877290231854486480f9a3e214469046f38de6204226dc4db102111de26d880e885710ac23b43f387e63052484c0c5182d204652e8810892f29746f144918922242424b8d0696071244681496b8922340226acd9509a91ee62d489ea8a7f14fc4f7896b0f710a3614689e295cf00545734ac589021214562490f8042243a57ac9e302462acc07549b3861e0dfc4d948438b26210a536c5a314d928164f585a9148d272606089c88c07278c3008603140a279a48cc45d136523463ef8918913b1f7c468485f8a1e255c352483990be27b2417c871105d190e3a28643107121f60c4889c907721f44f6430d861a20ea56dc5a30d910d1e006834686230c4457a4a1580b22b6a480ca1513d1002648080088d531c2c35448199032278a08cc0a302312c063f987f105dd2bfe28e851913fd2bf64d8873295f711b423782ec95f31d1c3984af7935a27d257ac46d13312bce6c984d495e3018c4f74aef8b521cea2c8c9f512421642576c05d00612bae4f1803701d52ba619b873e95cf) (ReplayFast.packedGroup 6 0xc9458688a299bf0a340724cdd93d6168c0b78252948f27ac2d18a469913083c4f54ac1986a2b04611497f8d5230444bf8be6816b02d46444cd799ae322266dccd7180905ae0c9821302d61d8a66cc2270ea5335e0b9817b06ad2d060908b4099ab05cc0bd834c99a705942668942999b098c666425b93d605bc12d85ad00ae197a184c19503260bb438f830899a311842df83130a6e334c5bd8cd10a0d334e4f585bf041e16044c64cd193d614dc2418ada96cb0b045b28ccf83260bb2666c1550cad332e02e871699931d1c3c08c60845b21644f940f18fae216463d822d0f7e247c0784cc782420462630c77314f61cf2226cc61089933160c382f0998711d449e4c9f92d6327a660c9e316ba2e6a65fc98f127932f600d8019003a25c265dcd2d0ff132e63db881a996f27bc68486e10f6132d620d8435082132ce20d88d2996327bc685836118a91f3e18787ce93970a1c4e54caf8a22055c2c984a88b371e0c39e44798b1e166a224c47908912a1e3f089408c6f1d5c5438636995b19e460b4abd841e2af2655cc43085518ce33c863295c3030c5704ca99606345a62ecc5d0cc91e9610c87a48297063c0a54ca781962cd2652c285104d328e0ce862c99430d1422a4c9f9a2e31466968be8981b356c3d94b85808210940724b838b0a027411b4139970a04e45c149f993f233d2408cc2d186a1b64628480794d61f6a327c7bf10c90ac64f787d70a7e1c3448f8921066e0ac440388108c37327c31142b193de27a43c7899b0c361efc32782b11819327e029866698f72a9c64d4c158d6a30fc5f586e11a161eaa436c45b0b0221b25f2c67b19352cae61686b7175a2f6453245238432148a4ccc58510d9072e09081250246072a1bcc28511a50dce5a2837906e51f76010866181461982291c9eb052e148a3e7c38b13310d1e0648315165509360098015068d03c63ee824d01e112463e7849086fb0df424847d18f9e1f422f4c37d0fa111e62f484788ff32f943fc4c1397ca35525f4cbe51aa50fce1f98be8818b03145f4444d98f611325f3cc1317cd05662e58158981b30544f64b8b90b20e3c5c540e9851a03a2597cc0d13d915de2bb89f495e32cbc4fa499b933627ba54dca9b13e908861108af095cf23e44f7844100be0d3a55cc01115cd243e00f890e9547008400e8ab89367084455148d188b2063428889bc8a9f11d42a7469f88d21a7a2bcc5b70af11f6622e89b28d5b1f64356486590ca2342170c22705c12e4e5c989ea979302bc5e44c9d8076048c0f4805301051dc667f86b18ee21ac2270c4df09c214525c6c381171929165228c0e993723945014bbd94d62ef44ff4c999712250264bca6b14552a960918aa4992b08540488232992702443d24c91853e045a647c3810842233a646c5810ad1322e6ad8d689913145408b4c87851a1dca184c0a5022500e618480388c8302543204c85831606241764a6594ca1ac201cc18b0071138e2718df888cf0e34233408584a6021412d44678a86119c34f4c8398c21cb25c9cc4317250dce1b9865e8d97356c6b2442b8d9610aa60bc8fd182d0cf619e833f0225320631a86d88ee31abc1348770900f14f44f787d71836201c2a04c7f93ce120424581b98376284c0dc439187222f9a589cb1317cd31f639e8a7b0ee52fae6958bea98f30a7c39e4c7793ea0cdc57c4c6f91a631ba63ac47508b62be20e5c127039531ce33d8b008397116c5a385ae838f072c0e389fe98e310742094c478ff635a46234c6f968e172e2538a2d094115e628f8579084e0a3c2e54c6b808214842128a0d0661317618080d097e33174358426f98ae31641378bf08d3f062434f4c69852e044a15cc2b913d5319e3f58a9898bf125c6f84c5d909e1dc253acbe113ce27a45fa81ed18791eee5f587bb14e9316e01a89e298ab344c61f4c538196135a628c9eb04d23182626c0cb09ad3126099812e988f35fc56f8af3155e1f0a1a8c9eb05220d42622cc7908992e960ab8ba4982330445f34a9992822a6449e4c3f9a522faa1b9c373168930f622a86349867084c10a82ec98630a4400342fb86b20bea617ca4104a9138e2718dfa88a334b43fd8be515be354c4098d6908a130ae31a8c36909f18d4373480f9a3e3484407884f140130a667f8d128ef3089c3bc4c279aca30966948beb1a9d277e4ef8bea88a32ac42284c2398ea10aa610c635186e312a60fc65f047913964fa874d0b15138e27184e505e10a4e1498254925b27ec4f1803b125a1f6a60ec91311190c3602c80c10619306e56a82ef0c2a0412328c6710ca12ef614a81168d3f085c5de456d8d3e15b20fbc1f70de9306601b8030982f23943f088de982b2b546064c0f85de190e32a8642981b1e3c3698a810c0d302e1b08cf48b37109c2e545778b3615dc3d147b18f561ec257cc9f513622be2602c5150c4518264fa83810c1109c662b827118b1300e3358b62980327b43a3877297ff028c1784763829e1d8a54ac7d715292fee108877297f31fec56f4bed97e627a45338bec9617204c5578b0a97ef1aac4eb4bf184e20bc25f7c94f0fae25225f6c63513a2281a4efcd0b13de33fc68989de84bb098412e4b0b9be237747008ded1616275a0a5c14b16452f0e2d485a30e7522ee4fa838111752f0617e82f29777059c36b4a7392761cc2513c15715b1)))) (q (q (ReplayFast.packedGroup 6 0x14dc4f9856f0a8a27ac16c82db19a60c94107898d116a022430b8542940b28144e989f2940b278c146897b13d5274e42a8cac92f71604230897a935316fc23089ad0bee27aa4bdc1f70ae122260b789ea90f71cc439d82111409213627c82529037179439847ad93c60a1c5c2475f8c3a1fea3abc2110ee51c7614e84d086b30b641ac83568d37197c1b48b448d230634325c85303c518f64e482ec854f1e1c153461796f601422c5c7810d9a1bda1fac9f515720fd22bbc2970e3914d656d89ea8a2f24d40ec448f80f6094a244c45312fd11be146875e886f132c2408485109910a62ce84c0875b22f41d643f5986632321eec5a10a690cb616c82f086571eb460787a0856b2dec1c5858106260d244aa816b0a8622d402e8051006210a4335881b119a1bc415a87b713a6056c25082fd0ccd07de29b831316f6141c2868209071616041a48325041e17342bb85a10a8622d402e803116f219ac5a2888b059e343419180d503ed01e61898078865327d43a3858a8113197c04482f0864b082c5cb430985da19fc5cb42c18cbe04d45a2429182de2aa203cc07913c5097614b805f0a6e10e438f8309022e29dc5da81e282e7089c3cd413d999e0bb402e85ac820b07cc17840ff82fe05ca078c057069d038632f84fa81770a4412e407981e227ac19280bb08b233444fa807913e616f42dc80f119960cb419489eb02de216429b82c10cfe2e5c17688b505ee024466f80e119a227d44f9807901e233241608ccb13d619fc5cb82ed05ee0cb419488b50122337c630874f034a14dc2cb897b199a03fc209807b020a089c09e40e181c20f745e140e192860d440978cf081770c3414b805f02de14dc0618439022a336c1ab80a5023e333c17681e308de038405d8aa904a20512153c8ef054d0bce4a1835111a504f63a78b8910ca179456a8ce0820b0bcc6828cfb091e0994564869b017903fe048816f08820fb432980a70f36089c6828aab091e092432b407988b233444f58d1101e227d4665832d06520cac29b89bd032604f41608b65116a0bdc467840f00fa01e4220843719be31843a3874f1712041424784c70992122407f89ff051608ca082cc610e9e05bc6828aa9044e1ee4432879b15aa04ec34889f081e303c427e8104834b19e447e81a4875b22e429986050c9505ce0b984ba820b04144f141a58c8a2c22082c10501e206944f5432793ea1d1c57e41a5834a05bc14b805f0a6e16e42de80c30872188c66b8d01024e0c9c66941a582de0a5c02f85370b7216f406184390c46335c092812719a60694193410599a227d44f98859195a255408243338c2e04ea082c9eb0c7a08445cb80f10b7a16e40b781050b52250c1a888d308660eb2082c9eb02de14dc31e8cd113ea1d444f980f110b204141fa80f113d618f41088b9706660eb21fac73b07bb140c19b893b123e2c1445189f1053e2d7a199ccd113ea27cc42c843308821d1c3a8874f0b7a16e4166853707ba0a0c4698d05044e283c432887b06661792082c53713d60bcc31e821119a227d43a38b970ea227cc0788859051a1db4082828d042233444fa8747172e1d443a789f310b20f741d641058e76145c4f580f107da0fd40b7821119a227d43a38b970ea214dc281833712760bd430081051a1e0bb45af80910ca6090c3774517866e24ec17a8601020a343c17688cd161a02441b88bb687bb165c29b82f30b7a16e4220843307ba0fd428b887b141e1d5a28bc2cd0a2e2e2440d47579a0a123c426463d93d605bc66889f513e621646308781051a26a44f5816f0a6e0bcc0788cd113ea27cc6308781051a165c444856f0b52047c6698943117e123c31e875693531ccc04e85a91286123c244875e909b132426384cd11a62d144458231012e137626e82f08ebf2c7454947578a062c8c1d6463d82de16f42dc843307ea234c5a283510462083433f8097199e014417843ad87460eb416188b50825145e4bb809c890727cc42c8337160a195445b88810ead0c9e2ce8309177a07c40f142f382fe05cc68240f181e2278a153c9a90ebd03c64f58cd113e6345468884590a6e334416688e512aa0c9c4fa87e1054e2084179874f0ea203c419b8b99044e2a3a179c7e1052e017c4fa88590a6e120c48f8921066e2a9c63d843901860d4c08a8cd7109a029c180863d05e5120e0b7829713ea14dc5ad856f0b52047c4a184830a0e0654667867f0a2d345647383a28fc719ac4fd43278fc60c9a688c9f513e62164656413d88662de4205813d1169343e3a3874f0422000408f82bd0bca2b5409d8d050d5a1804030848f0912233413f865706e2197a572cae513e922264f98cd113ea216416687330d3a2c144418889066622dc19b4d0d93fe2d1414182369a0f169c14c85349a0b05bc25f4d0392422a9a0d2c11f027a0d5c25f8413034a234a680c2cd023e0b04679426b84d60d7267dc2f106be33e602b835699e723946794cf7852e16b2607c227166126164eb86ab1bd217c44c244ff89fe303a667c195199d33ce1a583570faa212c41040b9817203840ee4cf186520cb44fd427984fa09e4178487d8e6e1522109c21310f933be4bf8ced93ba3042675c12708ad33a60b28aa899cf05940f1464b8c961a12022c66b0089239e18988e699cb10dc2074ce3969e1a12044c097011107be0f786d699c3) (q (ReplayFast.packedGroup 6 0x1ec06a89f50cea17944f989f50a6e193c4328227151d01ee4f580d513ea05bc68389e300f619e453d80cb160a174434e828d0f722aa4046850d09da2de421b408d81aa27d44f98859160a1cc403c8ad902b614dc28385b9144e1a742b782db044e05bc3dc8aa914f6278c2e8877f0f0e0a345f186750ce208b468380cb10ca2b54154808d040e0c0c20d812f0bb627ec3ce866b012e0e4c54685ae811b05bc55484c9117e0c94179888b0cfe083409e805d00621bfc335844280f719e433a80cb0486023406a89f50bca0004667807b00f2278c4f580910e9e28bc1088d0702de02ec127828b0a6e140c4328b79044e234c682408d81aa27d4121807913c619d42f28001199e084433c80cb011a029c4f189eb0a6e05746838283051603744f5816f088210cc17988d30f7205cc25f424f93d605bc68389e30a6e1bbc12782670836109c16782f311a628c43dc8ae4849f1bbc4b982650cbe199c16c84be8487032c06a807918c20a344f58d0702de057412180790196318414680d513e605740b78d0713ea216421983d907da093c06a89f513e6065429b867f0002050456a856f15e1093e4fa883d09e22c1434e8be30f720d4436a42438486065406a89f513e614dc33f800102822b542b78af08487278c33c80cb13ea140c582840f16f21a7421387b905e508b64fa8b07041320d4398416b825a04ba0aec16f1a0e06544f185370622333c33f8091011a1bbc12182490d8625cc20d842705e503764f18503081503564f180d5042214dc0b5815d00be03743a389eb052e11842df80c30872082428385750c4614341ee8a6a82e3053c32b40dd82e216040ae805f02d6035410884610a6e16fc06184390412141c28688e50fc227ac14b8ccd13e62d04552862310aa0bc4092812701ba237c33e822d0ad615d42d089fe82e3057402f816b08c205c42df80c308722e7c1fa89ea83ef0dc44ca415d82ba05ac06a821108c214dc2df850703ee1d1c12789ea83ef14dc230816b0b7e141c2868957041205c41c5838d071e0354108858113d60c9417688b505ea2de411681f70b9a15d450d85a11a19093e56d85a309021e8a116c74f0ea226445be8b890655073e0a782ec82e3160406a821108c216fc2b485731306264c4c88bc313d505ae23085bf16f603541088581131a27aa06ac0d513c5037e06f849e81b71a6c32b40d581b601e406a878102d611842df8b7b0b0227ac107898c82d711842df85370a0e143c3f08439056a030c21c867681af0f4c49a857c81ab11842df834902d6030c21c805f0a6e160406b817101aa083c4f540d593d60a5c3118325022a150c5b183470cd60354127823306ee078c0ad872b088505c62df816b15c2106c29b846101ae141c2868209018610e402f8171041e27aa0b8c9230b32167c5de40d782d6160421c85bf00be11840ca819316f62b8406b89ea81bb23e45738175151d035e06182970c46083c08a80d701ba05c4362416b81b605764e989f281b7278c2df822d02ba01e415288e7173e160420d80c30872017c29b84610b7e141c286816b0a8601445b180db022e285c14a829d11a6073c16781550b32130c16c82f104f20b42249c05f18f2045a1fac623041e2e5c06d87630a850b4604385b4854b0a943c08c60854b01e423087cf054a14dc2df822d0a0e05ac32d8c89116a0b442a18051158a2b6c4f542d18b0216fc230898d13d50a96152878118c10a9616882a4870f0d3c0ba834a86cf0b6426242d18b0216fc0658b790a6e118411685070a1a08241b3856513d6341c5a282d115b50d9e23085bf0bee27aa168c4850cad0abe3eb862a854b16fc2c08461054a083c4f542a5931a27aa116c4610b7e2dec2c08c89131a27aa0b8c249046d05762df89e302ba1b3429b846112a21e041a486f1137608b4152822d02ba189c50e867b0d0e05743c0853708c208b43138193032a01e42c089f310aa13e40b88386854b141c28787b711ca18043f0882306ce0b4415286470eba27ac157820f112e2e2c4f9436792621a1c33d8772845b05743c08a5d165105762df815d124a160423080790a6e08b41b3815d122626a21b3c507122624ec48a8917090e143c24c897b154e278c32d88e5013a08cc65c8c0318660fd416d8557098508b60ae892512262814630415d92a216fc30b805f0b0211840ae822d10c20d9c430858108c214dc14689e30c5226b44cf85450b02118429b85ff0ae6005c6678c95092614d2314c507093202742ff823286cf13e43f089490e7a0a7c38a8648845b0d9c4d6828d045a278a1b3c9e3087226b402f8b9f045a030c39e80dd1921057630b897b02ba0d9a27cc9ad133e151439e85ff053e15cc00b8ccf09f233722ffc20f13d505c66198001154e18a40b883f505b6155c25c436780be118429b84391352141c28787b711ca1f84410894913c620a406185ff0e7a0d9c14f8715016926a62308079032a2dec1fa415d8c2e05744bd4763818200c20aec28d00be160423080790a6e10e44d485070a1e12643db88e50fc233cc4108cb9129219ac4148b630bfe05d41b8815d0f9e30ca0aec5691586150c178815d0ec526a62308079032a2dec1fa497b93520a344f1897b13d526a64f1843900be2e7c061873d053e045c06e897b13d5185e2df8c6113520a344f18a05045b08b44cf858108c2) (ReplayFast.packedGroup 6 0x2c5c1dc46ff9c12140c51d88f08ddf108404986770fb60ee40568a288dab382427784ed11e11ade09088188d4f2c6458d84be8cef108404983b4846b026c11a466d813608c215dc2bb05ad186630c89ee84b707a412d46198c3225a42e946698586128232dc8551959097e057808704bd012e0ef804b06ed19263038a8109ad191e4f3828702ae093c51c81b28c7b28e40ec463588422e72318c2110e8e19b44f5462b916a2844176462992262f4a1eec3dd1625185e5a489ea8bff20d44fa45cd81261e922d9c85d0b530b6459845a19ad6202c56f88130d6611242fc860d1c0237c45578af30b0b1b2c6c0457d8b2e16143a44577929e24fa2bacc110e362c4a2b4cbf313d2279c5ef871b187915965a684b88aaf14942968a6a8a8b230c4638a00892f168c556416b9bd2125c6f8816a8a6b1bac6a3413b82760bc2059c9eb0cbe0bc432b80b304ad147e17882c70b5d14364f687471055039e4f1803d0246039a27cc351184513c619b8955161d1376178866719d11316550811c893335f421e448f808603aa242c1fb03b10b5650c834f00aa016c17882d505d90dee14b8b4086eb0b0c24f437384c60dca05bc9e905e2214c05b81dc86e709941b9837506f60bc2241c9ef167a0bc41af82d9143111e61b18b4488af27a442982f102ca077221bc0610f3d10ce4f181e510a61454217c0990fb510ae390863c8853024c3ed440b93c6030401a89ff14d632921fec9e3050e00ec36e43f5850208e21f7c1570cd1035606a89f487c327a429b805f0aed081e217820683570ee40d580bc87bb1c2c4f48bf517fa33ba1ecc72b03e627a21dfc28d04221dca1c9c2cb077d0dc6333836b85e2197c5dd435b80c6306a1abc31717950d46229870b17fa30445c943499c020d1e30689d686831c7c320433388422b82195c9e903be2aec4294311829620da184cc4314c90c0e0528c68837306e44f342f3812205ca168c43b086a07aa160c2ed106e2d8a15ac2c910a50a965b7812914cd0a5622c8667123909e633884d6848f118c184420399ea32da082cc071812080c4f3871b13d226040824241848e09040894277814e1a54089425d80be188c4f5425b83f61a12127c9cb13cd090e3bd8a008413279c14389cc840f147c4be41a596ba278c5b78129165505ae6f48ddf1bda380c4c2415d88a61c2c5fe8c1108aa18d44088c2d0d6e10ac5ec872c8283006400d801d0d19001e189800681af0b641a640d58b4616ca003c0d513ea001c06b847515f221644f940d781aa27d4003878101ae300209dc66705b2130a06bc9e30196001c3c080d513ea14dc4f5816f13e6216419385a90ade334c55d8aa9044e0b6c06b80d513ea001c4f98859160a2be206bc05f052e14545a086230c4a199c3488441014e029400185d7199e14cc4aa80d681b7055426684a0817727d44d68208811b0cdc54a400793c6001c0618459011a27aa03dc7d5193501e62c485b480bb3334044400793c611644f589f302de341c03d80d513ea14dc116800700ba08443a7875100f216a44df89c10ade0bcc1138303107625544328b89054e179409d8a010c022c34428835b119901e606a89f500ba1d443a78211000e08b422c89eb13e62164683832500f601e429b80bb01aa27d402e87510e9e0844003822d13d601ec22c89f310b205bc683832500f214dc28481a502ba142410884590a6e000418881410bca341435684cb0902121406d835482bb22d40b5822705b218c4460815d0982167406a89f50ea21d3c29b84ed171221945be8b790a1213c44458bd482d734142658481090a195c32f869b19f102ee5728a31098e13241218207083604bc4aa8b890176089c31888651182179451a84570c020dac46640bb8ea21d3c5c48955083602ec000864f116a0d541b5835b0fc623320aec4c909021214121865708361a6c160845681770ccc2f2405d80f627ac26b878f053e03544fa845913e605bc19280790a6e196c02e85a90ade2aec55482db02ba04f4106825a80bb27ac03d80d513ea135c3c7845913e6216441e865b053e001c1168d07064a01e439f8593017628c45ab84cb00ba01e406a89f508b227ac4f988590e660c9403d800709ae20f43c780bb1462132c2c98b570e7e196c14f819502ba05ac02b80890cfe1f620b5c9f3172a240c356848280bb16b45ed805700ba1a9c04480970cfe0c441f083fd02d61e720aec19502de116419284af05b622d433f813d091e057205dc78f053e27cc27884ed13a616b4205805d09d1001e11680d513ea27ac22c89f310b205bc68380790a6e1104219800704220bcc3dc859d04863414113879b014e02ec1678ae51461001e219822d13d603544fa845913e62164683807b00f214dc26b824f053e015c02e83411a0a15bc26388d30cce1cfc5a2828304ee04b421b867f000e0c440e183ed17b5093e03c845913d60c9412783ef062222d2127c07b09ae0a7c3c785ad13d601ec32d819508b20c9403c815d09d1090e26384cb099a234c5a2888b050609dc26e422d8a1a16e4145847880f7116403d417382ae2a7a06ec155046101ee065807b13d6023621c805f052e03544fa89f310b229dc311832500f214dc683816f01ba0b6c16c825d02aa334c266808d0f722b9425140dd9a0a0d5c0398666811b142428689e3154a29ac333842880f7))) (q (q (ReplayFast.packedGroup 6 0xa7c324492584221d1c457490988b606fe1788667037d241e19b891a91db0e0419948e7852e017c0f148e18a22173a217c9e30a2a10bc17848c993d214c44fb404b82de012a26fc26709be16d2457c287124d07964f3815303ca06e2451c18d137906ae22981aa846b164c11a487f9212281c4f3486d96ae292406d461385de184c45742b1856227b21f9c3f3180e03145348be117be28f46044379899a0de21d6c3ad13cd1bbe37789e285ab0b544f744f18fae13c209ec13d13d1216e42d8be490a3083c483482388d6208a315c62b13c50d465318350903727ac0b3825701ee250a160cccf058113e653184f89023215460b41fd91f207f23e7c9ed0f1a09e23deccf713d10d5e18983568f6f33244f6407b90aa01ea2cdc59b13d91e964cc89f48f1714fc4b6474993ea1d2454b87308c9319244f645cd933a27d2147c3890b99081e147820684ef0a7c13b42a792be0a9a192c46506491d7618a87bc8e9731844f64741841a324a18cc31913911cae43689f48dff11c43e7464390b6190a2bac8111ae10f762ba83dc8df7007400c81048dab008c00f81048cdb116c56d415f853e094a09fc13f02be12e2335c04301c919861468972837712943d281ba8bfb1af439945dd8f1627b22d5c9130aed15f61aa806506950fbe0ab83ee8ad3244c5e744d5967a05044f586610d190fbe29085fa852b13546bd8d7d0dd6351c3d9428986021cba111c53f128906ae5f6856882d7206c4fa40fd90b221d443589eb01fa06ac0b582230186278a111ce0913c6108404e86d51742088c1068a410416210c41b88f10b7a16e452583b9052a066c141821b08720a2214ac17d0f3a25cc05682f102aa08c2111ce0913c610845d086d513c6027421089e712aa38242c98843045a33342fa82c90586066c0ed828d05060a541f78223087210ec14443ef93c6195c191814f0bba19ac57a429593c60bc432f80ad06462a444fd428993de182c3b14281976227b20edc9e312e601720ebc969152905ae0d581d713ce05ac28641d793ce27b43c080cb16e505ae0d58bdf14d2031400580fd13ce1c6c3db895510e221cc67a8c4313d621ac6c388591a8e21d4704828105de2e2430088ed13da31b43c7878113b22dbc229898b0d0a37a46eb89e316ba04a44bf872f0e0a1c0c2f8842103b630ec5218bf3136a2e843e587d1188a1ac427c898f087225ac67f8c15196e38d46ad8d091a2e075c6a787b50f661fa45f48d6b1b0235ec259861d0ffe2bcc23b843d102605aa140c9e712aa248436085ab0df61bdc3c089ec8453164c16183ee8357382443a886b035627bc189863513c506ae43880fd13d621ac42c8a9710ea38244b487d70bfa08a417c8921053606ac3a589e30842030c36a8ba10c1610d44a48b2d08b2173c1bc89288357382414d87d712d227b430585e5129215f44ab815716d62a8c161871f0c8220dc45282ed0dca0a5432f80a30cda026c14082890ec60f0c0d546279bfe38d45fb45fd81fa21c443989eb10d621d41778e090c16278c21081fd01861b545d08439086a10ec30c822708b2173c1bc85b109ee13d447845b1898628dc25f437993c6132c28a877b051e0de2277c7910011096e189863481fb21ac43a8e0901fa0c4c4f1863483cf0b0c273410985de2e2456a88a281fb27b44f589e902de21ac43a8e0901fa1d1c14b85310c4e216443a886b152e03f408489e70f0225544f48e0903ce16c417e825b05fa279c3c089550e8e21ac42c8a9710ea18042f089e30d82297437b86d507b207ec178809d0e55096e4ec86f104b6056c22c86670bb213bc27684148b6321c443980fd10b221d44358a970212279c4aa87810bfa27bc3eb893503ce27ac4f482970e8e38244f181fd14ba16c437f87408c4f077c31380cb0dfe278a3a0c0610b5917f64f389c50bfa0f6e3a0868483cf10844f141098e8e27ac4f4816f1c1204240f481e7052e0f6c4f58e0913d206342d680610a6205bc59684590b1a24e44f1842103fa174c11384b91a0a169c4698667078621fa1edc3db122626bc3a485bf08d6263445688d087b727a40f48e090a22079422c8b7713d6079c1ed85a70b3a1d744f143db88b214c426088c700fe17d442885bd11a20f6c268407f811601fc12a48c7815e021c12a4851883e1064469475d8a22108404c85f5078607ac147875c83fb11040618ba0837f0b242e541099c1227a40c6816f0a62077207ec0fd0842278a07ece0913d206fc29889eb02de03f414b886b10ea38244f1809d01862e8437f88c90f3903f670489e90a6227ac0b7886b10ea0a5c08489e913d605bc435887501f904260ef85031476105207ec109051a38244f489e70a6225544f1828b118e278c4f5829b01862e8421a80fd020e27ec021868503fa27fc5a28850918f030c37f837690a3167412a41bf837e0a1c4f141bf9c1227ac2c981570cda055c28889e9031a05bc29881bf10a2230e1318186837f27a40f48a8d037d225e0ab8593163a2f1a336c2650cd9214622c82f10cce0b2465748238b7e168c55e48119ae60f3c47047b790b221d43db89e28fc706344f347b78596107442147a5836a265a3cdc2cb108504be04c8667146104b60978c49025a199a3bdcb611032199a0d4c04313f5069e0d481a701c91d8e22c88d30bb11d762dc897c8e57382455189130afa) (ReplayFast.packedGroup 6 0x31461d46fd818a002a36cc87f0db11b9e43f86e68d5321fc61b445388a61aa2214c4530e150d161a286a883a3294c591407983a201e21a8c3510e59005600a84288d73116450d46138fce2732253cad50c25107e1a88caa87c71f5442d42e98fc2107a159c6fd05d20acc3c586b907c625ba0a1c143023e12bc25345c18b8227a2513c28d144d298e4d68a6289b3082c26c46b78d6e278a525c9131495137e2c484de90a3116c42845698ad227d23f8c317165519063f889ec819b03343204a83950627d21eecc6d08a61c2c0628b5907ba2d7a5c9c53f12fe04ea501c7d514052d7e5af8bb096c7165c4a6490f918e243a589cc6d1626114c38580c50f6e2d8c1be8c4517260f745ae8b5896272f8453480c518da114c5898b5f06fa2e4c6224aad8f962ab25d8c37d172631125d1c7d711352e66622837c955b2ab41be4b9792aa2e563f0893e8d4725a43514b939876290a5c5c591123e2a9a5c2c9eb188609a43e64b83868a1c2a5bec4e90f351afe48986be914711ac4514b7998da17a45b180c508a61c2a5b4c9eb188609a45464b6585b609fa5b1cc4313d6002c13487cc96bf002c61d87ca96b32dbc094844a96a70fcc616800b18721f2a5a6c3810f352d2622c8472968724c41784b318fb222d23f1c0070fc52cb6146874a965714fc27b89408fe31e046004299825a27a44f5829902de1fc40408666965327a42178433052e2dd40298ca28c830e0c32046f98df2279a218c9e308621e72181c43906052c8e456898c9513144445285068ac7016c31142ad841e3332151c2a30559131608b84410989157e5c4891a881f104c2af840e881b15742b1840c8607017c18142f3802a003461982f2883f0c5c3eb863513dd0ad64f3814d03122db415a81b8882316dc20f8410903f207c40e82cd151106ee0bf81ba932722944c94b1980a618920bfc17f093d01361788515009a188a491c20f1245139649d84e4936f2d0c4db41fb93d207ec485463d93d214f40b78ac9052e017c31e4a7597ea0fcc005839118761f2c4f489e308a629d461b86e3188a12443fb87f91a5a345c4b5885719e9242e4f4829712152c5e18985bd19c92c360658774960f1a140ad8957093d2bf602180410de12b9e4f18ab30a2a02645754ae1883605f4675493182aa197c4f2479f9a8e1ed4498442993c622d421442a385461e7a4bdc97b13c51eee0f689e8838732c43dd8c3e838302745a9411383860704089406580ca01cc3114ad990ea27d23d5c9f50b02116c10780d489a330fc5f58bc50f5510fe21f853909a11e6e216879a959327a402f853d14fd18e616d8b308123278c04887ac812b025431c4ac78c7e27ca480c06d005e24021a0c31b068220da0f5c3c7078207aa562c167099a12f24aec9e712ba0eee30086f0838f0ed41dd81ad038d236618b88d90825275e08c80a313ad2b0e4fa8859064d0dde31e837693bf342c4f787e90fee302c4b5434993be353a057caaf0691022e057808b0775195e0a8865695730d9423c40ef824600ec077484d8f72213255bc9e917e61c6c5504aad94863112555c78118b6279a517c7b90aa61cfa2f1c0a70bc514b6292852d13fd06ae0d586e6914f2e04453457d8afa0bc2144c2890ae91fbe5178d7088e70b6426585b0842711cc10947e98fd21fbc5e28d1691db2444476445588a6115251cc16f14712aa62db85bb13fd2a8e02f8439022929fe4f4816f14fd11464b587f71a2e187422842b98572308a550cbfd18212a7e10789ea846f027411b8b8316d12a6e2c98ccc952f244431a476181261d8254ac7b910ea156454d417b958e14540bd83b2884f0084011801d0afe2422100c427196501e61008b4500f12a4e4b487eb12812a3e4b48c66951b313c63245778fc215da540c9ef1a121b8462a4a6597122f2a4e9ca6f13a5298e2cb809d0769292e4a88944947b14fc29b894487cf1df41f341e380ae07a40f14a39947227a2151c2a30f2528ee02a834c947314f41bb497d88ea13ac5e840f193de0d7c29e80f112f928de5c485aa946b1fac44d472d8d5e09a439649bb937627d2517c5451ae528a64d289bf0e65289e3c087c71799286e28789bc943307d44ff48b78d7a1d22439c873116d21f649083370bc222da098c5970afe1d22071c1310132038a2c1c58310f90f9e3c683e68ecf089c2d844d9829e2962269cab709a6136453545c1852e05bc48042719812301c62b8c5904e21d9c2e04a1582ce13021a4cdf1102a0d22173c79f05ce1e223dec9e9032a01643de4a118a4a131c2d84a0793ea13044f987b916b128162e7899f13fb008421749f788b6234c25249d9870220fa4bbc42112ed195e1078656810302044ebc0ab04a9274e39c8bc102091fc64f4853b02de2c52272c7f10fe61392270c4e114d5273617787bf17311116108874708892236343888c8947053422f84a29377244c4dd49cb93c604845d146378c6e27ca4e4c72f000615d24e2c9f510b202ea4ddc9af0e9126a6210842e933f173c0df499d866e27d24ccc31d1429265e0f48053024600ec2ea8082932b10d420c8ba082eb05d42a5499385da118c5ee416393d2062c14b805902c5261616483c90765260e4fa857f08b603524c0c9ef120617b24bfc5a308b628ca4bec9fd05e125ee06189fa92db30bc129495f887a24c66068d7c924f)) (q (ReplayFast.packedGroup 6 0x96238fc71f06060bb25e5c7d71795303e6a38c50981b30fc4b74c0792aa2502601c0cb0ee52ffe4a78687127d2fde054899e97e302b42fa45ad8a0616b2182ccd302750afe18282be97db09643548c4a8e6f1cdc397471d8b3e10ec38e4a1999521f1a30accfd14b513fe30a84fe879b028c26e43c59ae235cc14483cd078a286224dcc2b09352fae6158c8097d30f2408247378e6e1fba591cc3516452f9e0b7853d06ed2f961898bc297bb1edc4fa4a5b90fe296a255c81318a212aa5eacc6d16e12e16266845b02ce168c25e4b7f81961dca08ec0a30242047212fc25f15991f764f580190fb92c6600e801b0a2a030c58c476d8fa61db2280c4750a0224f2275c47509d62b764ab86a48b87255c2e14069805e01a43114ac193ce0bb445282088fc727a43f18ac88727164c1c94ab192ae144449f49e18cce2f1a415c78f10562f8422949cd97e627a45818a6715b9235e4f58c4304d22fc2304c5bf0c111f1e62889e113991aee1348ac0895735a455883468937312c12cc26916e102be6b487ff1afe2b7c57980ae809b27ac051825880571aec2994029832a27a40158029005a0044007800d13ea1f1c24d89eb009a1cf43b989e3053e12ac4f78b4113e621ac29788d708722f6c3418277070e0bc411387530f72116451944ab93da1f1c02687730322279c0ca89e913ea0bd433d84f0809b06544f489f513da1f1c24d89eb005600a401389e3095604845bf843913c61d1c1088abf009a2a6a5bfc9ed13ea06540c889e913ce27bc17a875109e12afe2978b488f8f278c01580270f8e108466f4aad96ae2dda53fc9ed0cf22cba2e4c09d0b9129563c0846e949b0304026498b93ce14440f248f78042007c00c828d0f0202244f148b1826e0412368c6d113d11f9e67e87e6912b15fc2b8482f831a2afa12cc25915ad1ebe41189ea8f5b279c3c0898a828b003c43b81448d6b33fc35a42a393de0a8c4f9476f912a27d21acc53d00be10e41ac42d785da13a416b476d8f5e20ba2fdc9eb17fe185a068c0d114a91036458840c8697114c55b8be0821b04341a542a185da22840a785fa847327a402c802714fd02c61318b7e812331b43a389eb04d230b462187510e9e278c5ae8b8901620a8461a8c4b16e202445d6876d109e08e45fa8bf30ede246c4aa860f08ea150423989ee8edf278c3a3821113ce22ba3b6cc6d0e8e27ac1348c43185a278c5ae87510e9e2e241508c3518962dc40488bad04221dbc3a8874f17121d1c6168c4312361c6c58289e916de07b4094876c8edf279c457476d97be1b9a150c42908a62ab4214845318222f845ac8b051235024605880210e8e30b421480c516d21f245c28c6d188a12440488cf510b61d443a78b891796375c4f1876f17aa361c4f582110cce0a8471a899108b61604494893e854333f443f86b5182a1fe44b788f71ab635a2058c74713c61dbc4f5821101620bc454d4239854a1154582891b17c1089635a8c15139a353c5ec40b18ede27ac3a3865f0ea21d3c5c489e30eda084411d89e712aa241c15086f102b608d2048c5930ea21d3c5c48bcb13c61dbc065874713d608445268287008202443d6852102ae017411c82c7044a127423a8183123631ac058824e949b1d1c10887510e9e2e245e589eb199a1db44f3891b12aa241c23a82a10de2056c1918265149923de4058adf0be238243e18a9b155e15d447b4b0397e62c0a5eccde90b41296e62889cd149f2f14689476f93c61dbc4f480cb149e27bc2e389e7050e027452d4a4f8ea21d3c5c480cb0e8e27ac1088bdb160a246c4f388ae84ff09fc527834c8edf2f644f780cb13d61d443a789e317b619d43b7803b17ca279a3b7c76f0eda27ac0658bd913de278c5ed89f10cea2f725f2cb89120d2f763a8874f1712241c31d89570c8d2f6e21c8aa497b3032c4f587510e9e018c0b7829713c6048c5ec803b13ce183c4aa854100d92f664fd842080db01b401781d897ab1d3c3a8867d066e2c0448d89e30e8e08444f388ae97a3117c2394bcf850e246c4f346259106351a05fc0a500be145405f86249373033c4dc4add9856274435444b78a7e25a44f4829702de014c1bb44b585b212dc25a8adc978f11645184bc3862e246a51fc211053e135a390c1850e41114e2298c1117ce28fc22a437786ee27a24bbc2270f1114ae29d852a854723e415143db813a25da0e3c60507b5047e08f81c697832eb4082884e908710844214bbb982227741a248f591ea2ed647188de9763213c4ee86e683e7214c17881f30df10d261a485a09643210c2c982c308de053c45a49cf8b262c82236c46d05b6273a2c5c52f0b610b161628a0088f3162c4f3436d88f20db432f469b988a277a23cc4790d352e663858a428e43113c0c18cea8d0727bc390868305d92d7e22a884e9493310442742fb858e0bea252c4a514921282595c9eb188609a4591cc4b0899281e0b78adb140d271e3f589c6868b0d146088be7147e3282581cb8317fa2f9c55b8be119412ab65ef8be103da2ada3ddc6a918562f8438d87bb17bd294e3e48aac94371bf438587cb14862e62225cb83089527366978be892df34bc60947f99a5e1fe24b5cd2d18251fa658187e890ff2c0c68c485b92d61fa23f3c96b1a311e2e6318c2287e70fcc61c472d87e630ea005c3f3001503160628c388e17) (ReplayFast.packedGroup 6 0x275a1a6c45b0bed04fe4f585a308b605bc4f3895513de1f5c2a08abb15b6133428a80c30b4a089c040813f0b7e246c182872a827f27ac4f3895513de1f5c2a080c30f020d343a3813f164d0d3622d85f6860b26244f9885902de168c14b84c500a622dc3334169891626f40b4883683ab14f41824081810207541a689e70eba0e04210845b0fb227ac1a385a30d3e21dc3a389d90ae62cc423c80930cc21d2a1a6c9eb033f15fc1c0845b033d07560408381018610e402f8c8f082216ec4f58c330c4611a4269849683a7030c0908099142e021c5044081869a0d8c2df89eb005a16ec0b1816f0b46109c22d89ef0fae15fc1c0842113e6067c1de899b165e089c3df80cb0cea16945c28b8103aa074c596808112e10ef64f989ef120605bc2d1869f0b7e15e422d857f070210843d287470ac22cb43a5877d0f0616642bd80cb18a6100c45a88630f2a057c161886f014e0ef411384ad0bae0ddc2a2806105cd16664f989ef120605bc2d1845b15b612f429f82b1044e1c3465f865513121d4a2bdc2990ef5067e3db820f01a9058e0b785a30af2116c4f787d70afe1084061816312d2170c5028c9d109601940cf844106f217b4225c2270979058e147869f084e116c2bf8163085e2ca425b8c9d16ea170c032819f050a27da0b1c15302c6133433482ec88672dd45024365858621da1b1c38110a227aa10ccb2f160a226a0dec45b0afe0e044c6821902de168c21389ef0fae10840618cb5171a1cdc21d829708660de42e58adb097a0b0c29f822710ee321460385d3006a07740de8713167d0ad628884211352145415a8015106d04fe22d857f070204fc2b8434d93de279c1a685bf0b8e1f5c48d85b712aa15043c0845b13d62b6c2d1816f0b4a0a6411383630e8e15843db898f1312297414b84c500a61b0a1b1c7a513d50d364f3895513de1f5c2a0878108b630bc52e8b27069a27ac09fca5d08b615fc1c08adb03a2168c0b785a5131a1d2c39e84cb099a246c09f8227053e14544c7898910ee0164262434d88b605e44f5429d889630420f9c7810e9505164798bb4810b0a7c042407f80fe22cc487402d8b6600b43ae89f318820e040a28913068e27aa0a2c1f3028a253c599418180be10e4061853d07020b641c38cd5069a10140c1836306ca060414e8621076e16642bd8bbc8b6727ac2d9847512261e922d9c14513de253c352434386860cec20941f383e6244c23a87a513d511c6238863888f3168c29e875d07021a7c4bf834708b615cc09d8561011d07ce0f989f3028a31041c08635062e253c49f41f3828a27bc4a787d7127d03de3be87830fdd00b6415853d028a279c4a8847913e631044f585a302de00b43f9868704221d0c3a28b0117a611d448a8adb0b522a9c07b8648805b27ac4f98c410702279c3c0802d01962fec6008982805b27ac4f98c41070220ac4f3895108f21b343c0802d04221d1c4c1402d82de0e04210853d0e7a31f414f870506060dec5ed805f15922e740ec802d0b6607ca07bc29f010a291c07b82f100ae1212343c7810ee6287446e867b0d0e2f4a415c14513d627bc4f386bf0e551cde22088f917191cd639787350e6d19b667a882a828b27cc0a285bf188115ce3ae885c890f27bc481878888c3119c4c94145828a31044f9414588c227ac298866d028a15cc5bd8487137915ce1078572828b14c42d1816f115a0c7418d85730a8611fc0a245738a6219b42d1848d0ae5229e1288c96913b1ee466c85b08b3f063414b8996843f087c45d443f99fa2a046a7429d8b3e0a7421f486990d22274177464b80be27ac14b864b0a4727ac0b785228c9716cc4f5885d02de168c29e8189042e192a3f9c9e712a211e43848705128a2a6448a89170fe631cc45341dd83ba078429f843690bb217431c82ec916f27ac4638acc81732a1405c82f08e0f27bc38389c6915319e43ca8648912b1f5c45488b68f8f0bfc63846af80ae2f9c14f864886df27bc4868789044e26da1a3c9f50fb221dc4c1417993ea0e0444a417582f205d209cca690dfa1f343e884531a1627bc22a8c2b189611344ef8b910c3a1fec56f8813068e38046f88aaf15e635fc6b48c510f8e0dbc64181390d5d12ae6eb87d110b62e4430e8bf91bae034427184aa8103020440c499388b2279c0c6816f10ee26344c98c3b18fd2ff667a89ef1a121b8464f4b8b95f22e2c320471996ba0a922b6c9ef0ada1c62415ccfd15011ce6477895a872320ac1c8435f88522ff461e8a671836304a135c26b06bd001639c8a6f0009196648a8658949f25ac527896e9353008400f801913c6030c4d440af8fd2199430e80ae939725a454c49798a42272c4cf46659a1227bc6548c4888ff11fc4bc43e78be2375c68489ef1c121fa46548c490c3a311a0e1ccff1a26070a13dc74707cd09ce011802101a109b613682730cc909d613a827b0cc9315600c801b01a1313e39984590f722aea624c6e118a131064fa8747137530f66768452800b0014082421f843e0f6a071c0e313c530ee04788529873306c625464b810a192a61bcc8104b130d62688d4e98670a3c54b4bbb97fa2eea617c2110e8e2ee2611c74713e9126e621849b13d5306e35489dd1855305e3ae846696572e0c5cc8c1503da2f7c3548b2a88a32e6450d8c4508a11c1e38386f6982b30ac5954c139896))))) (q (q (q (ReplayFast.packedGroup 6 0x17845d081fd05a218640ee404193de010467a808303da2dbc5c18b5d00fe2d6461e80ed19fa31b424d407f93de01043708b6f17061bf45ae8b59187a1c2c3e58cf517321f4404181ed00ee03b460a885b1a122e4465d89f3011600b43758e090be238d46c38dd71502293c3ff8adf0f862abc5798c8b1afd01060418041084a00b44f5816f00ee27d44f9808b10b231d456187b9117e0a5c061807f0cce130429d89790b1a161c1d888068117020c4f5802d00ee27d43a38e35011627ca079c475114204c41c186768117351c7048d0913de07b40b78de916de2e0c37e8d8716ba26a45ac8c3d0e162e643e5808b19ea03b460a8d5b118604e2076cb9b054a2f843078bf4811726a433382cb0a4200e425184e901da00e44d486670a420b2c25184e90842030c4bc85cf0b1a161c2178219012600543538125024e14aa041c9eb02de030c03b89f50e8e279c3c080f305361164298808317b60dec21c8b490626075417884930c3e16742dc850314d607c4473408381e627ac03b80fd16de2e0c5ef834517321bf438587cb198204a45ae8b2b09223424079802d13d6310c2f88de900ee38d46c38dd713e6351c04580030df631543fb8d5b0c3a020c6368cf51a8e2d745ef8b6f036219946b4880b15be33f45408d4f0b0a35945798b0b087a1e7c6bd82030e5e1ac43d68bf48117351c5ef8cc102522dbc1a28b5d16562e0c5cc86fd0e161f2c24889eb188631b40d887e90c3a199403b802d0be237a471a8d871bae27cc0458cf519fa2a046a78d6b0b0a202c5798477161610f43cf8203023a27bc3eb8bdf13ce29bc3088bf50d6104761448d7b1ab6359207ec53108b2279c3c0816f052e030c4fa874713e62b0c42c89b115f21ee42b78a730dbe313c49b8291044e133428a80af0cce000c58c8053014e188c22085d70a660f4c28b40af998e047422084368107108422c829701860b2c186803d0a1e0c1c19880830a061752045c4211a8e2dbc5c18bdf068a2e6437e870b0f96124401680f308b227ac0b785f11bd20a5c061807713ea1d1c71a8d871bae27cc165830d0a1e0c1c09780831ab6094c1e78cc7014602bc1f680fd0115094e28782cb08b2199c518422593ea27cc42c82528433283416b408b8116159c4a68254829313045b184a4827315d425540f396de2e0c5ef834518da286c5cc8c4500ee27d44f387810e8e174462189eb018604a471a802d02720e140798bdb06f610e42498125024e094c6a3866700be10e429e8e0913ce1e045ef85f11bd22dbc3a38d871bae2d740d887e90c3a052423a847303aa04142d3859d129a086467a8cfd10fe08943588bf50e0a1d6c37c41499c122f7c4f38d87177e2f0c4208715070e342c5fa810514321ac41a440f382720dfc2108b6f17062f7c1a28c6d14362e646228077188627ac0618d8713de356c4f3878117be05bc14b81291c6a00b44f987d712aa246c307854108ea2fd45ae835f02922b0c1d183a707521ee455d84c101e613341718515008e03ac11c806d008a2bf41978b50829327bc3708d090fee32a465d8e090be237a46eb8d4707ce19946b88d73079e16841cc839b130a353c082814884a727cc5618c750f72075210ccaff0f4d06c65b78bdf068a2d745f641498ee22a0209cc42100ee27d44f387810e8e17447048b6f17062f7c1a28b99188627ac0b7802d0be237a414b80c31c6a361c6eb89f304322f6c181837b0a7a10e45518b9d119e2a5c6ad866709261f1c18b8bd108be250c2d8851519ea09bc08287b90b4e1674124833b029225546038b5d1586176436b87151a8e07340d881c7078a2fd409c42199a1227bc5b78b8317be0d146368a1b1732311403b89e71c12310c4f5816f005a17c46f48297025238d46c38dd713e61b843eb89551236183c3fb854108ea2fd45ae835f195232ec10c86eb15861ee455d8d5b0ff62b7c3e18aaf15e635fc6b4896b150233fc358815f020908665b7812906be351c33285a11a9e2a0467e879b19e9057e4638acc827f0b2c098885f015216ba076c475114204c433b4083937a064c406408192aa1e0439c407793d605bc22d85a3117e04fc040894308e216a4264815f13ce15e434f8c170eba15cc45a8877011e07544298057007603b42dd812d01060da4554888b050a01dc12940ed90ee279c34f85a308b61114362848109162cb40d9407780ee03b20afc9eb027e1edc395408193d605bc2d1845b13e6020409f864313de240c10c80cb02be27ac09f87b70e55057e4f3834d0b7e2cbc324829f0f2a1e343eb83050e8e15841588a5d02be16941bb8783014e089c03085d705ce15221a6c9e713d603242338850843327bc4f585a308b627cc040813f0c860d342df85b706c6279c3eb83050e8e0ac410c8b2d15b610842bd43bd97c2114a1b1c9eb027e1edc395434d870221444f5431b93ce168c22d829111a20c7418d84cb08c105a61c685a308b60a445bd848102d10cae3c1895312b50c162bf8a9f0ad506f61078581183d04fe4f582970186116c2d1813f17b62d040ea413f93d604fc01681bd0b7e16ec0b141bd827e27ac0b785a3005a116c06189f301020d343a38305037a266429888d105222aec18d8460860b15e44f787d70b46116c14b80c312aa150456d85a50e3a13240968227060a246c0eb816f0a620634464832b05a2) (q (ReplayFast.packedGroup 6 0x1edc03a413f8bb617f203ac3ab030201d44f581d30f0200e43a384590a6e017c14b8c03168211cc0b78691143a1cf43b9867b02b204fc66741d3807205bc29b87810e8e1dcc33d845908e6017c14b8c0316821a4439e8ac90e0a1be436086450e2a25541de894882b305bc00082db05de16c436086670df21c140fd413f80721d1c29b845908e602fc26683bd140d01d603a89ef030227ac1d5816f0a621d1c01c8297018611641bf83f10706333c66383dc8173199c04c88c70be901d64f583ab13de060401c807507ee074c0b785310e8e116428183dc80eb27ac0b783ab0a620f4c0c0874700721e0414b89f313de23e443587d501861084016845912aa19042e883bd03ae2d6c4478a070ade132c11380b913de143c165813f060e01d435c40b9843e199c05c8b190b3e242c4808193014a178c49a8681058205641d843dd877a075c5038a850ccd0f4e1d587ae877b1d1c50e86410cf60cda1d5c181007225545cb863b12422a9c320436593ba2a821a3c7130e790bf616b8448853b27d42bf898306ca02a210fc12101320bf407587db077a010c2aa419f868a277414e415987560564563418193ea06040cf89ea8303060409789ea830300e44fa845b0702087c21c81d307ba06042db853d0872030c2e383d2830306044f5834712fe29321eec9f508b60e042bf857113d5087e4fa821f070200e41fb81d30b6e27bc3f580c312aa171c2a083d388b627ac2d18adb0532186a10fc9ef007225544fa838108b62ee406184210f022d342e48757043e0b3446a85ea878b0a7c39e43bd81320484247881e82b3000c302866702b10ec616183b68753279c1d686c70b061be21d0c3a507422db21c2cddd07090ade68489ef0dc21fda03ac30d032613a44f78ba900a62c6403a884b014a170466787150e261de415b43a7910a221c4104391955e20521c2caaf1be50db66b58d8086d335a440443638f921f321afc6fd0f95002e00587ca86b31f243e5434d9c6a1aca1a4ce350bdd0d0e71a85f8867738dc35943059c6e17ba16bce370bf10b4604f8728857f15ec4f142a5944a2c82008c01115cd02be5a080ae84df1abc4f44253896a27aa0ffc01b1261074623581d080f307fc03c4249872227b211fc5bb0e39086651c89e883e714442e141ed97ce27a20e3c1c713cd077655c836c802b0bfc1ac4013802600520d8c8a913d904e61bf82be825f18244fa411d92da27aa07bc0770db1020e22f84d880ff2864332407788a61aa201cc07f010600e403b89f50e8e1f640f980ed93ce1d7401d80ad165a32f2056c42103122cb4273408393d601fc29e816f007201dc4fa89f30f6e279c3ae80831586216457c8c75044a1ee42b78b0505b6192433f8084810700e403b89f50f6e279c4f5807f01062c14597863c810700e403b89f50f6e279c3a3802d13e604c4041851108b2267c4d4408380ee27d43a389f3026200e43db807f13ce1d744f5808308be228459884e911861bba041c0ed1a1601dc4fa874713e61d240418cf500fe00e43db89e708420ef463689eb1ab605bc6f48d87023a1e3c59784470bba2cb43a58c530ce21d54056870d0fbe1c3c48240ad93e627d43a387490eaa38244d289ab005a04c46a384290a7a17c471a8dd716762ac449e899f0e1e259c07b881901320aa4482880f015a17841d98451145e0b343e087a0823b279c31e40ed80ee27d44f98747005a04c401c87b700fe279c4f587d701da10843ae853d02de297c22f88a1166213a43778343030e12ec124823f0ec103b6076818d0a22262c5bb89a881db226c31e4083807201dc4fa87b710ad01fe03b89f5007201fc4f98ac310b2164457c864313d631d43dc891f010627bc27f8b0500c6022e4f989c1137e27bc481874710721d2c15887830ade177c4bb408393de27cc321806312722d2c1138a4480ff047467a807f010600ec0f48c55005a351c01c80771c6a27d46c3808b160a10a40f68d090be21d1c6eb8c6d0f6e0ef45978be10e162fd453a8455185603b43718cfd188a2a0452d8d4f17b238240c68511025d022e01c8077011627ca097c1b70ee5047603f802d0a420b2c5b5408388521bf44f780830dc233d46a3807f03da00e4684802d0be237a403b89f51c6a361c6eb8c6d0f6e0ef45f0870b0f9617a43fb861d023a2c145978bf508aa30ac3718c4517fa03b467e8a811a9e35ac5ec8585101638245798477031a262c5858575087a35ec6ad8d64823b00e403b808b13e503b63db83bd18da126a045c9f50e8e1d243ac874a810701fc01682cb0a422daa03fc03900ee27d43a381f313cd010644e84c0807327ac14b80c302de020c01c8bdb06060dec29e8aa30eba199c45084c108e60924662403980ee27d44f9803915861ee442c8c7513de01040418c9d1096048c4f580c300a6188c21d8435088212dc0b789ef018610843eb837908961e4a01cc0410246030c2108d4713d6014c311843b086a020c2cf8e0918aa34244f781ed005a17c46f48b6f170601dc4fa87471c6a361c6eb89f316ba0de45ac8c3d173231b41ee8c450fee187401c8cf517fa03b42d0849b087d00e62908039059603cc5184041810601044f5807713ea1d1c01689f308b223844f787d7084214440c6853102de0a5c06189f51352281421786670b2e16340988587189e16c44908875044e) (ReplayFast.packedGroup 6 0x1dcc50e867b18ee1a7c2df8523106e228a003c03913e600b4025800713de23e442a87810a6231d402c89eb01fa05bc2d185a500f6089c4aa809f10ca1caa04fcaa70d821be438381fb041e1b0a045c2110e8e27d44f585bf0b4611140b487a2805b012c01c89f30cb600b203ec9f5137e2b0a02cc78100f900b602c8039018600b409089eb0146285c1ef80970fb5016601c89e7009601644f98855171627d202cc039005a04844f580a3052e28ac1f883f710a100b6025802d13d6016403a822480b300e402589f3005a0ca44fa891f10aa1644553807b13dd00b602c803913e6012c42a8c7513d60a5c0b785a3005a14f4238897f0b5204ec05f8c8503c500b601c89eb018601640168c9d00ca0fc41fb8850805b00e4025802d00b227ac4f9885518ea199c56d853b02c502062c0892880fb0a7c39e405980b200e44f9804b10aa31d44f5897f0b520bc403ac0c317b501664f789eb0b4605bc025803913e6215463a87eb13ce1e044aa80810f5215044b289b709820ea411386670bc62c62025c07513ce00e44f980590cf2012c23a845908b6297c22f845d13ea21ac3a38731150627ac4d587b902de022c29e84bb0fc223d416c84210eba01f407682f110a603cc0a9847b0372140413d809f1729022e4f98059007219e4025845b13ea116423a874713de20e4045409f85ca176a045c7eb13ea21ac54189c111ea2252025c02d00ea279c025805913e6022c4f587d90e8e00e4076875d10d6108453f809f00fa0624041407d966213a403e409f8a7a11cc0b782f110a607540c387b9048a165405c81de8117012c4f589f50b4625fc03a89e7007214f402c867914fe09bc09d84210eba0e0414e404b8072016433c807513ce02dc3a3808b0a620634288809f007607a40db89eb14fe1ddc025409f80ea27cc0458531007202dc435802d13ce14440c688e10e8e27ac0b7809f13520bc44cf8597189d027e2bf83810b7e07444de408b80ea279c0ac803b13e6016401c8679016e21ac4f787eb0c6610843a38839033a062c0c4874b015a022c0d884e90f0616544df82eb013e101c43788e3044e176c4b084f2813f0274330408b816e1d1c01c80590cf220e453f807513ce05640f4803b13e621ac04589eb02de27bc3f586330842062c0c480ad03622cb414b84e900020b0c1da809f10e60604203886f11c60ac4113889503b22484030835b1006121a0cec07502b2279c1438cbc83032d841588b1482b302dc0e940b98316267c3338a2d034619a4056408b807227cc05b886b00b227bc3f5863311fa10843a3867900ea279c016857f070202e40f489eb02de1a7c53f883902b2101c45a886f058623a447182270b960ed41db84cf095a027c43981b1052e0764030836f05ce15b404585df0d7a151418f415993d6168c4f3803b0af215fc0ac818b015a2cb416182bf0b9505665968cbc817302dc4f58059007227bc2d1816f07021fac21082970172166205bc7a513d501f604c8bf10fb5016603a89e7007227cc05b847508b6297c22f845d13ea2acc4358a8313d61ee40b780590a7a0dec25d82d910a6239c0c5871e80b300e405b847508b227ac0b7807513ce27bc3f58a35030202dc23a8459007227bc51a87eb13e6116c4fa89eb02de0a5c3a3807513ce26a403e853f0a76251c280895703ca0bc4164845b13ea21ac2a780f300b221e40f0840507f6081c0ac407d80ea279c05b845b13ea116401c89f310d627bc47c87eb135211d451a842113d605bc14b8a830f72117c22e8ab314be12ec1bb822700c201643c488a101260294426807d0fb62c6c12a85f5024e0bc40e4884906020b8431f82e307aa0f420c0c29703d2014c25b850103c105660f58a22816f030c05b81590872048c12e41598186108405b81590e8e00e44f9886b00ea279c016818100ea279c0168427085e007c05b81d50b4627aa0c0c1a103aa1ee42ca819d0301068600f89fc8303017c29e874713e607540df87b900462d6c0c0891f12422a9c493419d940a28b40d081a30d6e1b7433380930cd2321205bc1590e8e00e44f98075005a279c05b821f031a14440f3803b03d206dc0ce421f807227cc0ac84210e8e01d44f3802d0186087c09187850339087e0ac81d283cf00e44f9886b00ea279c01680c308421d1c47085110a62281421785971112313a0cec9ef193a212c029812303d223e43f580c308422d843ed8093033a27ac14b84b70c5a0d1c3b2419d833a321464381310002340a0e9c02d00ea279c01c84210186164c4f9874713de074c29f81f31409074e43589a9043e21ac0c4818b1352199c0e989a90cce28142e581a10346079a10fc66703a628140df895700462a4c22b41d38b2a27ac3dc86c8816f074c01c89ef02b2108405b87eb0186048c3c28747047e14fc392867d0cf6087a11fc07513ce00b411f816313d5087e19b893c833b32140d0819d06e902de4f9802d007201d40ac80b70a76279c0b189ea816f21ac4f788f90186279c2138421085e27bc3f584270afe0c0400f8165030e054c26686630cd2130411387b90ab61d4c15180a712d2093464280b68303214c67382f082b3056403a89e713ea1d743254159805a01d40ac89f50301074e03a802d0303279c4708511031a109c2bf85bf056a26f20acc07513ce00b44f589f502f216ec0b140758302))) (q (q (ReplayFast.packedGroup 6 0x19f45ff897f0b460fe4147805b13ce188c0908384842f1ebc4f6800713d21f842f989571396116c2bf8a7f1352260c213864d06de2934311887700c20b0c16e406593da001c4f487af06ba279c10f81790aa615742a68a7f07ee102420289a9042e27bc0328a3312110d763f0835d12350a3e4d48908842f27b400389e9043e1d1c3f0860f174617cc4f38921123e255c5538c8707a505e64f9845b02f20e0421089ed000e27a43d780c30fc21d1c10f85a308b620fc10b828f13de183c5d185f313ce248448f898912ae2a9c1df83b684932c0c1248b6e84fb30a413e440780fe2f14628427d981a302c13e44038faa25541ae8b0e87f3260c48c8876878b0a341e243f58a1a1edc1fa41e183c227ca1a6c75f06990fd614f8b4086bb27b41ae8a9c836b279c176814d036a2d9a1f6cc29056b0ad46058c2484db2c1443e41e9972217c46f4897503d209b41a441e99722351c2f88de900fe07a21f3cbdf14d22a843968ca104fe311424d807e87bb27d42d589bb0fca1f7c3a643d990b227ca1eac477016d07560ea879a87271d7c628839283d325d4158837515be31540f480b6851f0a3c47643d396ea26a42bf899e87a3048c5b343cb92262fba1dbc9ef0fae25a44358cc30b2a10ca121c9f509de21ac1db8aa7046a238c12143bd91ca0ede4358aa714050ec643583b080930d0c2f88048876b133450a43b190ea23c2199c4e906650ebe146825c85f70e7417d43ab89a60cb21d4c667092e0bb21d2c75f0c2a0e4e56f88ff07250e7e56f839395e602de6f485f1016d0dd6628837486933034182831b06910cb64a1858b02ce0cb204cc099103203ac1468a90872329b41bb438592aa116c1c28940837714440ab81bb12390e1629f837686eb0c14612837486ef28cc09d437583be0d221b7c1230242267a1b6c06f069d0da622d85a3151e2a645c989ee83cf058c5f989e914ce079a0c1c1830af90d9e0b682ec86cb14b42d8435d8cf619f419b42758b0e16341cf83a5100d079e0f389d1184100b64f786e11a8e309c01641f183e20bc2139c7f710b609cc13a89d318290b8e1c282e286973424654834a80c7018c60e405996720162005c72d00150d6e0aa801f0036199c05e425997d60964524878a852b356c14a431b91fe077c375831a852b09dc0ef8d65052907be2a28798819f10e406781ee869b23fc1a4434b93de1b84151433b9a1227bc614833a86932b7c57980b685c70b8c2f881528583303415b82fd15be351c40986eb05810d1e158875f0c2a35c46b983cf17d2126a15ac6b518690a7614e8b55056902de3f68391016d03b668480ec816f0afc02480b684e310a40cf870b1486310c23e81e7182a09c4226433b8dc2303217ecc0d184a0c140ef82fc863f1b84612431b9a8e3092004c79500110c260cf8c38860b356c15a42fd95be2bcc17e42c191fe0b045798305089103de61680f685fb1fb41c8808b00920bf2182c7ed00920b5a175c41f061233fc1fc40bd8036007c05e4011803e003c008409f8852027c0b142e796062e0c5dd42e59c020d22045ce0106090126700808a808b01240224047808e0112171cddd0f890b8667f887e8583382419d42bf9c120d3215bccbb06d10ad63fc8368856318741b442a399761fea14ec7f90ffd01de03b86e284ff30ac371427d89a225ba13dc4d11aa109de61f8d5084df0a343b9425d8cd6278a0d1ca21034503de12e80f680cb01944f741b9837227a20ffc02303fd08165d881aa80f3081403c4141828227b2135c27f13dd09760cf87ba84a7124415b424d94a60ada0f4c1e915e509160be85b4847f27d44d089bf0e75061625d8185076502ae4f580a315ae02ac27d4235945227d2112c07f0d46342a0f2c9cd03c9067e0cf8162843f244c2bb41ef80b609da0f5c91317dd07a614488fe83cf01dc62541e194c214d40f041e598960ae20f1c7e5127d07863da895e83bf1b2c1b641d586fe0a8204ac2cb0129012e61689eb188609a402541d3883a13a4209404b80962eb20d0c829103905063a7877281fb10d40d0401593d605bc4f782ff0a7a017c21c834f166e050400a825309aa185c2fd84af0b3a169c051815510da163c07e41b982ca06e205ec02307b20daa04dc09b04fa0f2c05e41d18a1e27820e4c66706ce0bc20e1c26107e906e61ec81d8836f13a41c9406580ca1a220d8c4bb14be12e2058c59301b60ebc0584095883a02520d1cb070df1068620c8416833b21644f9418b97e6062c4f4418d9296258c543418b93ce2f7c38d8b5e81db03b46a741879226061a0c4c2650469054e7008152830325a448987eb12a2252207bc9eb030230dc4e880f6830f25444a2418184b227aa0b4c38110a102561c1809482c710a41a541598e5a290a0a9c3910c4d03f61ae826b03dd03ce5b7812901ed03b60e1866c816b10e41c380b4817f25545c4893e817319cc40840b786861122057cc45195102b64fd8ad31515027e1b284528117382430640599c021aaa025c84f11622ec201cc3c1078e27fa016cd4714c212646b88d73079e1ecc1e48bc10405001e4f980390096196c00389e7005a27ac2cf816f052e14c4025803913e6215463a80c3011601642df831a80b327d419484e5158626c44a6856f1272313c26e8227015d001e3c0804b007227cc42a8c75005a022c003851113d6) (ReplayFast.packedGroup 6 0x16044f182ad13d506ee4f6865b13e506d641189ea835f105c1dc41818a2a0bc401980ea823f083c04480b3023e279a0bac9e70bca1da41dd417193c6279c14381ba82bf0e343a0415189122fcc636845504b104ae55982d50d060cd407a4099959a048413283950646026208fc9ed11ee2b4208cc9e907c20a5c09e406580ca278a07dc16d005209940e440f5880a188a073c9910da502a65a783ac81372cd4073401193d6004433c89ec80231ebc00889ed13ea19f42f2809b13d2000406687bd048d026e00889ed01fa27d433e82ab13ce026c03a84f113dd026e210809b0536116400889ed0072197c1168211019603f454d809d0b260bc428a879d06462b341e180990506234c494409b81fa27b40088abf0556026a035cd0d14d6019e21a8622808f17944fa403980ca308a008c9eb01fa00e44f9811f0f72032c4f3822d13da19e433e8459015203d405489ed0cf211641168011023e1ee406580fd13ce16fc032820f1246160431783e507e233344c4829b008e14542698abf052227bc0eb89e8808f0e341c5858113f6188c0128543048e011c014806b0cbe2afc03340f593ea0a6c07a80fb13d2026c55f8a330a5e10e41788623012e0fd408c812b00b60a7c39e828d051e2edc10086db0cfd03ee148829702de057c33340f593ea279c09084d305220cb44f484f113dd02a64f684590cf2047c3dc80cb14f203d42df80a9124503d607e89ed0cf201d453c80390196026c4f48531052e05bc029806d0c460f7c4fd40a987ca0fc403489fa813727d44f7867d09e2279a01cc67b13d900a6105817080230b2c0a8809d0196109408f81af13ea27ac4f681a70cfa19ec14d8459060e1ee446d8029036a06bc4fa89eb02a203344f6867d0cf60a6c21288db0196008409086b701462b3400883c30506026c33781d502ea20d41f88891015100a60e888350ede1cc44488a6307660ffc1bf80290a16144c07a83c701f600e2014c9eb019a032c21289ed034e19f433d89f5060e237407e89e7111a14fc2838029199e19fc4f48181090503ee535828307ad03d60d389eb05e202cc0b3867f0052306457580fb01ea04720a8c0cb084a06d40d789eb13da069c33e867b0536116446d80bb0a1e08b40a8828d05060b2c51881d111a610d4663829f0e790546116809d0196109408f89eb034e11643dc8ca707ae05441278127024a1624163852d076a0bc20dac67913d906be2df811f08d61ee455e89ea834f048c50f41758d6e0f1466341518196109465380e6823f236c4f6867b0cfa047c20c8380823f2ba44fa40e781ce21b420440fd93da00d2044c65f050e195c04440e5916a25ca049c89f0cfe07fa01ac9eb02ea27d44f9886b01fa069c39987b90e9211d44f180e5007600d450980930b720ffc2de83e901860c443a0814b05da0a3c114809d0fb60494269818f13de0ef415d82f102a2059c1b584bd098206bc08f41a793c6039401d809307d205d406181a70b2e27d422c89af0a2228120d3c59713c62e1a072c09307d2278c061809d050e03920c7c7490e6611d43dc83aa81fb024c1ff83e902ea278c061828701fa03944f1809c81fb278c04e89e3062227d43a080c301fa00ec01a82870c620bc40a58afb05da0aea07ec287051d024e0ba89f513d6069c0c789ef13d60a6c0ba89f513c6024c07e814c834f052c18889e3034e107430589e8834f27bc18c8332829b055c4e740fd88b2278c210851101860c440a6837f058603f41bc8a30829b278c4d48207062211644708511018610744f488a515121494201814d0dca2ddc2c3827501fa102a0a6c8a51352081c21084590a22030c1768a7d036a05343ed8285074203f43b1409388b2030c2108092831f1444188845913c60c644ea818f066506460c880c9138505d61c089eb0b7e2142049c511053623841038093002604b4092812706de14542ec8587034e155c4ff81750b610c461fd831113c504fe09f89f4862327ac3a08310809f0324027441d93d610721f1c46d0cfd0ef64fa876d0faa23e458483bd07c619f43a789c4883b278c0038157139d05fe288815702fe247220cc5bf10a227aa1fbcb6f0252067a122c3f7094e010c122417d964a05f4531441782fa1722209c53d08e502d64f7853d00be244405a441190d627d2204c50f0a3d10161c3851487f32e241fbc8c5094d0f4e22784350e4107de4f781f714760bc21dbcabf00b90afe4f58269188630b45c180c516d20afa031c9f5135a018c60e875110ce29ca003c00713c50e160378073104d0da600386d080932bcc6b284db14c201221aec28d0ba10bce0108023003a164c0df42bf868a2c8a024cc5f102e0afc024844885bb0b0c421404f863a0654027421788a6232c6108c2d042e1152147c09702421e72127cb3503a109164f38511049d090606184210f39087e0948b9b16de03dc27c8217800e2fca0fcc58105e507c60fc81f0800f001c4f641cb93ce2f7c5348ab713d21c6c5f98c6d08aa126a032c06513d505e61208127024a072c5358b47048901964f9806502f227b400389e90f5e29fc3f083ff07ee1024202821700ea087c324829f16820a3c3f089e70b460e1210bc9ed000e27a43d78179080a10241fb83ff00ca27bc2e388f9042e279a147c57f12fe0da4484421f93da001c4f487af14fe01d42bf87e10cf6)) (q (ReplayFast.packedGroup 6 0x64618e819086d310844f1431b863627ca184c30903cd0d5e18c88d8868714344fa433f96e627d215ac2b501d90cf61b489e284fb09f419d433987da03b2194c64113e901960328328807300e44f142b393c62c4c4fa41b7884a02740db42a992aa0b1c0dd8ad50e7e21044a282a901a60aca19bca4314a61a6a19ac8810c6d0cce3eb89551281068641681a081ef2fcc4f48a6701ed0b5e16b844886330e3c56c431197ea27a40038b52861f2fd44f48007185a0fca16bc343002e0b5a16ac9f50ea219420bac17513e90b1e31d89f485870f644fa42bd880627d2136c26d13e90ab61d889f485570f2c4fa4009801227d2045c017011505060a089f4833b06744fa42a78c5227d2142cbcb13e904be00b812e85031db44fa4091812227d213ac92513e909ae35f89f484bf28bc4fa424f802e1eaa119ca6513e908be54a89f4845321f44fa421590e627d2109ca3713e9081e52589f4840330744fa41ff920e27d20fcc4ef13e907b614089f481ab005c06a41dd854e27d2046c08d13e9075632789f483a3005c39541c9802e1e920e1c0170ae1070630589f4837b2c244fa41bb960a27d20dac9b313e906ce4f889f4835f21944fa4179915627d20b4c6bd13e9058e31d89f482bf17844fa413b8bae27d209ac5db13e9046e4df89f481f7247c4fa40e7934a27d2072c9a313e9034e4e089f48167261c4fa40a58ea227d2044c86113e9021648989f48103269c4fa4073935e27d2038c92113e901b63a789f4809b1f5c4b485c71986279c1f7403f88522e645b48163018a001c616403b8b26294200bc9eb0b4600ec23a8abd0b7616dc0da89e30842083c00b87d7018600fc4f180c3013a10844f5803b122611d4143815705e603bc0de403f93ce171c4aa89e90a8205bc56d829709a6097c4fd806d0ccd00ee22d81b5002e2e8c4f487d713d600fc0da8017174627a44f5820f0fae246c01d403f95b602044a3403b800e279c4f188c30476132c4f182f115ba04ea00bc9eb007627bc4f1820f007e01d421c804d0b02005c1438157174a08ec2bc80890386099c22d84730cce14e437684a103ba2b8200bc9e3002e030c4f7843913ce01c42d1845b12aa00ec2c089e3041e333401f815f13de01d448887f101f501c62078420809b27bc038803b009901c600b89e3018610e448989e717ca103c210404d93c6083c457403f93de00fc4f48071010a015c03989e703da0a7c026408580e200fc4f4816f13de14f42d1803b041e278c22d8581199a0724042804c80e706d44f689550c761d2c4c881e30bc901c64f7803f13d2168c01d820f13c60a340b4854d0aba01c40b485bb0b6e0a3401d803f13d2083c4f789ed13c6015c03989ef0a7a083c3ae821303f22e940ea891103ba2d92039c9e708e2108404e8a2701c901c60b7853d00ba333401081c8807f00ec10789ef036a27b44f1878f007e1c3429f845b08e61604026828d00ba00ec4f789e308421f640e0809d029e0392026c1b513da1cf40488774807f27b458280e68077278c21089eb002e27b44f78747016600ec21c840f08b60c54187807313c601d443b804d002e27b44f780b3007610e4207835708b601cc51989e30f02279c2bc803f0a7214a419f87f10c46255c096851502f2250a01fc9ef146601d4187843908e600fc1bb85150672028c08d404d8e7a0a7c02683770cce0cf424b80a5122100ee4f780b300e600ec4f78071036a005c3db89e713c627b400389e90cb215e422d863b12ae1f7c5978b050e8e1d2c05980d3044e21944f988710702323c3d085bb059a2fdc28d8785026604d46374071836a27b400389e908b600045978b050e1a14fc3a3874b0166278c01f89ea807727b40da800713d22cbc5828071002e06d44f68747000e27a452b82f9165e2c14386853f0f6e279c3a580b313de278c18b8bd7081a27ac2d1803b0dfe0b0a01dc1af06ee00ec32e4071927e255c4f585a3036a27b400389e908b61d1c52b82f90f6e278c5978b050e1a14fc3a5828d016627bc0dd828d13ce27b44f187850cc201c401d822f036506ee1bb8527155606ec2a1830f123101ce00b85530ab2233a01fc9ef13da12e40b681bb06ee1e1401f807304d506ee4f6828d0a4e2aac43b81af851a27b42938aab0a86023c17640d3802e15442a688ce8167278c061403393c62e245e7401793da01940da89e3016602742c087e1002e0bdc10a81f90712279c5cb8907132219f4210826f0bea06bc0698acf05e2031c4b94017802e083c4f540178fc201940da89e3016602742c088af13ce2e5c603862908ea264448f89210a7e2a9c210826f04662f34069801713c6027436e858105da2acc019828f155a0bc43338495035e282c2ac81770985005e4f180170586172209dc9e70076191a08fc53f0e1902ce0e880b311ba27b433d81b50cfa0cdc22d8581127e047c2658928823f27b4059867b036a19f419b88dd0196278c28a893f08b6160448d892913ce24b41f283e910a227aa056c425015902ce05989ef00f627ca059c1bb00ca16044f1813b03fe1bfc15e89eb041e168c03a811f016504ee0dd84390fc2019402d89eb036a278c061845b0b020ab42d180750c46048409d86670a7e24a44a041ff88b606ec03289e313d601d40af811f075107560fc821305d9047e010858113d6168c08f41d180ca) (ReplayFast.packedGroup 6 0x2952024c05d13ce02d40428951127e237405a808500ba279c4a88d4706d2361c06589e30d4a27cc6ad83dd013a27ac621826917be29a461680c516d21c6c10b844d06b212444ef804913da024449787488093279c38d8bdf13c6085c1ee8269185a02144a886a51a1637a40c389ed01221d240408c6d16e2089415880490dea0ebc37b404993ce1c6c5ef89e3042e2dc44b387270e121cd40c58bad11fe30a415a8048816b07444f5408f85d6005a046ca53066e1b843fb405d93d6017422d857f0702083c06a89ea810f27b46118007160609245ee8b6e80d327b46148069188227ca034cdd71a8e0ad4034405d80ba278c04e8287113e055c21082dd10860b244f5867f13ca197c07780c280df03ec038806e80bb01744f18ad9010e15a44f64087813a0a1c44b89ea80df2a9c017405d93c60dfc1c1842100ba227c45082f313d6055c4f18287013a19fc4f2865f01dd01764f180c280af31b45b8403b92fa0b642d84039923622bc4f3402f93d600ec01789ef13c601bc3f0805d04de02941468607053e015c32f83bf050e279c01c838912aa03ec0ba85930645015e14389e7051a01d455a81ff180e25544f486010a7e1a1402b816f0909017602e89e702ae021c4f389eb13c600bc4f78075058a273a043c02f13de278c4f5805d13ce00ec32f81570fb2279444f867e80bb1f8401d89eb00de00bc48d8c0708ea14fc043805d147e1dcc3c3877f011a023c0de80b511fa27ca05ac44101122904106820b13c627bc4f980c301ca2d042a382f106ee199c0c6815502ce1b5c12889e9022602d44f4408f80ba27ac5208087065200ec4f18421013a164c118811b02aa1e7428a408d93d6021c3f0806f123601c44aa82c70652278c01789ef00ea0234210809d023625ca02ec0870fc201bc603853f123601c423a8955058e0ca401d89eb13c600bc4f7805d00ea0234210809d0b26046c0ed408d817227ca02ec9e300ba2edc2cb80970721021e194803b13d600bc4f782110b26278c210809d0fb22f3445a81da807727cc01d8007010e27a201dc03b08ea27ac03789e3172e279c0ab89ce807727cc4f5802f13de104c4f484730a7e104403789e30fc2301c0c68145150e279c4a9803a810f10440378c23067e177432482350fc206340a28783171d01ee4f7851502f6035a037c0fd13ce0ca401789ef13e6023403d89f3082203f44f3832913c608b422c87e1005e27bc2978313037a204422088f311f627ac55f829b00ea197c03785930fb2033454d8029025614541768acd010e26e203dc9eb01fa279c19489e3013a108401789ef00f601d43c78ab512e610041528b0c811b27ac3ec89e313d20c9445a8abf02de0274210859308221164297808d053e04f41c183030ca6083404788fd014e010433380ab93d2015c44c81d8811b135c3ba8211051a076a03dc02f13de2afc3ec80fd13ce0ca44f1809d0842164c32f8029116a01ec1df82310f3a055428a407b957e278c2c98a9b076e0bc41468ab5175e02aa037c9e30186084451f872501ca331c5a7837706161674453406b94d22adc62188cb018a290c4f58269089a27a438d8bf318da054422a88d71952101c614833900d30c140ef839e807b2dbc094815c807709d4643809d112e17743248791027e27ca017c9f30fd623e420889e311be23ac03d81eb13ce0ca4017803b013a08444f585930592132c5058177078e0f0401e822d08b20a6c5088d0c807b21041698332805f1fac47c841111be2d7421489e3011a04a45b7819f0e160d7c061807b1a8e1b84475832912aa30b401d80d303d6027452182111bae2f7c4f58c430b262a6c07982bf0dce09a40d685150922320c636828d05160a0c07587e9175a010c17086f1080e0c8c133865f007a226403a806900de00bc67a80ed040610ec21a86b500d6234c14a85090a4a152a046c7eb11f2104446f88e311d201ec47589e3001200ec0f5806d014a279c3568047133a184c04687bf059a2584505883b026a07ba0f5c03b13c609d2069c03b010a104411f80a500da1fac47c88df11d2238c43481eb046625844b280fd1402279c3bf86010402181a01dc9eb00f600ec19480d30fd6278c13788f90822237c04e811b0359090e1328230835b278c04e88eb0862145416484cb141606b40bb83c7024a090c1998b9705a714fc23a85b0848708b422c8364823710041528b7e81cb039408d87328077278c4f38593007631045c389ea8077055c3f580fd01a6278c13788f90822237c475809d11d200ec2c98007170e27aa01dc9e912d2226c0c68cc300e203ec12180c30b2625cc3ce82df0075034e3f588f90822237c0aa82d713ce27ac131835b05ca1d24399894d08ea046c06983b5158a28cc29f82270f260b4c40088471006338a172c32904de165c367823085af1fac07e8155099a27ac46189e912d22a3c66181f30bb10b16611833c852b0a5418281df07a908064f38201010a28844b08965047e0b12130c6eb13e506061308c308183278c0608180858323bc19541cb800e072a124c0070491022e16b808b05c9005e1a4801705810bf61ba801705f9047e297811e815b02b44f1436f86de278a0f5c1eb13e909c613882be8097001c02541a7834e278a0bec09d02fa27d20c3c18713e90a3e14789e2848309044f14389979e278a18ec5a315dd)))) (q (q (ReplayFast.packedGroup 6 0x1f5c3088d5b00d631b40438bf30f1e2dbc4f1812916ba299c62181e70572002c0ac8c4504a607046eb86e11a122b6409f8321058220146a38cf517fa0d1c4ba8adf063630945798d6500b229846b8828907360ff2040c1d113d501ae4f789eb010204bc4f3806b065102064f380070c1e27a2035c06b13de279c040800713d216fc2e3406b80d62f744f3406b93de279c00389e9057a01aa045c6b113d501ae4f189ed019627bc4f3800713d2183c6ad84211b0e27cc0948b6f18da2fcc5ef8a690e362a84385845504fe31143d686e11a1237a44b487d7038218444da8b5d1bae1cbc23a84f913d6310c2f8806b19521ac456f833b18520c6c579805914c2359413b82030596143c2c9849f0456026a035cd5b13ce001c4f48bf317be29a438d8aa100161c2c13f8c6d188a094c24d834a80d3351c6ad82b080b3204c62f81c10116375c02c405797be1152024c9eb18861aea007c8cb00ad003600689ef001e01744f389550fae1b8403489e9000e01244f1806b1ab6025463680d5084227ac1348593013a30b41878d091bae2f7c6a389ed008a246c1638d8708ea21b404686ad008e06ec03d408d96ba278c07980c3034e2dc42ba808c80f727b413787730c56053c52a406b98da003c00689ef00ba279c67a86e11bd217c44f680451b0e00346848069062217a43fb89eb13d2001c1348c2d061e01246eb805d17be351c2298a43188a2e4417e897516e2310c465406980ba279c00685c713dd003e22d81c913d5003602e89e7001a003c4f680458fc201bc48d400f801a1f8402e89e7123611d40e489ea801b0034022824f13d500364f18049008a1e6c67a800f062231b42f4830f13d2001c616805d17be114c5218c4510b6035405f84210a7a003404e8d871bae351c4f58c4304d205bc33f88cb1536356c5b883a5052e02ac2ba400f93c601143cd805d13ce33d46c38bdf14d2351c38d860f1a1631b42448b5d0e160d7c2f4800f000e2f745f98b6f043e33044f58c4316d209cc60a81290c2a1f9c3588068801f278c024804500ba279c06a80bf08420034007860f17be1224534870b18da30b419b89ed1a1625540b18593013a361c6eb8d4708722e743f889eb00d619fc52a829700be2a6c0f6807b022d003e06a814f05da03344f5400d93c60114006800f152d01164f6805d01aa02fc02480af001e0e0c4f383811142255418c8045001e22840a7800f13ce164c4f1809d024604843338a5102c206d44a189eb129a19fc52a814706b61d6c37b404593d610e44f1809d029e003c17c89e712aa0b1c2c984210cfe296452a816d008a308c04880a5036a011c5e681890eea32640198b890c06294429f81790d0a1c440fd404593c61d2c249873d13f601d40cb829f033229c42528044815f0e046ad89f30706035405f89e3013a10846c382ed015e33d463680d7019e337c013805d17be29a45b783450e160d7c2f480491bae279c4f189eb16d22b24622871b0c1e216c5ae8d0b043e07a2067c0af19ea31b402e8bdf14d2035405f838305da035c5b783450e160d7c2f4805b087227cc1c089e712aa0b1c17a80471222356c4f184211b0e01246eb8d470ba20a7c067811714ee048c4f58b69188a216c077830100461b540aa8371038e3304397849b074903be2c989e3013a01744f3817b0a2a0d4c4c285e7106620c409d40d780b610e41c0805d13ce255416382f5008e164c4f1809d08421d2c1468cdf0482009c05a81bb13d621041118a5502aa01ea05ac4d70da627ac14f8218815f31b402e8bdf14d2278c4f380d507060bb41c08955058e0bd4023809d084202fc01b8cdf015e1c2c0248593016a278c01b8cdf12aa0b1c17a80470d4a179c2e384750a7e27a443689eb0e9611cc1bd80c0816b342c1658a0b01ae278c04e89e708420e0c176803719be27cc1c08955058e0bd402385931ae60f2405a8955058e0bd402389e30d4a11d443689eb0aea1d2c03a40b593d61d2c05a40d786c217c46f48d5b1b0e375c6a380d70396278c04e89e7084200dc66f838112aa0b1c17a804713d630b41348b710e962f7c5ae80f281af035c4f3800717ba0acc4f48bf316de1fdc38d83e70699035e616808c815f0d143a58b6e811b023452180af072502d61e789e712aa01d434680b50cce05540e3836a81ab278c069c37f05b902fe4f180c2816b2bd41444081870215fc22d81c313d5012605a805d13ce0a9c4f182e901a6020402489e900ba279c05a89ed017227bc4a88085147a27ac3ef87e513c62b640b580bf051a0a5c52e874b00ea0dec02f82f1037224bc37b40bf81a601744f380b513da02e404089ef009227a44a88085147a27ac4f180d5016a27b4042805d13ce02e4117804913d227ac0b78007010227bc4a88a3d017e278c04e847f08dd035614b8a5d0e960f6c03a837b1442017c0dc82f081a701744f380b513da02e404089ef009227a44a88085147a27ac4f18421017e02744f9874902fa08bc0b782d901fe061205fc9ed00ba02d42cb808513ce02e43a489f281730a9c03680a51711020605a805d04d6279a024c0b5010a01744f389510d4a01744f380b500920214040828d0e4a05044f680a5017d020602e80b5009227ac4f789e313ce02741b4808512a227b41538207058e078c02384d70e4a1c0c061843907b60d5c221889102b6) (q (ReplayFast.packedGroup 6 0x64001847508e600ac00d803c800700344f98ae3107a375c0128d5b02de0d8429e8007185a278c42b802700321a745f187b903620b6416d8105002e000c4f9800713c60324063867f1142333401e400380060bdc338809d00f5000e29e804b0a7a29ec1ae8003052d012e13788630005005e6218269061e2a345fa8d0b0be237a46c38b6f0c7a0b9c6368bdf188a0cdc0248ca11952235c61480168057199c17881550291000e006869d0f72278c16189eb02de06c416c800717c6006408e80a70096278c00682c313d627cc0128be305fe215c003801905b20b6c001801b02aa1334666806b06d5000e16c822713e60bfc00c800d01e20bc4220855f000600ac09d404b80960bc432f815504620272035c67f038a00dc576404b80362c54056403d803200944f7853d13d611cc346402593c6215c135802510821b8423a803d00d633d4025886d0b25012e00c89e319ea1094333804b05e2108c28c851d065e022c26089eb0b4e1674535897a80d72de43fb806b10da164a012c9e3004a10940d3406b80d600f600c86670096011401e8065010e0bc41808165097e34240068ae303ba0ccc4aa896512c22b2c50788bd117202a2046c841001a075457181bb0d5a267402382290caa0cd4399408b82de27aa043cd09082627aa035c03d003201943078bf5013e356c0038c2d17be01bc0688dd70be237a40138d8700d6022c030406f94d203145b4406b98da3112025c0650a7e0cca022c7b91112130201ec00713c6055c4f589ce804f01ac01789e3004e0244043809c806700344f98d5b0dd60d32013c9e700d6011200cc9eb03a2003404689e9003200bc03780910d3a27ac3dc80a302de099414b8254803300644d489e7004e00f46168bdf16de0d14636804913522f7c534801916de0d1438589e7004e00f4616803318da09345218c45011a27a46ad8d8717ea3284684826b1bae0f3c0108ca906962b7c05b8af311fe0cec5ae804a811b26a44f385c7004d00f6003860f13d100ce4f58019004e00944f189a913ce0dec2e389e8804f26a44f3804513522f7c00c8b6f068a29a46368a1b0e1604dc4f78b5d00ee31144ef800d13ce00944f189eb16820a7c1bd89e906861c6c5f9803d1a1632a40d2827d18520a740ce8d87004e0f3c6ad88fe804f2bcc37980b71bae02e441e40258186278a00cc9f30032278c4d489e7013610840068ae30012240c4aa833303ba1f5c356884103aa25840ff81bb008e1f3c10a826f01ca00942a48885110e177c3cb808d10490096571874b01ca2d3a00cc9a913ce026c4f18bdd13d609942c98029012e008400c89ef0fb20094108806d014a02445db88f70eea0a7c27d80a105da0bd44ce8032804b00344d489e713d627cc57189e3116a108404b874b051a23dc66f8a5504ba19fc0ad8027004a255405a82a90de9026e0e889ea811325540d087a8810f0034037808915f200344f1806f01122f8c04389ea812b0034571800718462be432189e9088e2672030cca900c1023602180e2811731b46168048810f055c1438b1d02e5020604b824280fb0a1c0ab823c80d707444f5406593ce001c4f18287013a225c4f5406192ea005a02ecc6d000e079201acd6503c1004e606831a8017001c4f489ef00162e8c22c89ef0fae27b400389e9010225a4005894912a62e8c4f581c100d607cc61185dd13c60194210803513e607e4098874906de039c00985df0d420252005c00717e602044f68087001605646368c4504a6310c4f589ef13d20704035896903e6375c3eb80651b0e00d461186e113c6342423a807101f62d7452b8b6f0252030c0f389f31ab60ae4654808b15be017404089ed1846278c032800713d227cc03089e3006a019400389e9010201c44f980c308ea27ac4f7842100d62b8c56c815f055a003465a81fd09ee0a6c1bc87670c31018611a89ef03f2030c23a89eb0bba1f5c2ef878312a6166c39285f30536023202ec221121a0bbc03082f7012a017405b86eb15e601f447f40959352030c210829b032202541bf84e916ce0e8409187da812b030c21088f1196a20dc1bc8baa80cb02044f6809500de019204ac06b01fa0032045c2a3056e1bac607407d981a27e44ba403593de001c4f489690fae01f44f7800713d202044f681c100d625a40f98c2313c600d439e8c4d051a10845ba8593140901f627e8cc2806b278c061800717e60204043800b13da27a40ac8c6d188a094c4f1878f02522dbc621879113de01ac4b481c10be2308c2ee8dd70fae1b846848b5d03ce0ae4654807d13da01ac01a89f309ea001c4f489ed13d61e444f7806b12d202040f98c230bba278c21085b90b7a26a40458847108a05a43a48071011a1dcc643878316ea04fc3338ad902be16c40fe82270c31022e00389e913da1e3c03589a913c610844f589ef010207043eb8969121a01840c8808b088207f4311838306fe0f42045c9ef000e27a44b487d7121a01844f1842113da1e3c4f5806b0bda089c50885b109c2019c1bc407d80ba183c44d82c117c201bc6f48d8713e601f42ef890d0e0230246ad808b1852005a046c08113da308c4f9800713d217744f788450f22211c0b48749126e278c2108d8700d607042f8896903e61dac046899506f2055c2ec408d810227b461189f3000e27a42ee89ef108a1e4442381691bd2) (ReplayFast.packedGroup 6 0x3e4f589e30842030c178842f198e279c14f80f0800f008c4f5800f000e0a7c0068171025e28cc3dc80eb13d6278c21c87d9016219fc128802a8047278c4f5816300ea0064007800d02e2164c55689571ab627cc33384e31bae37a45b78b8316ba0fdc385835f02520bc406881bf05b2104c4f38bdf007627a45f98cc100ee33d438d85c5182a1f4442d8c431a160d44030400f801a04bc23a8c75029a279c00780a500da157a007c01113d6278c21c80c3003200340b8845f001e04bc63a815300b6188c0938125009a2dbc5c18b5d07ee1c2c1af89f3173205345ef82bf09221fa40668a9707460e746ad8b111222279c23a80750cce138c6f4802302260a3414580790dda00cc4f5816313ce164c6eb8155017a12744ab84eb12fa1a1468587fd0fea0182019c84101e9003e4f189eb003201d4006817109c604bc5b78b8316ba0fdc385835f001e31d46168c43173209a4465844d0922013402e400f93c627ac00c8075001a05c4271812f16de2e0c5ae83f70e160d7c0078ba714661ee407589f3185a290c62188cb089a12445ea803280bb00cc4f9404d93d6278c5ae83f7001a04bc63a8c2d1886232c1348c6d16e1003e4f189eb02c6006403a800d02e2199c6eb8b6f17062d741fb812905e2098416c841317e602846218b990612003c0a28c6d188a356c01d8cf510b60ae409c403b8022278c17f82fb1765003e4f589e316ba2dbc0948c4301420c241fb8b83173230b40078269040a113401d8c6d175900ee4f189eb16de2e0c5ae83f70e160d7c5cc84910fd2006403a800d02e2138c6eb8de905c205da003c9e313d6013400c8075001a05c4333835d000e1f642c9809d048204940938023155a255c02e8317062a1fc401d867f168501764f1801113d601d45568439018618d430f839d0746073406d82f108e60564376402393d6278c21080c3013a09744f980cd001a1f64097843908ea117c4508c7501fa2444315805b113e037431289e70046047c04480f4800f27ac4f18c6d003201d4006817109c62dbc5ae83f7025227cc02e89e313d627cc00c8075001a05c42718b6f17062d741fb870b000e30b45218a53188a0124019405d93d2023c0a280f113ce2f84138805d0065023e4f98b830e162d7461680f71486294c6228032809b00444f189eb01220574108843901861dd40268c6d13c627ac054826916ba0fdc5b78b831732310c61688cb089a1c2c1af849100921fa4108801900ea00340b884e31bae030c094808f0606017c032853d13d6278c21c80c31536289c48885c701e9023e4f189eb02c6356c4f980a904d2310c61682111bd200645f981ab175a0b8408a8a9b13ce2f7c068871b011d01364f4830300ca14f4210809d144e1b7448882390dd100ce0b18d5b001a1bac6eb8de90fd200cc09c807f19ea342c026802513d105de0b18407006505d60a589ea82e71f8c4f54171825e031c052806d021905ae58f89ea82d327ac08f847280fb27ac4f189e7013a08240b8867f04ca01f20a6c9e3029a27aa0b2c9e3002227ac21083410829058e6c38011802227b20b0c25900c1057e4f1842d013a00342c9850f02f60cc20aec28d0c0d04d64b4813482b727ac0b383e3167902064f18157050e08ec040821117c503764f18593013a1adc4b980dd05e105662ce84de82a71f6406682ec8267279c38d8c2d18da015c46b40dd8cbe0372017c9e3050607d40998180804f086c10e849e8023278c0178011004d05460a7846512b1052618f82e1080e077a051cc0d0145000e03d8002804b01ec012403380f600ca04ac07b0129051e03d82d481cb01ec072402f80f600ba0a2c07b0565050603d81d480e301ec03840fb80f603ea02cc07b00b104fe03d81c0827b01ec0c7406380f6018a09dc07b107904e603d83a4826f01ec136413580f60aaa098c07b05c5002603d8008825f01ec0ce412b80f6054a090c07b1881046e03d8280812301ec048411780f62f7208ac07b04e9044e03d825e822301ec117410d80f6084a082c07b03d903fe03d816a81fb01ec3a440f380f61732078c07b068503be03d81dc817701ec05d40eb80f60c9a073c07b10f5038e03d8ae481af01ec57840d580f606ea067c07b15b1032e03d81b2819301ec0d740c780f620f205fc07b0bfd02e603d8162816f01ec09d404780f6011a05ac07b133902ce03d80b2814b01ec05240af80f62b8a042c07b010902b603d8af680e701ec03940ab80f61cca036c07b00d902a603d8c22806b1ec401a409b81360eca051c29d00d1003e61689eb188609a400740a18e32278a04dcbc9095100d613d8034802734244f78cf50dc225d40094097954a197a045cbf508aa18f45ef405d98860172043c4c30aca060c1aa407b83a227aa010c43918090076010801d0536030c21c806b80b60cb4269862280970f4c20d844e8087010c075403d88c6256409c81ce8057016c08a401782220432001c9eb05fe14f40038019001a278c0b789f315c6000c00b869d17c61ee40d882d905b600ac22f8a5f116a00f429e816f001a005c34e87b903620b6c4f1802b08be22d4001842500ea1e3c1ae8973013900f6178865f02aa333403586d68057003400b89f315c62f8c41e886d0079005e00689f315c620f40b7853d003211d4239802b003600f2001c00d13e62b8c41e816f0a7a))) (q (q (ReplayFast.packedGroup 6 0x164c6668ac105da008e001801d002e002c00c801513c6058c6a38c6d001e27a40a6802700922fcc1f98b69188a04cc614814918860d8c129807f00d22bcc26d8d5b01da359402b8593001a27cc011809d084237a42f88459005600dc1658cdf02be01640218a6103461c8c4e44029800600740058019002a005c0b189eb13c6310c1b1800f17e60fcc5b48c6d188a094c4f4809d084200346a3822d0b26053466684650052053c013813300ae09940248c29029203446548af30146136c6f4829b0be200ac183850f05960dcc5d4809a8057000c00e81630032005400789e91ab6310c018400f8032002c636800f00920534013c9e717be1222007c0170006006400e89eb02c6278c0068de918860d8c636803f188a094c6a3807f00d232a4011809d0842009c0158dd7045a0c942f8845915be00cc00589e3002e0054001801d02c6006401587d7029a2f7c6218363001a31b401f8c4504a6351c03f80691bae2b7c2f88065004e37a46ad89f30e3600e402781d70c2201c407d8289001e330447f88d715e60c346148030807327ac0068007048e0332019c033060e1ae428782cb16fa16f4518812d15d500ce00b8003003a00640b1800b17ea05345ef8d5b188633d4009897515e61fb4095893308aa00b2018c02d00b100ae00a813f13d600343de89eb001a001c12380cc804f00340ca89e30022008c00681930a0a140c406402393c6030a010c019170603145218c6d1889007e00a80030f7e1f4c4c0401d84d227aa00ccc2d0017000c00540178006342200ac9ef0005003e4f189ed14ae029400b400781a6278a001c9ed000500160528278800727cc003801f13e6003c011800f003a01944f98003000e001400a85e710821ab43eb8829016604dc1d3401580f60232002c9eb000e27cc007809504d230b46218363003a000c67a8065003202bc68580150042092c0a38c5d000a00fc3e887f713d6058c00789f3003a000c0328955017233d42f88dd7000e02546168de91ab631b452b8c4517ea022c04f8160804327ac4f18015003a003c00389f3012a14f4032805f003202bc21c80c300422f8c5f2834f070e009c003874b051a0e12013c2f102aa1d2c04e846e803f003400f89e3002227ac1898421173e140c061802700a2020c0a94027802227ac4f1831308422e7c27e850304b60dfc2c9807d022e053427680c312aa2ab4566828f00720e5c013401f8022278c12d837f0706048400f801113c627ac12d837f070604d408c401f8076084401589e712a200444f589e3062610845cf84f50a0613f412d837f0706030c00381190f1e00e4018801113c60c4c2108b9f09fa007a018c031024600ca018c01113c6096c067837f070600c4178815d0d1e1a2c4f5843902ce206c4ed8041095e1a0a01dc01113c627ac04e831308422e7c27e85b904b6030c58b837f0706001c08881190f1e0d743ce89730d6e0eaa019c03313f500e64f189eb01862b341cc8098806710e402a836c8063278c4f5809d0842030c120897301f20404070402b93c605d42154023815e031c03680a5021900864aa80b9000e035403881090d2e135a00ac9eb001e27cc00e800300ca255405c853d02de00640578439000e029403680470abe2e24084860108ea02cc34c8693119a104c3a98041044e13340fb400393d60a5c01280030422005200ec00713e6003c04a89e90f1e00741ae802100460354369402382d2278c4f580c308420372010c9e313d6001c4f9800f012a27a43c7801d06ba10e4061847508be1c345d1853f00422f94210815301ba016c1c34021800e27cc04a89e7029900764f1800713e6003c04a8211014a01b45c4803913e6025403680a513d203ec1fc89e70299003e00889e301860c4c00784390c3d003e4f18421002227ac4f184ed0a06003c22c817313e602bc21c80c3000e2e8400e8b571466165c3dc80ab063a035c052893b01f6091200ec01113d6278c21c80c317422afc2818083013a054c1ce8acd0181005e5c48244801f27cc4f18007062602bc06380a500da05cc22c80e30f72084459e852f0872030c09f8b89001e005c11382d9019214540d484a6802f005c3ee8086801f278c2104007800e1164003800f004600444f589e3018610e4003801f012e003c189861f04b60dfc066801d0f72044410880a5004200ac00889eb13c610e406183130c3e096c06782f500b602fc311823701b2140c018402b85da140c4ed402193d6278c003801f0186008402d801113c627ac03a80070186003c12d837f019a0bb40a589e7003a044410882f1159a0e644a88098804727ac4f180c30872007c04b84210536164c06e80290506054c02d801d0c4600842ce8127059e2d5a00fc01113d6278c21c80c30626187c2dc809d05360b642c584d300960a0c120401d802227ac4f1843901860c4c30f85b904b60dfc066852f003a278c4f5829b0872030c03a801f00d6056a00ec01d05da19fc0b68abb012e095a00ec9eb13c6030c02d801d0041003e00889e313d6001c21c80c30626187c2dc825b019e27cc1bf80cd053601d4054802300e6044400789e313d614bc00e836700f6313a007c00f003e056c09e8562804700444f189eb0152001c12d837f019e10e403a8593157e008c00789e714660d6c3c087b90df21d6c055402393c627ac143809302fe) (ReplayFast.packedGroup 5 0x214073400393c627ac007800d0a6205bc004822d00220a6c0098015000e00044f6800513c627ac4f980110536003414b80af0236003c298816f0012116411680e71256257402380ab0f72011445f829904aa132400183cc8027098c13382650cbe145448581f10005004600a89ed000e00044f9811b13ce02bc35680470275003e000800713e602bc4f3813b0002001c4f6801500da25a4031400d802a000409f89e8801327ac0028007000227cc2658459015e002414887b9010a03ca004c015000204fc4f44005800202b4003400193e60002001c9e313d6030c017805300ce27fa000c003001600640b18017002a05345ef8a69018a0d7c6368dd7000237a42f8800513da00540008025001600540a689e70002183c4f4400599ea1b842f4806f0fee31146ad80608007002c00c814d18da009c024400193c6004400389eb00020b2c2878151060e030c066822d0b260274210829b178e134c2638aeb036e074c01e82a11182110421a82270962050c05b88d3168a029c14940018032002c00b8003000e05345ef800116de00846548d5b002633d44ba86eb18da29a4062835f06fa1fa41a5801702c6005457986e11bae2b7c6ad8de90be21fb40958933006a002c00c814d13ce2f7c63680050e36330446b400593c600444f58459018603342c9842113d21ef4192829702de13a4176883702ca2e8443784ed0b5a050c083811c8003001c00a89eb015e240c004800113c6002c00a89ed029a279c35680c30f1e0012000c9e9064a00444f189eb13d214c40b787bd08b20a5c06680c3106e000427486e905da1a54085886f008212bc08e400193c627ac00580cd106e030c21084590f7a13a417682bb0002032c14680dc801327ac00889e3019a030c04e8421060e054400489e3002a0b2c287830701860274210830d006e27a466f8331020a212c00f40098dd20bb40878103000200240748104801300444f189eb13d21c5c0db850f05962f1c26384c9060e08b41f586e90336140c449400593da00144f6800713c6005407780af001202d44aa8141008e032c07f835d01ca1dfc44183db055d001e4f5800f003600ac4f3800d019a00a41058837000e008c33f400f802a003c4f4802b13ce00c400e802d08ea075a016c9eb0052001c33f85930056279c00680cd041620dc28782cb01be008a00ec0170016007400c801502c6000c0188dd71a8e31b400789e90056009c0248bf307e62da4622813318520524621836304a601fc0348af309b6015c6ad89f3040600b43d981310fae12cc308828880630054007813f13d100ae005814c805327ac4f1800b001a03340148837000e)) (q (ReplayFast.packedGroup 2 0x2bc004800d00060a1c0ab8511105e230c17880850101000e4f58015000e00144f68001001627cc08d89e7001a14c40b78459015e000c146800f0d5a011c05d80ab0caa19c43dc804505a211fc246816a801f278c00389eb000a00044f980af001e0034298816f001208b414b829b0022278c4f580128023) (ReplayFast.packedGroup 0 0xc000801500f60a12001c9eb001600044f1800713e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840000020000040040010000000000000a0086000000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840000020000040040010000000000000a0086000000420000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840000020000040040010000000000000a0086000000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 85, 86, 91, 101, 103, 156, 170, 182, 205, 230, 235, 250] 0x4000840000020000040040010000000000000a0086000000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
