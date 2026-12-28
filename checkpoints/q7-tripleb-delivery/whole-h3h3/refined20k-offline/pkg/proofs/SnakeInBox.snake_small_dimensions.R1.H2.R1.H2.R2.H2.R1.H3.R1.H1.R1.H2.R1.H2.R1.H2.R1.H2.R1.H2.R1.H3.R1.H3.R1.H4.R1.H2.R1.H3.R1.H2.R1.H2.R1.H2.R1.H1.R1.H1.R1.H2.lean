import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc214426811) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d42a835) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1d432845) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822f45689d)) (.fork (leaf 0xf21642b855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2744888d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235462855)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b45582b) (leaf 0x17aeee5da)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc5a899)) (.fork (leaf 0x1aa1d42a815) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21a433849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x620bc1682b)) (.fork (leaf 0x1c62cc51883) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842f85d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021c437869) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x17e2bc5588f) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xba1642a845) (leaf 0x120810))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be33c6388f)) (.fork (leaf 0xee19c31827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x18e31461883)) (.fork (leaf 0xc21742a84d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16228448889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646b859)) (.fork (leaf 0x10a16d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1da2b45282d) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1ae15c29847) (leaf 0x124818))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x2023c4768e9)) (.fork (leaf 0x112a23) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61bc3686b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c31823) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c460881)) (.fork (leaf 0x1b22644b889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb8d6a236)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e62dc59833)) (.fork (leaf 0xe615c29813) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d2394718a5)) (.fork (leaf 0xee1cc33857) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1de37c688cf)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x15222414809)) (.fork (leaf 0x13a2544681d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21642b819) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1da1b435865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f22e45b899)) (.fork (leaf 0xb215c29817) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da394668ad)) (.fork (leaf 0x20220438841) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c234466851)) (.fork (leaf 0xe21a432849) (leaf 0x131832))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b234464889)) (.fork (leaf 0xce19431843) (leaf 0x12a824))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1aa1642a815) (leaf 0x121892))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e821) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16626c49883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1111d9)) (.fork (leaf 0xde1ac3382f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1a233c668cb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12589a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac2582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba344668c5)) (.fork (leaf 0xea1b434865) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x6704e)) (.fork (leaf 0x1762744d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbdd742e6)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1762dc59893)) (.fork (leaf 0x1a615c2a853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d42a835) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c6588f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744d895) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc21642b819) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744680d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc5588b) (leaf 0x17def45e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822e45b899)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433829) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d232463889)) (.fork (leaf 0x10218428821) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c434831) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xb215422815) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a839) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be33c4784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x10ca17) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844e891) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742a81d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x12e25449883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3382f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1f62ec5583b)) (.fork (leaf 0xee15c23817) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15226444809) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce12423843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722a453889) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac31843) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x87)) (.fork (leaf 0x1722844c889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbbd702de)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1aa1742a853) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc33857) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1a433827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b21842c855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16224447889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21b42682d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1111b9)) (.fork (leaf 0x1ae1642b817) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1da3345686d)) (.fork (leaf 0x18622c41803) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21e434865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca13424845) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b452825) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e334658c3)) (.fork (leaf 0xd619431823) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023fc78881)) (.fork (leaf 0x117197) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61ec39833) (leaf 0x11c631460))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb6d66234)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 27 1 2 (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa1d42e855) (leaf 0xced96242))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021f43d85d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a433865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x15a29416825)) (.fork (leaf 0x16629451883) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2644a893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d89b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x17e2c45782f) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63cc71873)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd219c32863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x179eec2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3446684d)) (.fork (leaf 0xd219422825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21d432855) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbfd782ee)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e62d459893)) (.fork (leaf 0xe615c2a853) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d432855) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca19422825) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e89b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b21642b855) (leaf 0x12681c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea35462855)) (.fork (leaf 0xe21b435865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e440879)) (.fork (leaf 0x1762b45588b) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722dc5a839)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239464869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c234467891)) (.fork (leaf 0x1d21c434867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xda1ac1682b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842e821) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2744c895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c436851) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb1d5c2b6)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1aa1742c855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea394628a5)) (.fork (leaf 0x1021e43b839) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1bc33827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e899) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c631461883)) (.fork (leaf 0xc21742681d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3584f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10c14b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023c4748d1)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3184b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee19c2b847)) (.fork (leaf 0x15229c52889) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619c31843) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x85)) (.fork (leaf 0x1722644a889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb9d6c236)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e62ec59893)) (.fork (leaf 0xea1742a853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc39867) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1be3446784f)) (.fork (leaf 0xee1bc34867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2744681d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1b21642b819) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12223c46889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc4c897)) (.fork (leaf 0x1da2b45582d) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ae17c2c857) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3945686d)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e234466851)) (.fork (leaf 0xf21a432849) (leaf 0x105603262))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d236464889)) (.fork (leaf 0xe61ac32863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61d439833) (leaf 0x11be3045e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb5d64234)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1aa1742a845) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7a0d416825)) (.fork (leaf 0x1121a1) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19a31461845)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1be36c678cb)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635c698c3)) (.fork (leaf 0xd618c2582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1b23542c855)) (.fork (leaf 0x1d22c454889) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a23346284d)) (.fork (leaf 0xda1a432825) (leaf 0x12c828))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x72064)) (.fork (leaf 0x1762744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11d88a)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62dc598a3)) (.fork (leaf 0xe615429813) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf21dc33857) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c6388f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12222408809)) (.fork (leaf 0x17a2744d81d) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf21642b849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2444788b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xda1ac3284d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2c4568ab) (leaf 0x17e6f55e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x123816))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233464851)) (.fork (leaf 0x1d21a433849) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232462889)) (.fork (leaf 0xd619c32863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x10f195) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x11a804)) (leaf 0x1de2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0xea1642a815) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227448821) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1742681d) (leaf 0x128820))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16625449883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da394668c5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1922a444809) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a452889) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3346584d)) (.fork (leaf 0xca18c22825) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5602c)) (.fork (leaf 0x1b22e44c889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbcd722e2)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea2d452835)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be33c6588f)) (.fork (leaf 0xd219c23827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x202304588a1)) (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d479875)) (.fork (leaf 0x16224446889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b859)) (.fork (leaf 0xda1942682d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da394568a5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ae17c2b853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x18624c41803) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a432829) (leaf 0x106605408))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19426845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19e3346588b)) (.fork (leaf 0xe61ac33863) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023f478881)) (.fork (leaf 0x1422644b889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61cc29833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb7d68236)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1aa1d42a845) (leaf 0x122814))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021f43a86d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c66891)) (.fork (leaf 0xd219c32829) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde19c17827)) (.fork (leaf 0x1662ac51883) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2744a893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1622bc4782f) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21642b855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e638c698b3)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c69853)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc568ab) (leaf 0x17a6ed5d8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21d42a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc0d7a2f2)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e62d4598a3)) (.fork (leaf 0xae15429843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1942a835) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1d432825) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422744d895) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2d45689d)) (.fork (leaf 0xb215c2a819) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c440871)) (.fork (leaf 0x1762b4558a3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23a472869)) (.fork (leaf 0x1021fc3d877) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a433829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842e851) (leaf 0x129822))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6589b)) (.fork (leaf 0x1021c436869) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb155b2b4)) (leaf 0x1de2fc578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xea1742c855) (leaf 0x120890))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da39452865)) (.fork (leaf 0x1021e43b875) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xce18c23827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xea1541a815)) (.fork (leaf 0x1822844e899) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a631461883)) (.fork (leaf 0xc21742a81d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1a228448889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc35867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2b44682d) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee15c29817) (leaf 0x124898))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023c4768d1)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1b43584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x109145) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc53827) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5)) (.fork (leaf 0x1422644a889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb956b236)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e62ec598a3)) (.fork (leaf 0xba15429845) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239471865)) (.fork (leaf 0xee1cc33837) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1be3446788f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x19222424809)) (.fork (leaf 0x17a2744a81d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1b21e42c857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722dc4c839)) (.fork (leaf 0xee17c2c857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3946686d)) (.fork (leaf 0x20220430841) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e234466891)) (.fork (leaf 0x1d21c434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2a452825) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d234464889)) (.fork (leaf 0xce19431823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea1742a845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61cc3583b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1422741081d)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xc217c2781f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1a626c49883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1622bc558a7) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15626c45883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c69853)) (.fork (leaf 0xf61ac3184b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722c454889) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da344668c5)) (.fork (leaf 0xda1a432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x6d05a)) (.fork (leaf 0x1b62744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1cc32835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11d80a)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xe615429843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e639471863)) (.fork (leaf 0xf21dc39867) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be344678c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x18620c21803)) (.fork (leaf 0x13a26c4681d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b21842c857) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44680d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b435865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762bc5582b) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822e45b839)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc2f83f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21e434867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c428831) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1aa1642a845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e42c839) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a632c61883)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13625449883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ae15c23817) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0xf61bc35863) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d22a453889) (leaf 0x1766e52a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19a32c6284d)) (.fork (leaf 0xe61ac31823) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x4e01c)) (.fork (leaf 0x1b22844c889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbc5712e0)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea2d452895)) (.fork (leaf 0x1aa15429845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de37c678cb)) (.fork (leaf 0xee1a433827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023045c8a1)) (.fork (leaf 0xf21642a849) (leaf 0x12789e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a224447889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43282d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2c45688d) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xbe15c29847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e23bc678af)) (.fork (leaf 0x14624c41803) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x106605262))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1c61ac32863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc60881)) (.fork (leaf 0x13225c4a889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11b806)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea15422815) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43d83d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e2344678cd)) (.fork (leaf 0xd219c32849) (leaf 0x130830))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1941a825)) (.fork (leaf 0x1c629451883) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c698cb)) (.fork (leaf 0xde19c2782f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1de2c45788f) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f63cc59873)) (.fork (leaf 0x19a2744688b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x133836))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1a432825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d81b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1181df)) (.fork (leaf 0xf21d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc05792f0)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762dc598a3)) (.fork (leaf 0xae15429813) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432835) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12620c09803)) (.fork (leaf 0x1422744d81d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21642b849) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744680d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a433849) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19231c62889)) (.fork (leaf 0x1021842c851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb255d2b8)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee2e45b837)) (.fork (leaf 0xea1642a845) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43a859) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de37c6784f)) (.fork (leaf 0xee19c23827) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19631c61883)) (.fork (leaf 0xba1542681d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ae15c29817) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469853)) (.fork (leaf 0xf61b43584b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xae12423843) (leaf 0xa213c2684b)) (.fork (leaf 0x1622a453889) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe619c31823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7)) (.fork (leaf 0x1b22644a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba56d236)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16a2cc52835)) (.fork (leaf 0xba15429815) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ca38c628a5)) (.fork (leaf 0xee1cc2b837) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1a433847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x118a2f)) (.fork (leaf 0xc21642a849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1ae1642b847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14622c41803) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233448851)) (.fork (leaf 0xf21a432829) (leaf 0x105e04262))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd619431843) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x110197) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xea1742a815) (leaf 0xce595242))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021f43d875) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda19416825)) (.fork (leaf 0x14e29451883) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x13a2644a893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6989b)) (.fork (leaf 0xde1ac2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63cc718b3)) (.fork (leaf 0x19a2444688b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e635c69893)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b434865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x79072)) (.fork (leaf 0x1b62744d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6785f)) (.fork (leaf 0x1ea1d439835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbf57723a)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62dc59893)) (.fork (leaf 0xe615c29843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d2394718c5)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c6384f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1322240c809)) (.fork (leaf 0x1422744a81d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1b21642b849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac3282d) (leaf 0x134838))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2b4558a5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1722dc54839)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x123896))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2022043f861) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a433829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xe619c32863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16e2644b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb4561234)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1aa1d42c855) (leaf 0x121812))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13625c49883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xde1ac3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1be35c678c7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61bc3582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb215c2a853)) (.fork (leaf 0x1722a452889) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19431845) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x5702e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbd5732e4)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1aa15429815) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239462865)) (.fork (leaf 0xee19c2b837) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1bc33863) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xba1540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21e42c855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c64859)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2c45682d) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xae14c23817) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de33c5786f)) (.fork (leaf 0x18628c41803) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469893)) (.fork (leaf 0xde1b435863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c31843) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e478881)) (.fork (leaf 0x1722644b889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb8569236)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1aa15422815) (leaf 0x122894))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23a472869)) (.fork (leaf 0x1021f43685d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21a433865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc611421803) (leaf 0xee19c1b827)) (.fork (leaf 0x1c62ac51883) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x10aa13) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744a893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xb215c2a849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2744888d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1aa34c62855)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2b45588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca1b432845) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc157b2f4)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb343164411863a0baa207caf105260f2c4618932876f0e641db440d956a20c2205c29910061d243a14405954a2a12200c23505d50fae241847f05090f961008aee87a721fc4428b02879f2bdc5458bbd150d0f3605082f701f50f2e49e893705250eee341893d12010ee64cb899905250ede1cb8280876704a40958284875f24c457843ad894e025c07b43ab87ca0fac14243a99f623f0219cc3391bf10e9e19c8df6874b0ce46fa43a3867237ca1cdc3391be10b6e16d8d00871b0b6c67f438b85b633f21c4c2db19f50e1e16d8cf885e70bcc679438585e633ba1c1c2f319d90e061798cea86ff0bcc6744305860a333a1bec30519990dee1828cca86c70c146644361860a331a1afc00b197d0d761988c6a86b70cc463443598662319a1aac33118c90d4e0cf8c4486570cac61a434f865630ca196c32d184d0cce1968c2485f3305c19982f918110d261998c04868f2bcc4e38bb513950d1625b811a86870e4c2c0434195e625bc4f889c4867f2bbc3ec8b910fad0cf657885af06ee0f5a19dc2970d82259435a43399bda00046f7432f929e254c581432983fa2bba016c11b005a0482189c40308fe0d9c23b40a3987a028c61f430599860a6466242f399ca339c0c5c76303162bba16eccd11672334a0d9cd031a0a06ca16dccf5057e33da16bccaf195a2ccc643400b8016326c655400b86720b741988c6d0616317c1978c4b065630ec19482db05e60c1418982d700163efc7de8bca8017002c5ec42d785ae2f9a189c31317e10c161828bfe85e70bcc60742db85b6307a194c32918590b76198830b033e0cac1968c81190631bc6388c6b18b631746268c47186a309c19d82f905ba301c6048c0317ee06fc5fa433b982e043c608433986620c2c0cf8c971932321c19a8c7d18d631746228c3d164230fa19acc8718de2cbc638433386662fcc14a8bf486670b745fb433198c20af4631430b833e0cbc624419f86620ccc18582f905ba306460d8c13180e30246018bf7033e2fd2199c32d18510cc61958c36865f0cbc196832918550cbe1958c38865b30840018c22865730bc14b8c3086530b6c1858c1c85b70bcc16d8c0c85e70c141798bfc860b0c4c1828bee86270c4c1948fbd1f762f22194c00b17ad0c4e16b8be486170b6c17c8c0a85b70bcc16d8bfa85e70c141798bec860b0c141858fbb1f722f1a185c00b17a90c1616b8be285f30b6c16e8bf885b70bcc16d8bea85e70bcc17c8fb91f6e2f1217cc00b17a50bce16b8be085bb0b6c5f482dd05e63ed47d98bc085e7002c5e742dd85ae2f7216dc2db05ba3edc7da8bc285bb002c5e842db97be0b5e5738bda80172b8c5e6400980122e2400542d180122e1c00542cd80122e1400542c580122e0c00542c180122ddc005400780122d640054005800a2c4c00342bf800a2c4400342bd800a2c3c0034003800a2c34003400180022c2c001429980022c24001429780022c1c001429580022c14001429395d22b9457f428595ce2b8c57e428395ca2ba457d428195c62b9c57c427f80162b84004427b80162b7c004427980162b74004427780162b6c004427580162b64004427194ca002a137ca63001509b6500800a84d727f4005426791aa001a12fc8d3000d0976467800684a7233400342519196001a127c8c9000d09364638006848f229c00142459142000a120c773000d08ee3b6800684731da4003422f8e6e000a115c6eb000d088e370800684431b7c003421d8dba001a10cc6b3000507ee358800283f31abc00141f78d56000a0f9c6a5000d07be34f800683b31a6c00341d18d2a001a0e7c673000506fe3388002833f19bc001419d800e19b4002419b800e19ac0024199800e19940024197800e198c00241958006197c00041938006197400041918006196c000418f80061964000418d8006195c00041838006195400041818012194c005417d8012194400541798012193c00541778c9600220bac649001105c6322800882df18dc004416d8c5600220b4c6290011059e313800882c71894004415b8b9200220acc5c70011055e2e2800882ab170c0044153898e00220a8c38d0009053e1c5800482830e24002413f870e001209ec385000904ee1c18004826b0e04002411986fa001208bc37b0009044e1a4800081e30d1c00040ef86860002076c341000103ae19f800081cf0cec00040e586720002070c333001103261988008818f0cb400440c5833e0012061c19d000903060cd8004817f066400240bd832e001205dc195000902e60c98004816f064400240a5831e0012049c18d000902360ad800081170564000408982ae0002043c155000102160a880008107053c000407f8192001203ec0c7000901ee062800480f3030c00240778182001203ac0bf000901ce05e800480e302ec002406f81720012036c0b7000901ae046800080d302240004053810e0002027c07f0009013603e8004808301ec002403b80f2001201cc077000900de03a8004806301cc002402f80e20012016c06f000900ae0368004805300bc000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x160c6f1434f87460d3c2c78dce869f160c6f0434986920e2c1968cdb07050d260d98d0a86670ccc1c4838106c6335a199c1b31a11028e1aa853d01460d3c19983490b09186e7aa85b31ead1436504874d100617c2283c1b10615132614b86bb0d6911ee150816b0a1a141a236c2990991057614c81b7030a0572218c29708610026004847a86b30bdc200425f95ee2a845038a8484bb097412f835908d9185e23a8b6508ed026606c8297015e101c11f809886771bf43ff833a80df01bc03e84728c2b11e459384728c27079459a81e688c3118457840cb857a032a308c7d915dd001e003889e8c1f0004456460b92562bc2304c2d10c810d2e000834a8c0f000c35342c185822812302c93515e1180e4978af08bff273c57945fb938e2bca2fcc9c915e517de14c815c89970b0426545f5852e023a019c2950065080e1018aee8be72734579438f800a0e3a0d0c2bf0341173616285cc83ff07fc5774081800602022f8c2990e850cde00383368bdf271457943d987b22bc22f6ca3515e917ae1688ad287c30f8457843d787ae2bc22f4ca8715ed179e5458af68bcb2a0c57b45e3945a2bd22f0ca8d15ed177e5448af68bbb2a1457b45db852e1ad22ecc0090c99151e2a0854716010dee41f845086b32ecc480432d86f60d6465b82d71972326c64f8c8b065a31bc06e8c7086b3326c1ac45d7846a0c6417645d595e6276c37c83468ba70e741cf828089f32bcc4e28bb309f1174669d87e31a7910de21b8af48b9f0024318864c887b013c018843c8b970a5446e86910ce917264d289a9160516162c28c1486b30d6465145598ab23dfa2e3c5591ef5028e0518c408a7b14f462845c58fa22bba2e1ce6d07da39ba2e0cd8f108a36422d4cebb13363af22d0cd8f109636422cfcaf313c213944e388e105051676481804a8b370e844e345918fd208c414980050509163e6e583231b9116366ce8d8f16ae36422c5ce6d127e39ba07ac0f7165603d2127c0010806093a2c3c3770a65149627085b106b50f762558af3083a0d1a1afc3cb0a4a0a4a102c20515dd0d6e2bf8b690aed0d4e07f8b1701f50cd60d882f505d10cc633e88fc86170bec171430583620b8a179c1730606078a16ec3dd15e10b6e14a8674833f02340788280824b047c59381248207120423e8b0081bf39b41fe8e6e80170b742c382db05e60cac671830506b60d4c005819f06160cc465f8cc1066a040c6378cad187a037a081cc4518ba0d7c6378cad020631321afcc6b18ae31a463f8c931936329a1a9c35318f20d7c16b8c8e86b70d7c16b835b192632a40058cc08b0f06cc68742dd9a4a348c2c382dd1a25161e1958cdf070a0e341bec1b31a190cae1be858706b232a4195835b1929161e65e83591936328a1acc32b1922323c19a832d85f231d2195c2f906a631ea17cc3590b0e162c195832d0b0a0be22c5c0a31885161e29e8c528b0b30440328c128b07376c0038ddc8ad7389c0028e288ad32bcc71a83a11c6d157677584bb1dd1156e57a8f4d14a63d2a2accaf51eee143c7ba45579f420b447d1435d9f5200247d5435b86a631fc1ae853d0616316a1a9c35b0aae028c1a945578a7a315a2aace1306f238422a9caef0b6215441f5817f041608122a8caef041e015c1f2453f9b1e0aec6c8453d989a02d4627453b9cce39ec73e8e6d1cde39845b68e5681330264047453988060d44226453791c2278433d88fc84032bdc5458a8d12f211520fecaef03fa029410045358d0a278422d452d93c21a1446f88fc8a4f2bdc55087fb1515093e1b8839d0695093657a824f049a28b2292c8b91209148e420883f07951486361881e8a3f3cbc2a28f308a3b08cc58043438b5e0d0a28cc50f15e9144e0d8859703c9144602f83d68a1f2a8c57b450d96460a3a285c1a90a1305ac10581e88a0f0a840b582908a0b0ecc14280450201019e2fe82a505190196033806515dd140e06980d5050114062c48595160113fe4a6895705250e8647383a115e113f605b80c50a5d13ee5178af489f3272c57944f785460a1227ac0a101ed13ce4d389ab052513c657989cd1736273a277c57f16d615e2276c533167a14b2275c9ef13ea2c0a033c0670d262bc2274c0a5050910764bd841c89cf237c14144e595e625e446f89c689bb2bcc379897b138d13562d784d489b716bc2be44d990a22c0a1edc3db15e1135e6a08d56854f363c1538d9089ab0ddc1f144d38b6215da268caf30de625ec4e644cf8d6e10c224ccaf313c21262103caef040e2cf41f244cd8f0613263a58742898f3d7c1628f60898b2d4c17144c386320492260c8db1399121675d84851d7912fe44a811e897b2abc559843e89673a5475344a19dea0b0477b44919f0e124224fc8bf15e9126637c8acb11b6272222cc4591f29124622c8f928913236c578447b958a2b5a236c25d04be23ea170c2e5169e0b82235c8c115e9119657785b707c9118e3ee87e11605118649a8b911265116e47e8bb111f511667c782cd1f21115e40a881305051156407880d0505114e57988db0855081e1038aee88a320ec5d3883288831f3c5d087d0887f24e449d8b02887b06242d88208886f22fc54f8a2e886325ec40786f30d6910b62978b650a6110ae579896f13e2273a20ec9790505106e57883df16c60f6a1efc3df15e1105e4058af68827) (ReplayFast.packedGroup 6 0x15401a80328ee7291c52282928ee3128c2548b008edf1a8c38e476d86de11fc30a476b995e04c46564769916613ea0fbc1f7037e0a0a06bc0d70bf51d9e02f8764887710ec21980fa8ecb00f4019476393c617ca3adcab50c4211e2344c903120a1a242e281e28eb306f418e82e08b8b294c57a425191fe094447e444186e60d2a11cc44115dd029e11c85c48123029c048475385f606c4172474f8c1a104a3a4c5290a620dbc06182848e130f2c38446ed9d1a3a9475986ec8e8b0f2c14988bb12091c16382890486670fcc14242f99b1e213c6c842d785f20b5c19943a980961a1407b40a38752012c05147439c9639823a0cd3b0fda34f239fc0fb01ee01bc01b82848e7b3cbc5238f308e7703ec01b80f68e7334ec1098d3c892b3aec24a8ebc8e6f3c5479247358166046a399c85305251cc669d87e91a791cbe6b38d6e8e5b0c74172472b9b1e214c6c844f39d7613cc75e4729828e0a12393c837047220c2392c3750a5116fe2df8aee8e47092412582808e3f0c44172471d847a08fc14040a98152032a1d7caf10c062ebc1d7471b85f6069417247199a761f9469e47179bf611ac6fe47139dba12ac76f470f8da20a4a386c0e705011bb632c866f0cb63b5432e83a30dd91bee41e86fa8e130a4c1af88b90e0b2e3c48147038be20a0a2dcc5b90bb11c0614983b91186265237dc843160518467598ec483e707cc0ec8610812302442fa46ef95e20f2c14988c30c091bb63308f090dce1bae78c86e99e4e3cda373c62d0aba11642e3837d09220e32372c84105251b8e18f8b008dc31dec3bf82828dbf35bc6c146dd91fe2eac48046db8d82176a36cc6c713111b5e35e85da8cef19dc16d46d58ebe20fc41c46cd917e07be47e81ef12091b2e3428a5111f91b160de85768d77056c58046b7837a16dc2bb46b590f21aba359c6210bc91ac643986af8efa21b2339c1a909a505361e5884d0ce5052e0a6814b16011ab633d82da8d571e243c382828d530c5c17646a78f0a1e0c14146a58cfa0b6a351c03d09e91a860b2860f830a17da10dc8b30c1d085610a821b07d51a7e2718af51542177234ec20f008e184a34dcb230895143e28785dc89eb0c0c27a469986a20d2a34bc3750695082e105820f07d51a560f08b4103c51a4e105820f0509143e2878af48d170c0c343c16503c5070601f81c1006519fe5c6804b13c6028407b4675940e28241414673887e211c1e54671940e2314307466f890a3b12336c2b9050d19ae07f8b1f01f119a604e80fa8aab155475846379d363ac2315ce9b1d5918a67398e88869f0d3c72e46279c8e39722c1ce471cc515a62c185688c4b36546d446239b2a36ba30ec37f1afd16466b58d7e8b1f35ac6c2436186c2355a069c0d31a65161668b8d328ad7034c696455b9a2e34b22aac5550c563a722aac39b0c523a2a1cdc3810b1e39d21c0c34f0ad6397a1a7c555069e0e041cd8e028aab1554724434f8ab20d3c3138dc08ab3155c3128daa8aaf0e1c3118d96870f0dfc30e8d8086ff0dfc2c28d6c86ff0d842ad8d5886c306cc1c38d428367034c1bf8d2e81a70d840d98d18811f0a5c06980970496023a29ec7e504521642267c2970d9e133a266c2991412204c26642d1910a0b444f28a5715522b4a17cc2f90c6d0cce17c8c9f0666155c65a436185f20d8429e8ca0898f131c2ac462d8c5a1562333cf2d1e7919967958f3c8cc73cb479d46619e563cea32fcf0b1e3d19767858f1c8cb73b641d246599d723b2a32bceb71d95195675c8ec88ca73adc76446519d2a3aa2327ce971d4d19367348e7e8c9739ac73f46499cd23a02323ce6b1d0119161c58e52867336d419c46439b6e0ce2320cd8d1b4118fe6c58da08c7b36346d1463b9ac635da005c00b1a9d18e60058d4c8c6f327c1b042f98c6e0be463b463798e632321aecf9906b90e367cb835c870b3e647ce437d9f2e3e72195c32b1a6d0d261958d3480170cac0058d38865b0d2468d432b8c6e0df41c68385065a0cac670463786923482319c3491a390d767cd835c88b33e2c22c45599ee215622e3cf6d0b8d131e7a484c68c5b3d1c26343a79e8a0e9a2aecf43074d0e9677383a487473b941d144a19dc612842ae8eee8943128477d462b9d0e18a6738858f9cb615ae2aa8e44871738341c543899c120e221c1ce05070515a670083808aab0e6c2b4856b1bfe155470a456b8ad638aa2b4c5691c710ce66e3833886c737141b143559b860d522c1cdbf069d0e6e313839b0b0636f42c78dcc8b07160c6ef46279b4e18966c986239afa18766b485859aaa156e69f83879a560dfe0d98d1486c332cc19941b38aae06cc1c3837f19aa32c41b041b38366341a2abcc9d0a7b31cc64440a39806028a1d4cc0101450d761d4835d0aae3e9a1aec35d1f5d0ea61d4853d0aae3e9229ec35d1f59131e2638f5d0ab63d4a263c4c71ecd0e9e1d38f5b0ab63d421d3c4c71ec90e961d2855d1de50e962508efe87470e8c2ae8ef08747128477e438b87160e8c2aa8e22874715ac719438b8ad239021c4c3890716155470f438b8ad638c21c4c5691c7d0e0e1c183890aaa386a1c4c56b1c5d0e0e2b48e3c87030e041c185551c2d0e0e2b58e2c870315a471d433986720e042c78dd68703160c6f44363874e0d8c2c78dd286c7160c6f24355874a0d542c78dd086ab))) (q (ReplayFast.packedGroup 6 0x2bdc2ee8ba70bc1197631a8acb05c5196e32d865e874b0e9432f4383874a19721aac35507050d261a48d488d930cac6a5465f8f92197a1c5c7c91e350e261c48717071639522dfc3891ca116f61c48e4e8ae316f45788a5f0b7d0916122881888af2ea422b40a9804202a22b5c1930ad5022e4f386c8810f022c2b880868223057c3f7402582220094084866a8ecf033c3b347a18f422bca350c7a915e506e60dc87ba8ce325d433841a383461a820e0c3990381205e1ce88c6834f01740d34793872e137c3c9477792f2205a35fc67d1101152e7978f310a3e152a307c4e10c1d1ae606a87768bb71fe435c86cf0bb50c7e2da831f0b9d1616319858488631afc369843091e304a41e648ef8c6a177a08ec12316620472476caa50bbd23ae55a85de91cf137c270828091bf20042ee48d791222356355886c91a7138427184df05022bd457b8295153e11542f446c98d922332468c6811205233e54f8af6919b22fc5558988919719d42f446b58df2224440586b491932bcc1d089d70be5231e26f844087473b541d148c380c200ca460c74d0be122f606c80db050122d60908b19024522be32d865c834f033c0d3876487ef0fdc4578b00916306cc3e784d70e72349a404c3b301f501b603680710519201e04d83528f9b3b04250c7cd1da212823d7ca3f1e61166e4eb859a80f301e403f828c80eb01d403d828c8f1f20244038282826f32bc09b8cac8ccf3c3c78a8f290cce18b422c878f0922171c3d7855c915f39b44548e6e87ef39bc73683f7115b162c57848ab9cda2db473743fb87ee0fec58048a9927e0fec57845ab960216ac10883e489cf2384273485195de06f442848a7906e2e7c41a48558de61af43fc88548283050414248a59af61704451cd831b311e6e2d8852f16ca212a375c7c90dd514ee29d879a89ef13dc579434195e60d045cc842a89ef17fc5cc85ee81530ecc05442a1854213da450c0d1079904d629481350a61227e369880f081921564b886d30bb516866c78d910b422154581489d838a00341cc803f110d226e096812f0a8e0eca2c6cd9f0b1a35ec6c1489991fe09440f98292912f2bcc4eb89630f4213941414895846a019a444caf105ba2d841ed479f95e6258c3cf469789be1a5a443c2810a0600ca3bfc6910efe19e633c82da805b12ec016488585f21cac149454b8a962c02440c77f0b9521de06c85f490e30bec0f245f5815e17d2434c0cd019e0a02430c4a5160121767628f371daa3c9c1d1885b8f923c6242cc3770c29215e0d6882090a316dc194445795e613942fd88e108ad21362d88528909716c42984847805e0a12421c6ff0dfa0a0a307c1b90c1d20f64f189d7089120be2268b1f088d20a625b8af09043165c41048278ee6000c14248218092078a40ec1850a51206e02280f8903319c42d78af0902f281c10d481580b2047a409caef04062c64102480390062bca408c16506060a22401c6f913c217ea10dc8df04351ffe1fc8b008ffb00ac092476995ea0a0c33a87688fef278c4eb84448feb0c8c41c47f3825a0cda3f7c17b035a17da3f6c09f08911f8e37f841c8fc32bc42c58e768d3712ac17b80a1020108c609480ab024108a669d8d3d045208c4142453988060d4434d85388fbb078c05d81e48fb7042c08286168fb32bcc46d89e10bf102f614480bd05191f5e096812f160105860b0817b0bed1e4e20183750d311e4631a85dc835f06bc0f144f189562bcc46d84f08e27110c5b784448dcf278c25d85fe8c370afc1494087810e14a22b5c67504350d8630d8f290cce1ebc37340a38f22349c0518c870ad62bbc26b878306c11bb630d87130f2639f47488e770dd91f5630d86e68cb71c4c32d44a18e261282319c7910c6515a638b856887071c5c1c145578f22028c2ab8dae87131c5c1c446458e2e19121a4c79106910cb63c8832c81a7028c3c880d286571e4419543818f221c5c0518380869f028c3c88717069d18763c880a30c390e1e3c880a3070d0e6e05187910e2e0e6c74447d381461e442b545598f22028c2ac47d181461e442ab8da88f9f1e44051836083671e4405181b285af1e4405182d686ff1e44051837f1b0918ee005863a8aab1e4438b80a30aa918b630d862c898f186c26343a78c360e9a2aec61b0ab9197e3c9865e8cbb1e4c32e43a38e260e8a1d2c7131db60e923e6c7931e0d1f263c98f088de31bc437a82828f8f27a42f547c38256010c07f4187830e17da1acc31906b100e60f1803903d106ee0db81bb05011f060e181c5050116062be8b470b011efe17d81b103c503f607e8b1501f51ef64b4896b05051eee2d8818506511ee601f80f68f6f363c15c8d908f6b2bdc4058ab50bc91ece40586b28f5f3ce47908f248f5b3cbc3b98f308f570c6406882e68f53276c37b85fa8f4f165c0d887a58af22df42bd43e985f606c417543e787ce0fa458047a191c21e7e4eb85fa81f303e458e80fc8f3b012425384f48f3739645788e7b1cfa1e662e18e611c86392a3cbc4590b8e12443c7479591b22374141463995ea2a7c45b84fa80171e4431c800b1a4e1ce2005c34900151e4e78084e31e051e46668817319a51e3e7cf835c8e37034418e871a8f1b03440d787668f17035417d803d01ed1e0e2e88d128f030ddc3bcc5af0a511dde0d787648eeb107c20c80f680ab) (q (ReplayFast.packedGroup 6 0xe8c75783a50f9a0d824a7cdb106c5121e797894f1e610506246848680e701cc0278140948f35144ff4a418e62221251fc71d014d199e1d18ec110b612843334a3d8a7a34f251cce77140528de024887089931b3c2644a3595e6275c4218346946336645184a338096012447e43a187422bca243c48716010d660688358946339846d683551c950a2e1458b35051928be26b8d70945b135c2c8461b914a366426b87b70451125675d8ebd092a186a45cce4d1cc1186e4d5861a8d13279c1e5829311721a22515c591016128a673b8a031d3d0fce73683f31cdd289e12080051109288e69d8d3d04520af43f249f79d56361c3978db106c616f46c18d990c9639946d68e7b06aa1b9472586511cc21bb2452cd711af622946c189f6943f3abc3e64a1d9b5a0d5250cc4d71ae2360a337ceb30cb219bc4578a178746198442d8f271e6e15743cb4a15841e00ec30945598ab215a2374c6e90fa5284e34088fe8ee73cbc3b98f3094233a8475784851d811ca605588b48383017406781c08287050c3944a0b80ca0492487c0d105ee175a1c0c68d121d0d3e1a783810c5228162e18e4293b3189c31449d1901a17c63b085f093671f5c09249239a4e248c57749458486202c17a82e292471f4445848b78d220b6a1d3c3a70f2d123e75d848f1d7922c626b87830fa91f963f287e90525061e0b281868bef22dc33842419b1e0ae46c840a782ca17da028c241014d00d601a80508e3f0d3c31445c795e625644f885f285e30bc438f44918b8e1242327c92313b2193a1b0c9d907160d844a247d593a226cc458466793b2199a376c92313b21bb2051c9b313a2028a3e9c9d90fa918a649186288aaf26cc4e885568ca3248c32844b3924612ca069c9b301a50d3e4d989d1069d18764d989d10c390e1e4d989d1070d1f464d987d28ab326cc4e885588f9f26cc4e887d08d9326cc4e887ce85af26cc16b44d793a2135a1bfc9d113660dfa31dc9d10c75002e4e8800b1ac635e22aac92313a226cc364855488b3276422c449193b21242501c9231d1928064e88d5e93ff27446ad46e592463a42028c05100650e6e41f86e48703274449189b3070218a44ee839a8f2f2764263879693fb0a9c6bd4773929e0af43b949fb8a32028438949f983161e024fbcd9b1ace16424a8c0a112a100ae01583e293d71c5447e44c18c3e13024f4c2b11601188e311835491bf2bdc55088de924f177c5df892680fb0dd4239404d80fa01340a049df81820a420bdc0c3017e07aa0afc17b02be17da476caf712c623b24eece57115639624eccf830c423e1210bcd890b19085610a821702050ae615c82b5050927466a882431aa5273e42d8f26939b238c472828293970fac22340b18c4a15a2047c0b1080e023a4e4c6f713c223842fc477f8dee23943bf49c788ee2ca423c49c5813a129c07e49bf82d607b20d9c9b319361dac0d949bb8b8a15ea4d6c9ad136731bc06e8c70929735c46c1894a936316f473249af884611e24d6cc9b05ad269e33d88e113c2240a4d0c17309f506be01e81ae8c37123c4d3861a933f012c0248902933b1a444cb499b825625b24cbc6f70d59264624180ab0c2d263e059846e931b0d546cc8dac930f100c140446f88de2dbc238440185ea10024c2c9030095260e03d82849303028407f497d87d61db423a80ab05090d5636483548ad31b242b443638d920d8a321c6c90c850ce6364833887031b241c0434f8d920d3a1cdc6c9073525de0c5852a92e70a141f58357089525c628c85e08c37186c142436788060d9c1a5496d808619aa4b5c7610a1901ce23c807308dd25a631085e68d530bd435446eb977a17ca327ce4b1cce14ec3238e910c9e3a8c3298eb3115e3b1433083a30dd61f5229dce670a75259e2048346880b2bdc4b1840492cb2bdc565896f0bc9258602487be92b716a4755472f9b3a16342e0872e92ab018c09247f585ca13143fa495387960d7c34186dc92a314645508288929f15342a78284929b165c0d885788fe334ec3f88d3c928f39b44a38e6e92970a9c6cc49459e1e3c52413c54f104d25067368e6f01be0cca49ac7df067d24ce57989d7054924c60028292904f1534413492f813604023bcc7790b5e24b605c8532909b06340c8877b0e961d8449044c183122132152caf313e2130214fc2a5053e2c02495caf107c22c6c16e44ff9cda13fc737492995e216ec03183d690c30bdc403c129100d12b62568860924f10242f246c99b760c246dc432b8d920cac4928d3086570cac6a449259a7634f46948b4b1a4d248e74284091d051bd637a86ac924319d4381491f8a322a7c224491d927e0fcc57842378a32179a0c3c23709c2061a48dc0a106060a245a682869233012c18181ea8cff240433f8904922f275c4f1883d027a11121b4c3690695243e47086768ecf06d43b3490d894e012407a48f3842208345804075850a0a8404f806d80ea01e403680ca918f344c2c28d451a8e1ce4693855a898b1314172488185ea1c7417146a9846a1aa2315cec11d8616a4755862a90330bdc28182e28fdf028414447c992c62bca147c28f16460a42320c9630c81087e04f8284842f085c10f83ea8f77363c15a8d90889b112c591844c8f53180430442e985c62cc4174471795ea190654f865e8c7b190431e8d8f1b22361c5ab8d7a8cbf) (ReplayFast.packedGroup 6 0x344c1968d271a6200e457988db135a156c4e48d7b065635d46c3872f001618f46d2894f0712193431a856d13ae1dac2ff84bb19360d1c06e82fb0b463b343178f3f0ac215bc0b88f6915ee3aac5778a9f117e19044778f210c42022c051868d014228743e185bf1cca39ec3288f0f070a050417d80a10f8605ac0b2826307d22a741b041418282398451c866f1e5e121c28b8424870b2bc42c58e570f7e25842ce8e43127a392c3b98e6107091096055846e870b28e433743618132261c4be408b95e61a84379867480732ae40d880390f4e1e4c1cc8aba807316bc5788f3f15722bcc4eb80390b8a158c24f8af51e1e2bc457988db13ae22fc0f78905126e22147668eab090a162c72b8da51c86344c196832b0016349c69889ad0ab627246ba863d08b219346bd8d870e5e253c2de8e651cf6194432988af15ee3da45778a331e42022c0d880d1128a1d4c28382fb04c60d842918a9f15e6236c4eb867b0e161c5438885f3103e242c3a687550eee0a0c267868886c31dd434b8a9d1101022e6b38d6f1b0627dc2498f2f1e6228742a68e4b1446398426b8a390b2228041c240399e7e2bd455c81b10b5e2bc406887530a0e0bec75584850b16395c6d28e431a260cb4195800b1a4e34c44d6855b139235d431e84590c9a35ec6c3872f129e16f47328e7b0ca2194c76685ad0b463da45778f2100720c441b080a10a0e0bec0d8808b04c609a40d787bf110203cc201844e86c3359c6b78d83092628747258e61147228047598ec507460e941b084a1142218a431384251ade0bec689832d0656002c6ba863d08b235ec0d782551e1e363c4fb80b11e5e3cc42c88a450a9a29d2212c88108060dd478786ed1e5e145430a842f084a2af201ccab90b5e2bc475584850b16395c6d28e431a260cb4195800b1a4e34c44d6855b139235d431e84590c9a35ec6c3872f129e16f47328e7b0ca2194c7668f6915de321c5648f690b5e2ae46d28e4315e6275c6938d1315e2236c4d6855b0362034479088bf0a0e0bec196832b001634c44e48d750c7a1164766858b1cae35ec2e082630f7e00e42ce893d0ee6326c3b580a31ae227dc7874ac99ace35bc6c18493143a392c7308a3914023acc76283a3074a0d842508a110c52189c3b58c9b01462132563c71d10312afe0868616957b18240814abb85ea1c741744ab98b5e2bc457a8af715e62b2c3208a09140e28d255bc6750cbd000e442800304812ac60578616870b3acc0588ec50c4e0e8c3148361142212821aec38506b92ab60558122875f1f4c75a885c83a32bc449e83af03a2240a555c7d70cd52aa62e086228deb1a4437a405180a220e2533c0d114cd2a9e2df8e649547010c3094a6394c613fa36ccaf111b6275c4f886d90dab1d7c41f86d4953b00f401981090cd51c0e05a846e87630ed41d880f48db31bbc4cc86d88ddf2bc41e586ef0d1e0eba0d6c6ab0e05029e0d680a695370ae41434a8d8b8a165c29b4187835a061a4f4c3b7076a1a1a0b3ce5915e239344f48e611c86170c51c415382a6059a41dc0cd15190e363ee828486fb0df41c646d590762e5c36a4a499492188c725484d8b2202c43db884c94cf0bec0d28a66952b0b5c2ad4a939cca1ba673d89fe8c37198c79086e88927124c30d8d9909ae00145204a499cca39ec32886531491052e657814b1959292673089ff14723acc524447182a20dac2384a8f8dfa210c355896a951b02bc0914a8b894603f2337ca010cdd2a266b38d6f0b1e124a0a0cd13065a34c464389ad0ab627243b587d51ae2359c2c78493143a0c0c7258e4d150e390c2b48d7b100e34ec69e8229016608b41b7814108e12a1e3b58d13190e1f546b38591065a34c44d6855b139235c42c78493143a0c0c7258e4d1c86201c4264a859d6a3b1251ecd3b045a34f24f4c5831472280c2c58e590c4d15a66b38387016227f42b449759b1e364429f89e888370eac20d489d8826152444d484d9a2602c42b4872b104f28f469d47e59e5e209c79846679a761f9469e42479d3e199a122c24712ea0912372c195101a2132321c011001e22721c4c64307110ce619c83888c8b190c3224459867219121c2c45907090df622c837c8ca31b943284a018dca3a924ffc6e51d450d261a48a0086570cac50043639b660d8a4e4cd4713fd249e4938af6933b23844ce449f8b2e171424f845a932f138c31a857e8c83190457b40a9803e02a22b5c18f0ad5252e47089968f9f27245794367869a0d9a088c4e1022106e60dc8aee8d1b252c4524677808604ac107805701010d96346867686970d941a546db8da61b6a354c1a50d5115a63e785688ccf3b1475786669507027c0654a17915e3b1450b45579b32188a1aac55706a92a0637986f7050529fe33086e894f7135c2c74a798b2229d651184d694df266c1f541e783d22c540f348c7918e27fa501ce79140529ae2e08d9882cf059c5804a69816a185a039c07308f1022e5ba808a93a72bcc4e989ef0bfd299e18e82ec94cb1a3c3034a63857e2502312c6250ad1298604b85f489f713ec5558af489f707ac0b984fa94bf02d441d4a5b87163c9a312ca2d0c4929660a782849157140c18547e1940622ac3f04a539cc228e2200c3190801293e188871d05d9124e45282a71b31122e75d8ebd0916124c5804a4b808607aa524cec51d3e)))) (q (q (ReplayFast.packedGroup 6 0xe842db85769623236c5784b0f88d6116a1d3cf331ed20e9a3d4c5950f512c364008aa10bcd2c2e1a88444923705cc48d4b0980b60f922a8caef063a1542206c80d06460c7418c840d0ec22bba0e4c1cb039203da334c1290cd10ae615c816b050d0da61a68368942f2e3448047ed8bfa12743f64133862a04cc19b48a382a23c3c75d8a16805f0814017832883ff228c5a081fe960f027c582c48308911ed63da8af691d72bdc4b2896f177e23aa57fc09710ed2bf606e86f90f392aa657885bb00c62aa44944a378b2e28da57dcaf7159625bc3dac8eb177e1ed257cc67515ed2bb655085e895d72a7c54345d58baa2bca574c40912c61132287c6410896110c204850e8bab2b2c2ea41bb850206ec030820895cf100c1a8844a95cb14642f3447b846a0bd423d4a5594aa2bd2571c5c50af12b8625d85f8918f291c2e888c6925b24b42944adf8b4616b43eb4121825e12c40904add86ee1de223ac4bb13e211d256dc7b704511aee15786ba95b319d457a4ad782fe25f256ac73b07d5202621a880895a7129c01f80f495a321a4140805d024913a602784e8959f2bbc0d485b10eda15445664aa395460a123f7c3030fdd2b365778693050a05fc4094aad83120c9414e45d595e6258c2ea4a61813a03f2371c5d30dc51d360948aac855721a40d38a6105010aa64f785f8815302a415482ab160106b640082830cea1d340d64ac98b8a15f255ec9e115730c0c02180f4956f1be406e8303017a1f0c1424aa996ce0f624a9c8db12a5230e0dd88c293cf2bbc0d289e6909b18cc5778d291a62213254ecd6f1b121cba03bc07f00ee111a4d7c415135d2a6620183750c292a4e24180ab0252032a2b8c18d0ae1030e0bf8813018614ba535c9ad0c6634c45238d7106fe29ac1aa497786ea137c26046d98a8e25da2aec55d0db12a1e57b8acb12c61772339c4df0ce5234649e88d0870f0e1c55448a586c6243c452472982521ca253acc9b0ed61f42424caf3159628d23cbc84902990e1672183848db3131c3cb84910db20df21efcaf107b22dac1ef4a45812602ec4094a11901617924fec40908fe20ba4fbc3eb105d09f613e826305d11bae57986eb0fb11eae17b82350f5515a605083031219135e6438c9b0ed615a21aac9ad0c6634c4523855b09ae2a246b3838706aa27f431149eb94a210aa19ec4b706790f6e57b8a9f07b50ff64ba83ef0bd50f6e33a85dc86670ff419940b9818602e4104411987b604641eb48a38646228a019c0cf006519b604d866c93d312cc32945d9864e17624f3c8f304091ffe0d4869304111b8e3b382808bd7363c6c8853f04820ac41fa87fe87e721ec2f5430f861e1b8a0b3c6fb103d037e51c816707e6037c12080b093cb0f1c1e480f480db0a840368284929b279c342845a8e972bdc54f8ab6886f2bd4528874b141210da475caf7101623aa425c1891095196609f86588bd727942f54145828a05241424659822e14aa29dce4b0a76399c4ff86471d66194432c8a168bd72b0c54c85ea866323841984947817e0a1a4a1c0b90186204a451c18b0f8a0ca244fc2b705660a12426c739148d20ce09784ca8f933cfc2ae47bf82fe08223d7c833174a20d23aec7af1e5d1d5604d80fe85bb045c09d82dc80db026c03647539ade228c50e47118e220eca3a3c11702760f8a388c11702760f62376c96315e51b665678af28c93395c578864d0c9239b473789471cca250c2de88850d4336641b1468d82d60a12344c84f12620ae2337c9e713d5148642085208c5316f454945c3946607aa2b8c75d0e8e24822b7c6d10795158603c8284807316c401c4517990e06ca28ace7b0ca1124e2b4861d0b8202c2227c7c915ed10be2e28597085722fc47e4425917e241a1dcc30310410ebe0688752870b2bc472b858b13b10d8639587b7104d091e4a082bd09fd00e601c8af712c62bca0e8cf0f13fe3acc32b88af048d05c61db894c82832bc472c85c314a500e6579803902820d8457b4141807205040b881d086c32b2c4058ab50bbe2a7c57a41d195ee2ad457985af15e2275c21588e511c611544778a9f15e905c657b814100722ad40d880d1128a177c54f8af482832bd42b88af300722bbc57b8f69156a2b3454f85af16fa06c457880d10ea6251419185e91e42282450381410b2e275c49988bf11b6127c0e881bf03ee19d44c4889f0ebe0ee20a0caf3159a2bc406881b1128a2a7c79f85790742050449989b919363694689832d1a4e34c45798af1074226b42ad89c91af60cac6ba8d870e5e253c3b580a30d1a28742df800b0c7a0e2472b8e650c8e321c57780d10ea60c8c28381b105f63b342d488bf0b161b6473d8d67150e1944426823f0142398478789e90f8628e472181d11402189c3b986550c5222bc7508661075d050657989db0862171c045c6f70ce900e657a808b007216bc5788af715e62b344eb8641068e28245038842811700e457985af15e218d44eb834701ba395c3178da51e7e05c457b8d13065a349c6988aef1af60cac005858b11b626b42ad89c91aea361c31e872f129e0e24326814104861fec1f48d67062235bc6c18493143a16fc7328e7b0ca22bd464d8af301ba0bec7668f6915ee3aac6938aef1af619040508f2101163c3c3e18a871cc228e433784870a96128c478414195ea16bc72b8af10b16) (q (ReplayFast.packedGroup 6 0x264140886315e621ac37e86ff15ee19d414c87e30e3a2c6c2ee4355817a272a18fc76d07650aae050890c83a33cfc2d78e5715e215b457986ff0dfa21ac0368aef19360b5c69386331a62213476686f9190e1dac53a88b115ee07c44318e430b1608b43f78e991ed206c469383491aea35c46c4858d114a16f4005863d0712192c7328e7b0ca212147558d671512243c6bd85910ca627fc7598ec507460e9478781d110b628e47308e4b0c461edc243861a84332bdc57a81f10432007c24385971c8606c464d8af30df2321c3b5806d15de349c53a88b106920b5c3198d31109a35d46b88d890b1a159c45285bd001618f43228f3f1e1e3b3411dc6ff0dfa1214755886310d63da43f78e99045a359c23d8a890f7635ec2c886231e4214ea116c6ff0dfa19d4547897911bd08662cb8e430362326c57986f9190e1dac0368aef1a4e29d4458834905ae18cc698884d1aea35c46c4858d0ace22942de800b0c7a191479f8f0f15ea0bec37f86fd1d9a121475581f101ba21ac10c89e313ae26dc5308e990042121c57b8f69014219d407b8f2111be077c0e9864f1a2634ec1aa421983e20fac57a85c515e61be417d86ff0dfa0e8443180dd10d60aac0f883eb0b2e390c0d88c9b15e61be4643876b00da2bbc6938a7511620d2416b86331a6221346ba8d711b1216342b388a50b7a002c31e86451e7e3c3c57a82fb0dfe1bf476684851d56218c06e885f10ce21ac251821915ea17142ca85970b120e845778001073a2a641418af10c42186430f860d0ec20cfc41c8af7160224842668831047608b411081731232226210cc2190ece009c5788e570cd6162c3268e65025239ec24386510ca622bc2428eab1ed21fbc74c89ff1d663b141d1885b1e4229fa10ccaf515e6086457b42ab95ee19d405080f7146611ac28742198dfe1bf433a886310d6026438e828116360a643f185dc83e303740f882fb12da04aa0f8c6f915e501d602b812480db2bd403a840903e216c406e81b1063a01b457986f905f6299c4cd8af712de1f8c3b6829901320864142869302fe082418f805d0ce61c7210cc12909062a64568406d95e62bdc30686190c420c74204821900da16c4431885f10ce21ac0d886ff0df21fbc4bc89b70fc6270433a857112d208dc17d80a1121a10f410585530be22894155443d923e12a405082fb063a247c41784a308d623cc15589e707ca062c549806314ae20e4236822115e207ac1e5898485571d842f886e514ae28842e141f1843216c443180dd10ce21ac0d882c30c5e18c416782d915e62bdc37f86f912de25e43f184090cea2bfc0f8862112d2183459585270142254405e817314ae29bc4af818b087a247a0f8c2990b621db415582990ace0c7c0c5850d03e10aae15584df06ea2a644968a6e887b128c4f3431f8b6214a41408ad100ba04a43ff407595ea16c406e886b00ea0b0c3178631059e0b645798af70f6a1bf437f86f90cea1ecc46f865f0a32028458d8099017a29bc54c828115a2069c1d9889b0ae62c5a03ac07515ed0c5e25c85ce82271644524408191fe2eb4481407595ea218c4358af30dfa1bfc3f78e9915ea01d41d0806d10d61ed42428eab1ed23c3c6bd85b101ba1bf437f86f9193619d4643876b05ae237c32f8a110f660bec53386331ace2a5c559823f0656034c11e8afd0c76174c6b9884d1c862bc472b8ecd0c7a2a746b7858b0c8a360c32684b30ca622bc79f811315fa162c72186f914ce08f411f80dd05f6266c18e84851e1e3c844358ad10ede04a409784a909e21b9c24389ef063e19843e98f371e4e216c1d18ec51d6627fc73d8e650b7a0d8c0408d98822714a454c817f14dd02064ba82c50b4101d653381a70ce61c72036c23515ea06c418b811315e61be404086ff0dfa0b0c0368af710c60374433886b0cea01d437e8af70dfe19d455088df079e1f8c41688c080eb11ec03a8af70c4210f4059861f06de2cb221eca6f156a185203ac965165601d430f876c82270374354406d80da2bd2040c20f00ae04ac021843d010101b657b84090b62218c06e886b0b6a0b0c57986fd0dfe1be433a88df0bba11ec28c8b1b133601b453585730226069c20382808b6b037435445a78b4e16d45804ad595aa11223f7caf712c60f6a0f8caf50316295c26687ef03d217f40f8821113652cb61508aac965714642f3492995e212dc1bb89289653275c2154b2785ee03ea592c2f70e3a0baa58ac4851d812a0e4a885e08d4b1e1435240ad815a2a0a1acc7ab168e0d62549c18b031220c2099c2af026529861d98a61050929ae0c4861f0269295e0ca819102e6248457a4a17942e2412527c41d15ed27f646e86ac8237019418c811a86930d2469d832b065a344c5a48d3c870f0e1c1aa42ef85de293a4afc18d16291b263648a6a91870044461479792c627f2061c0c315dd037e06f8af084ef09dc3cb48c795e62b2c3cf433d867a2bc237ac7890de91b6e4af86da90a7027454943f394ae0fca344c8530d111d9e1cf8766909b231c4264b23803a00641144b218046007c114468b80921a2a58fc35708fe113236bc97b0dad14a607680f10a512c7602580f69637146455080a110212c6623f844d022e11da58bc36f0a6500c61f0803107ad2c5622a85f089a7177427184d29423284457b4b13977e1792588cb110352) (ReplayFast.packedGroup 6 0x36c1cc81c500691fe64918aee8b1b163457946f591ba1bd236dc7f90db50dfe64d876b06fd21f631e887c898b0bec262487d90fa0ce24e5c2d70c65271625383570e2527066bd85c10dcd2666094809d020118162018604930b0ecc08049718692359c0058d730c7925b6435842c92cb12ac07d41ff95de0c8c0c581fe8fb71f6c578495f8142204224fc919093e079a480c287056a20e2244c7050911218e18a83270f8d18de48088ff08d61fda315c6370c550e361ab859707191d6674c86371629115e43184568c1703443ac41d983b2182a3f4caf111b61bba3f0cd3b1a7a2c8c3b987e905471ce4577414182821f8451c40ad8546120c056492f8c4217a23cac9770f290f8657883f107c11ff657788f30352204a01bc0370ff9130e06883b30985189e51c8a0313ba189a0f1c4a7161506d60da802703c51ee605084a705ee1ee2493c06308c9248e0d48023003e006c2d88acc9243239c3c040678142019a475c37d0c6a0d72205c7610815022e379808a90a32bbc031885091bf396457886470c9a28142de48c3847e08f428182810ba600f446148d58256010c08048c1834a104245ac129125d22c6204848308ed0f5e578837107ad13160d884c4914b11dc30a80b50c4220c244dc06306e216dc1ebc39d07ad22665778d270ba21f4a43eca9d129d1cbe3978d87121e35ea435c5a30b5a2c02433c9e109b91646491859090bf1d24237464b80620a12323c6470c96277473244e593c21be456584e509ba23523edc0630b6e0f5a2adc34d0fb513662db82e484ef26b42ad414d927624e413b84d902990be617c872b108d21662cb857c909b0ecc2a1836f09d9049e09480ab024d211e1e58a130e891f6e011801d13ed1676294859c8d03234449e86810a511f4e6988a4683c715940f141d1822e07423e3c103105d1ece05a86d3096e11ba3d4c0a1051a25c2357c8910d5d1d263108409124d013602683b30276110a017c02f0e92081218dc54311690c36186831b16010c062538698828f040c1f58301028e25b23cac1870501171e4ed85c68dcf361c6ce46b7924628aa359caf11cae162c52945518aa22b32354cd3b1a7a1f9c3f58b028d332a7c4fd46958812249a023c20f008e144a339c87d15861f1a327c80b0bcd188e28c80a10889186e25a8b008c0b0dc434c41d983b21812304caef00c62bbc0c285bb06510d2e1a6834a8b87075c68945b595e239644a0864c8b1b17e45dc85fa8a931d5c3d8450d95e6278428642378c4208da2a1c89b0a8615243eb457b85061e5437a456d913e15b444f82ad0b4d15b62d382af050914ee04e8b048a532eb447f450f863a06f406882fd05d9136e27184da8a1b139c2fc44f189521ea215cc47f05720faa244c99f120a171434a43ab8042008c578839307560db42d7892a844320e4110883088e70e842be85af09122bca21ec67d13d510a60c184e70d49109e2e986b688431b444cc899485cb174c2bb423181aa00fc461421985fa18220f8c1291389074623f8472823f06a41dc41138646224417240fd8b8a16cc2bf40a3823e08c4423402595e6009457b8ab510c621ac4758af4804b07c40368aef10c6037442f886710d6074457986f905f62bd405180250002137c1b3869701fa1bfc37e82830c42187c57b8675014208b44af8761046e05cc54d883881fb2a6423e83eb09021084213842901fa2bdc09682fb00da2bbc435822d017a0b641658112804b028c0e88af30df20bec0f880dd036200941f582190eca00f43ed866a843307c401283eb01462bd457986f90dfe037421e876d12fa216453084bb15e213c457b80990431009628680a315ea074457986f905f61bfc37e806d15de037443581b10eca00f4012866b025a04bc08581050c2e120428786210c322bdc28086750fba2844372841c8a1f06c42378379022618c42808af70fba1ddc1aa450d81320a0438e8110887b1bfc37e886b0c422bdc33a8099043228421aac6e50505044e0d8835516fa16b40894355836215ec18b8500822714042bc40a380da349c1a481d115e6326c16b86331a6221346ba86f90ed6028c6b88d890b1a002c31e8af505f61bfc37e84851d56218c06e886b036210242018407124e0f6c7668af71ed2188474c867511be17746b38a890a32028457e83631c860e242de83550ece10f45788e5708f602f43dd858b1af60b6479f864b022510f63b2803d0cd6042c1d9810505550d5638e8b1b05010aae1b7846e847700f433541d183a22bd210cc281053210720e8c21900da2bcc37c8aef05f61bfc37e81f110c621ac0d88af70cea0aac0e8835503e22bcc37c82fb01ba009c3358129090e21ac0368aef0dfa1bfc4318c9b05ae349c3198d31109a0d240058d750c7a3b34643876b14ea22c46b88d890b1a2bdc155876715e23cfc2c58e571c8619140e88675087a18bc31882d90ae608ec20486b30f22237c28c80a1017a2adc44d836f0a6508ee37f86fd0cea0bec431886710d608ec435822c84772a241b18f0f0b7a08ec1d9876d0d6625a420e89510ec2295a21ec4851d56349c1a4800b1aea18f46b88d890b1a191432687ef1d3212cc3298f691e7e06c445285bd1cca3c3c73d88af13fe3acc76283a310b63c8453f4355887a03c407380ed080615fc16c87ef045a02841aa851912d2185449683ea887b))) (q (q (ReplayFast.packedGroup 6 0x2a84400806d14ce075c12d820710a6019402e8acd0852261c31084f080d7028c0de85b106b601ac579422d817e10b2109c5c50afd057e400887509c901ae05181bd063a0bec533815f0146299c06882fb063a2bdc5658b11100216c40368af5037a10243a4806b08be17bc2ec857f0b2a14340bf892d063610b20afc15f0c3e25dc260884b04960924391836f15a200f40bd83b282bf17046bd831d01a2028c689832d0d92326c13f87d50c7a390c0de872f0c8a01d43b582fb15ee2b2c58888010b623c840368f0f1d563da40af8c870c66360c35085bd090a1fc42438f3f0afe3b3446385951d3212cc32988af14fe216c1d18ec51d6618a425b85cf0b55057e0518af7063a03445338acb162220042d8806d037a21d44f08ae10b9e1ca42bf88c709ca16542c48acf0aa2183411f8269047a1f5c2ad8ad0815b025c4b940a385be0b6416780a30982187c1b7884b0312187c059829d018a01d405640a395ea18d405182d915e62bdc16786310c5e0b7c5a688dd11b621cc2d88aa110020b0c0de806d0d5e057c31084f10d4a19f43c2806504261522061c87315ee200411686ae814720c472b8af315ea18d457b8b4f16823a6446d858b0b8235ec689832d0d9218fc400806d090a1ce42d88f2115423b347b482df0c5e18c416c82cf05863c3c0de8eab19361dac46e827f0faa27040af862116ca18344b484f1140e282479f8183052a24c46c186a1071219342598653115e028c2428f21030a146c1408f2f0f261572051c42d014605ec061804b0f12172a051c54300ea236c451854311b627842bd8ae113ce08140c084a31392028a451c7f10cd6121c14280491692228a498c27f0c6628bc64389311529057e286892d02fe057c1ba842d0a862b42286c07515e60fac4268a99024a2b4402e8299130e0a143f8872910ce12ec286483195ee200416f862f0c620b3c2d5c377037a1d640318345025e150c09680b50f3613b40c586210c1a20c42d54b4f85be18bc31882cf169b2bc42d88b4b0eb206142a1842c843312a410c4b4b95e22d0c5294b498c523aca2e7c6190b9d049e25b8063024d1fc639487f10cd12d0e057834489cb224427240ad876602b41424b419002258c311825f141228d259fc5fd1601157633086290ab9261e3b68987026918a67218af11cae162c3144b3d87d62a6259dc0af08dd254e4eb89529673321c53a4b0388d61b2a4b5ce4b0d65250625888328bb312e42ec49318af634a2312cd7b0c4919e614186a70cf11fc64f18ae08e831d043f889308c8f191c4b589ac8ebb1d744a08b02966f015c10344d39cae2bc455384d28bbb10242ee41419c9a39840a0471f8b161c7a59acd91109e363a599c023004222b20ccc197033213fa0cec19b033a13fa00cc019003622b2269c58b0dd1117e57b8aa11002134a18dc45f063524c6498822896631e4c140454990e629442a4433b8f660cea597c18b08592cb65798acb083a17ea58bce61134d2c5653d8afe9537189c74f47359a622a6a192c3250e692c3606882ec960b170435049a7947226b2294c529134d2aa65538798924f392c49349dd945e29ea109c213040d249e49389dc9213294450047d99212244c2fc447588ea1f624fbcaf111b62b82278caf709e2177c4bd867491b32bc41bb84b7155121764f185fe8ce3236433847998dd21e644fb455d9d6621742ae4aff854e2632315cd671585128631584a08eab04a43aa4afd8b523aac757442b86a603fc4b2804b0855144657885af0a2117be1d084bb0bdd2bae4e08d671539229672588a48b37166c5794759863a25522c1ce4d0b0518ae3158758930f06144a3c407130d20d606289468e5b034439642e785d62d1c1734671916619c20ffc837114e07fc41a469d8352165c34e49419e5e290c79848ad928222b2515c5851132344a4c7c3770c3e12dc4c749fb9a4e27ea4eec6e913ee25ae4ee8e60846308c41404055838a015201dc94f136100ae01d802a8f0f1e1c4b54075825601d24e4c151145516162c28a471392249413b4ac394f626344468ab7854e280a0fecaef00c60c740fe4a9b948e1ce2544ca2d0e7129ae578836b07c1295e51b80bb1041294e57885d312512146577831d10a1292625b837708dd14461bb84b70a21237e4a788de9457151c0a788328a232bc42e9851105010d160318344943b22fc4eb89049427085410283e502fe015c1f547e995e227c43f44a039af628b2418c8911061280634289e111fd13e625d84f893ff16c43ff427f84fe291c4e48925152927ee4e58d31139222646898a94854718cc5178d130ba20a8a43ec63b10f913962728af281a7272c06949f79cfa27fa4d6ce7d1401194673e86508c8f39ec50045bf8b7e191a493c5bf1ccd16f62de8646914b16f473343639b360d8a446cd9b14390d261a48d7290df0d246ba400b8692002a195c32b1ae51f561958d748d930cac005458f8faa163a319c7d51ae116164d6858485af26b4319427f85ae161213cc9c7114908b61168af684eb09e413a827f087e236c38243878d920e1a2b8c80d0ae11ad656586b48ef71df4446886f10d9102e3bd840a916325bc4584923924e2bba2e3c5c715e5219e4338af28c472bac57b44f1961a2bda1caca9f0c450c5e1908316860f0c1c2784231872a08c2214c18d085123762038afe81b7) (ReplayFast.packedGroup 6 0x296c332850f16820d725a4ceaf16912d363e68b4296931f341d28b428bdf0e2c2f74b4394b61994287837d16831244595c7c91e1e1cda54dca9b092117be287857b0bdd2bfe1d18a9b939e15ea2a4c3490a912a26437854894f718144374a038e6a21ba4aec9dd111b2bfc501888c8e032ccc00c8240884325742108700935b2bc42c5865292b70b5c06987d5135a1ce2328c583153501ce1bb8aef0b760c7403184b700e50c6e18d895b0ca1050672b814094730e4c42c478f8b16269a359c58b0e3d13c6242831a88db1e3c23643618d420d8411c449b9ace0a8a193c3270c32126a0dbcaef036e1aca0d5c017035613c2302c2d70c0a1bd239ac9fb13961cd23e4cf390f91131e79b84c68af73cdc3e4450f9e7e143a28ac5150af51946328857a896712cc2bd46538a2a194a517c6510ca5195628a86548637194432a42178636085a4d6ca2f042d189e31389ac8f7f189c750471f94723a821a7c34f0e3d195e32b8aee85470a8c3df462b854618aa24ec01b09392016544859086ff0dfc64d876b063509ee402827a832b18d4595419183220652151c0d3054507f60698d290fa20a8c0fe8aee8d6f0e242ec420790fa17620feca7b0e7106960d28aee80e707f4103807307c504de6b381370f6e1ada236c46d0505147669d8d3d147a1472161c9cd05852bb650b80b091c72bdc3fd8aec8bef238c2fb434195e627341a04b3795ee2ad43fd85e481a7034c37a4b158726165c0d887a709b61e42343c09905ea1a1a412c94712f91af655087fb11062c543ab86bd04f625ec40f88250bc92c5e473896916752c5657b87fb0de20d52589c4e11625022e57989db15ee258c045494395de05fc4a1842c9627061411e80a69623392c58b4a1394262bba584cd8f13192b3657b8acb0de12b0e57b8aa10cea0f3a0d6c8db03592ade46d890895631bdc1b2405380a611ba523ceab090a1842315c62b0e7111b63b0846c8bcb2bdc52385e4955b2bdc4b78ab50c6a2c4c36b41ff829a07fa554c557147a28b253fc5af0b0129e63f28197108d19ce54b8a4d0ce52956059861f15591bae4f088db14022454375452d94a222cc2964a47977e177a17fc01903321dca10fcb3300320fdc17f85fd051e0a2c0b5821e892f125c1c74a3f8636360a294c9150a5128ae13d85df0c421eca3adcaf7079e17743ad4703880e2ac21bdc37b0c421c0a50bcc9b0b211b263688841114d06960d286c8902b261c1d141398a96121c18881391029279e49f8a16929322144a485a0930f12145424733909e1cca3a0c7b70e8125ae4518e9885ff006444f83f68267083417f8132893b007c011862c81970bd40d281ea813f027c15b849d0195259e30688f29183018438e47418e561d02323c2f51181036618e80d9168516e62dc83a286130c2443c81e881bf2bbc6b382d706561bd454e8d7b1ade360c6938d1304ee216c72c89b10e5e392c73080df0c8d2536579818d03061bdc2cf482b8162160a3ccc6e90f322ccc00c824113191cbe6b386f51ade349c5778d1304ee1cba06fc0df105628e2498c5910aad22f66b387e1145a155c39587b70fc920ae599819d14f108e63508ab706c505060a08e9e823702cc08d882d105608e2045c34701161902451c8bf14a225321d3cf37074d216e35087b70d420d8c39588271459211e6b387e10f5a28b439580b09063118c19f47ff8a0221ac2bf46878d0e0a023f8c7a703620e641cb8aba89a327c433889e111b613441aa47bf8e5e1efc58a878308e91c7e72b871f15e11f16790866486ab1dfc1aa430585ea0c123dfcaff0e5d00b657989e112ce00b23c2c14d0fe91cbe6bd8d83131a0d8456146f585ae28aa378caf712f2097a36bcaf712de2ad4477407d8502251c03e43a78b9e0e9a364c20f063a2cda241c09d0906112a13fc49111d505060a0827e8d670c7430446a58ebe1fd233cc96511fd198e18e81268caf085458483ea8c7f040c3b8844a8c7b0344208463b8a060152319c34d0509052624381490a9516e624a8610893712e42dc4497892e126c580406b80d62bd2316c6930f7e0a12302c7390fa5034e39c80d28bdf12441be45ab9e2a16aa2ecce5715e2162c32642499c8609221c5c38b0cc5173e42d86628b57216c794458f9d6a3b1a2bdceb30cad15c6364863e8017002c31f455d8c7618fa2a8c6c90c791526005863c8a3718ec31e450f9ed218b2263cf69098d12467b484908a1b2b2c57b44f1801e28fa260c5ad0b9d09ee37986d684eb09ec13a44998c5e143a0cac1950ae101561cf805488eb0c6c2c7439187221812214c6ff0851117e55484d28637161431942df81220a02161c6f10cf1034e0698a46853b12cc32a427f9c8625aa125c517152a1bd469442499c961acc74f41d784b6214a0d6c9e1108d01ae579806b15f5030e52a857c8147129c4b9406b85f601ac27084df117a0c7403a8af71002138c5798acb15ea2a844b4869f08121db40368b4b0b62236c05187f1050a05fc3ff805d0132239a051c06b15ee20045798acb0d3e102427084df117a0c745a58499014612ec4c840a390ea01b403584e109be22f418e8b4b15ee200457a8aa109c62b2c4b4869f159e25ec4bc86ab0dea06b43e2886c805b236c4f085f908ea00b41f5406b814616c40de8af515e62bdc565806b018615fc068831d00ea)) (q (ReplayFast.packedGroup 6 0xa0c3708ab106ca0bdc3d889b910fe06c41d788ff065e13bc19082cd0b2a16240ef8aaa810b2bc472b862909a2236c1dd89b1190e283c53a8f31143202121e9c81f13520f4a133c8830a4109764eb86cd13861b6c273424d95ee2bcc57a8a51177a2a840158aef0dca075c55a87fb158a2b043ab8293117609342f1825d1476099c33e87690da6229c4ca89ed0df5075e5798af7159636942e08d7b15ea294431a802b1a4e3c8421b86831e1e326c06889fb1406141c575894f03ae3a644eb88bf12a61b3447d8af10742255c24541d79c8600ac57787df0d0613fc5288ecd15e6075c72c88db079606b4347860711fe04c44f188a083af00ac693800b08b216f4755848513d226c43748a47074609a40eb87e4891716bc1bb892a886f2bcc57a8af71e421214721802b1a4e17046bd800b1596369422c8aef0dca2a845de8a510eae174476682930f5a22ec78785e304ba099c342867d190e1da437a8a7b15d6253c2de84371d3202744c68a75143110de4eb86c11311102e18d8eab075a09a400c85b887df2054134434f869e1efa1f4c3ef10650eb675589a70a2a09a452383a285fb20fc17b87f485a33aac2428a1e84eb0e8c134c8af04fd098e068875884bf16542c4848b0a9617ba11dca8515fa163a01dcaeb007507d605087c70bfa18fa0d2c98d0139055e57b896f166d027675589e9124e2d0a039c4510c4227e2035c5830c4d00ae5798af70ff600ac068831d037a01ac57a8aad05c100ae035835901a20c740de806b005607043c98b24805701ac766871b0c5e18c40158af5034a1ce417d8f211e1e01cc72b8af11a5217046bd800b090a3aac0688da51c86162c16b84590c9a1f4c3ea8aeb129e26c432988af013a01ac38d863513ae055c11d409d9d3218a42638a470e860e8c4c6827f14320274689827682af2bd457b87fb0de22a844b188ed13ae10dc5598aaf02cd01ce2db81bd0056034418e81271246214425b806315ee1fec0358af5154218241bb81570c4211bc05785d307c601cc2748409029e14cc271879105c1055e18e84b709820ddc0de860912462144068812700c616dc57b83cf09c628240ab862f11de284c20e8703052a174c14083e306ce13a20abc31d096e13040de86090b6e1cb417282fd14261c0a015c02b15e5011e54088670b3d00ae57b806b0e361fec0158aad15e900ae03581570e3618d457b87fb008e1d9c12f84b706ee2bd4550802b09c62c5a015caf7037a0344035831d07d216c403187fb0e3618d40938af5096e18bc3188b570c1a1d2413a85b1037a0ddc0fa88c304c609a4065855b073a00ac316427584121e6c4ff820d04221dc44e4425b95ee2ad4471415780d606f417b872d0c6a011c57b87fb02ae138c34f840b083a0a5406c88e682af06f418e804700c6062403582f70e5a18bc06882e7096e13042d8826904b608f411f85d309aa16040ab80750eb226cc1f585430e9d06262d8817f01721e6a056c92705a22632042ca3116a5011e57b87fb008e06f403582f70e5a2ab457a40478b62097c068831d037a01ac13a871b07d2011c04289770312187c059872300ba069c24e8573026a130a042c2751a260cb46bd85c10ae201ac76680d1063a0fa42428eab1cae2bc4790825f1d323694721858b0b0a116432687d515d627a44a78629148e0e8c12d83a510a63c3c13f8075090d011e17d80d1037a295c25381c110421e4c0238049010a26641408947015909d6035835901a20c740de806b04ea07043c98b2484eb097c13a82f71d9a18bc31886350b8235ec57b87fb090a3aac72b8af11e423a64068831d0ed601ac6d28e4305ae236c2c5857108b219344f48af51e1e1bc44578c9b00ea027413f83a3148e18a44a786e70faa034c643886706a9027652888db1e5e1cf424387730a860af404e893d0d0606b433c42d18b0a1b7a13ac0d1063a06f403582e082cf1d5c1a388db05a222fc4e989eb04ea07dc1e9816684bf2bdc552896301a20c7403582fb0e360fa43fd86350c6218bc3c888ef09c6188436b86f313361fbc5788ab30a120eb44eb8af712c6236c4e98aa5068e2bd421b825f0eae27ac45f82d10f4607dc13a81668a13275c11d43ad8b6218840e080490f260eb433582810a860614298423b95ee258c552806b0e3606f406882fb0ff61e4427188ef0c420c741f486d70de62bd464382d70c6218bc11d8d7b0b8215c468985850faa2bac4cd87ef1b4a253c35b8e5715e2121475585b11e423b343b58c9b147e263455389ad1e1e22bc425806b01a20bec38d831d07d206f42b385091626098c11f8a6f035e2092425c8590afa390c2e2858b11b61d0c36689a70ee623aa412ca99050108ee17d80d1109625dc391854304751fbe3c08767096e05fc04488248de72bdc552806b0e361fec4b1863511de18843c884e316ae2bc44ed86f30dee1fbc57a4b578b6218bc31880d106ee14cc2a1875896ab36944c64b5389e222bc514881504fd2d460b2828e8b9f0bd40d882e884ff273c2e7827e898f121475589a7148e0e8c1d28a29098d26b672b8aa71359276e4ed8963068d2d3e514870101612d261d18a2916910e2e2d5838a968722bc4754a9b931a2a9a475c661148e143c1d18a9b11d5131e75787cd168618d45a0438b871609fe2bd84c704fd235e43a88d68bdf1f342d585ee9683) (ReplayFast.packedGroup 6 0x326c04486a1136218a42638a470e860e8c2ab861d0fc209a4787407395ee1fec0428af315ea1bc40298af10b16395c721802b1a4e17046bd800b14f62704322864d01a21dac46d8f2105f612147558ecd15de36944a789b10ca601cc74c8629098e291c3a183a3131a326c4fd8089190e278426e83551a2609dc50c87e104d23c3a044cc9b13f6349c5778a75045501ce2428eab15e2162c72b8e431a4e17046bd800b14f62704322864d129e26c432987fb15e61bc4550876b11b63b3457789d7117e258c4768405011617fc4e9862115662abc5048c9b190e266c25d816713f61f441158d13131a1d0c4d38a4707460e945a087cd1d5e1c7c1c2849316421aa44be8a4d14661dd2029caf70ff60bec0428e4315e600ac57783770ed603443b384b700e6009457a8aa10de2014c04488d712f628aa044c377004a2bbc3c382711d321fec25b825b11221ac46898f211a4e17046bd800b090a3b34643899b0dea29ec2438aeb0c8a3c3c64d8a3f0d4216f404e85570c3a2c844138a6f108209ec3c0846f0316297a039c4b70ece0ddc7908af70ff600ac69385c11af6002c2428eab010a390c7668af315de369422c8c9b13f6280c575894f0b7a2bd43788f0f04b602244f082671d3227a4039809d04d226341d18a470132239c0ce87fb1c86236c4708e5913621ba453188ad099e04743bc419d89ba0674591801914321ba454a89b11a260d5472c419d86ee099c74c8af313c21fec25b825b0de213740ce86210ef225f420489470532011a0cecaf313c2390c56187cf0cf61bdc0d289fb1af6349c5778b3303320674531822907361b0c50c88a7152a087468988830e41069637489b10a523962044c08515ee1fec1bb84b715ea096c7878e430056349c2e08d7b0016369422c8c9b140627ec575894f0b7a1d9c068876b1e420bec2428ecd15e62bbc643899b14ea069425b837712c623b434f86210f021de4237897d083e251c20c808901f6041c17341a5890e08ac74c81a484f718843a48a69114d09c63fd8af311da225c310833a80a7138c473896900a62372136ca6f04f104763108ac280e712dc06887fb00562bbc24387e50256016442084bf1076047447380b500e6229a133c7fb15e6258c476894d0c420f6c3d9827a84b702ac42f8990845728fc3c18a1884471dac2c841af8f820b8a0d6ce4315e2395c2c5826c810b021431a8af315ee2b2c06884c481fb18d412188650a0d021604281b10056349c2e08d7b00160bec6898af50c6a390c7668af315de2bdc5658bbd0ff63c846d2845904e22bc472b858b11b6161413b864d10de2bac4a789b1035e2ad4364825b13e2099c3f483cb09c616cc5c880fd1e1e15fc2078a1d035a165439880d105e20ebc1908e99143218a44c6874316a61f942a584a30cd106be1388e571c862bcc57b8acb1b4a00ac69380851a262bc42c2886f15d6253c4d8858b0b8235ec00584590c9a09dc57a8f211d9a2bbc0d7873d0e3228644c68743075a3c3a0d7c27115e200ac5798af71596021457a81b105f618d457780d1075e08ac11185c504fa137c0d7427d95ea00ac5778af3010a0bec0d88af704e22bc4068863515960ebc11582230b8a084c0d7c2fb04fa06bc55d422b810a2bcc57b8acb04e22bc42c58e430056349c2e08d7b0016369422c8e570c9a3aac689858510de2bac4a789b1090a194c13b8af51e423b3474c8629098e291c3a183a3131a3c3c50c87e104d1088e31a811311b61fec5508ac515822ef44eb88bf0d9a2874519835f0a4624ec36389891356088c11585c9114e29c427d87e7000e19bc3358775020e2afa109c21315c6039c01c427195e62bdc5658bbd04e218d40d88af50b5e096c2718577073e0e7455d427195e62bd41bb8af70ff62a845de827109c6138426f892f096e1b8c057846e84e318d40d88af30b5e15dc1ce839f15ee2b2c55d426d8e860eb2133c02b15de1d7c06882fc84bb266c3b9424d8b06194427883ee810b02145798af715960d62042c0850c6a2bcc0158aef15ee2b2c3fd824d0daa0c8c1d7424d9d56390c0158d27010a2cd46bd800b15e62bdc5658da508b22bd45778f210e7a174431a8ecd090a3c3c64d89fb14062bac4a785bd049a03443fd82f700562bbc3af8377096e06c417e811306f509365788e570b1626c41d686530e8609a44c683a31432184453a86e912d6321a0ebc5af0b0d065e2d782e4810b2bcc57b8acb010a18d43d5408580562bbc57b87fb010a065c55a86c8832f2bcc5de802b15de2bd437281971386176c27341979c86349c2e08d7b00162b2c6d284590eae2a843fd8267190e29ec37a8aeb129e16f442082f7032e2b1452885d11d9a3c3c7908a7501a228644c681d71d32275c45f8a1d0d8e23342f1827104da0f4a0ebc485013a1dcc4cd40859c8600ac69385c11af6002c5798af71596369422c8aef15ea1b943fd8ac515822ef452885d11d9a13fc0eb8ab5049a3c3c12d8f21140e326c4fd8a0315d6253c2de825d1d3202145798af514a2097474c8e430056349c2e08d7b0016369422c8c9b140627ec575894f0b7a096c2718f2115de174431a832f10aa1b4c64388a714ea211450c898d114a249c0688a511c863b3457988530fca2d4c3a18e5911b60eec23581b10ece093c440432f81a200ac57787df0d0629443ab863509ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae20fecaf31596026c18e876b11b616c40de802b1ace07f45798acb0056026404d831d01a21dac6b382d706561b9435a841d190e326c568807501a604c454e80db0d421b7c6bd832500da13e20fecd290652062c266841d1006321c64d8a7503fa256c1bd423b8b62138440e411b81a22ad404d8621063a049c03a8063063a16c40de8b130c5a1d9c4a3876c81b72cd43958a2707961a0c3ef8a64813700ac00380a1156a121474c8ecd05ee359c790862115de349c2e885490692326c3b580d113f62a7404d8e430c8a036c6438a7513ba08e42de811b06ee16bc25b898f08de0c5c7878d7b0156164411d80d101420bdc243873b094612a409c423b813a25742ab8da51b1e3644448877d0f86208c49a86888237026c55a8ecd000e2bbc2e88c9b13f6036c643802b1ace349c1a48a9d14ea277411c8af51d323aac2428e430a9219142de89e90b162bcc7908ab3174e395c31489b10c22131c1d1874312ba369456588910efa0094436827b0ef621ec3ae8f0f04d1036e57a802b1ace326c4fd8af315de1ad41ac8d7b0dbe349c1a48a9d1b4a253c04d89e10efe152472186450b16046c55a8007090a3a647668eab1e421b94528852d05f21074540898d008e1bac31a835c8137046c003809901a22bbc0508af305ee129c3c98af50f821b9404d86b50efe036c31a8af3083a13dc1d48a5110ce27840238675043622cc4858906813702643c987c1094e034405082f70f720d4c04d871d11ce0a040b0850506ae1c4c30085fd0762279456f85808237236c57940db894e034405082f707a6036c170400780560e1c57989d711b62bd452886cd06fa228c643834315de174416b88991a4e359c53a89dd000e0d7c5aa4007870e0d0c57989d711b62bd45288aef11460bdc4b180d1014210ac0988a1d127227ac45f8ab3155e001c55a8eab070e2bd45288af311b6275c366802b05ee228c4b180d1014210ac09584951c860b5c6b3832b0aa20d0c44c8a9d0c8a0df457785d1190e349c53a89dd0d4216f42c588a50ca61dac64d86e5143a3b3479084bb122a242c4888e570ad6046c3a188491af6269c6d285910c2202c41d18385074a1acc11d8eaf0c6a2d32003c5ff1582118c17f814d111e001c3d1435f8ed6326c57785d105ae22646938af311b6258c0158d6715662abc56585d51122274c643835f14ea20b441189dd06fd0df659a872b0e110d0e2d881bd15e6258c1c388db13ae03441be82f7156a2e9c310831d062e0d0c5798a87118e1bf437f8ad886871cb431a862f068617fc03a84bb15ea228c52880a113d610ac58e85430f36106456b4387870e0e6c31a87f087a7034417b87930e3a01ba1ddc78f01090e6e57a808b073603743ce423b8d6608ec1d183a505a22d021cdcaf312c6275c1a3438795e6258c5658af5174e188c5048a0714690dfe6bd8d9112610df654f8af486f7359c35087410471055e3148e5702ae18441b2c8bd04e90d7e57783f30efa20c21aece5702ad0d5650a86768687138c38b433b8ae215442e08d670655055e721864d02ad09c6025830304e224620f0c59700920782197c9a3134a199a04dc09b025203ea0d9c76b0366326c015849a85ff12f4528867e85fb134c49383931c8502a668980a885cb0c8c44882e685532c0447985990c2507be0f7874484fb1bfc35f427b91b627541544271968a0782133c37d0c6a0d72115c3110fe506be45c8651140a28a20cec1071631055e3a18af10b1627a431486111691036e321803f02120402020caf5140e18e2015c00b00920bec57b80db10022bcc565802b15de165c0d881af01a20e4c57a8acd154206743c384db162a055c20e85130fba0a5402041af95e200ac57780db11222bdc4008af31596009457a8787035e21d44368789083a27841a341af801603443ce415790e620045658a8f0d5d025e56f80fa80df23740d7404195e6055c57b8aa100160e4c25387fb0a4e099c2ee8621012e0ddc080806f008225ca06dc00b01b60e4c11586350362165c579815f15ea136c0ab852704ce18840578a4884cf239c53f40db81a22bd411586350056002c25382fb0092266457b8aa115e206c42cb8af30ff6055c3c980db15e22bbc35e856881b7295c46d856910ce1a1c14a80db0cea0a144b485dd0ed908ae06881b100161e9c1cc8397110108762718342834b2a1413a419d92c62a943fd8b1482cf1f5c080415f80be190a0a3cc87070d02a6054898c823b2bcc54085c681531dac23a408f8f923c8439b4085881606641d6400b8016021457a8af302ad01f657989f111b6275c4ac85fe80172bd4579811d15e2236c0058af7010a059c012879f1d32200405980d1063204843b58c9b03620bec16b802b1a4e29ec2a8858b1cae3c842428eab1c863b3457785c111221e1c0af86b1190e266c68982170c8a19344f480a9190e02cc06882fb15ee187c047837f164202840c38a6f00fa0a541ee878a81531a843148a470746028448786310c5e06747978f310a3e121c2a78147015106761348f0e82cf0d64005411d931e002a039ceab136212143a18a2f1e1e2bd404e82ff098d014e1d98a0a801700ac69385c11af6002c2428eab010a390c7668af315de2bdc3fd8f2100a62bc472b858b11b61dac53d89c10c8a193457a807311220094463815f0d623a646438d1313d2) (q (ReplayFast.packedGroup 6 0x239c28882e700de075c0418115062218bc4a8828907be1d6c0ac815282370e741cf871d12421e0400985730aea2062082c621156a001c5788377047603142e940cb8e7208e2062c4b7167502264f0896480d301a42718ab5000e2bc41bb86210b5e2b7425b80c50c422ad4003806915e62bc45398a71011103160188285015611ba044c39f00560e7438e83a101a212dc17b84e315ba1e041bb846f0142026457a80ab0ba6282450382850106011c39d89af0511021e06888b480d3138c0038af10c42075c06580c51a4e2ad42478b3314e629c4271800715e20ddc72c8eab1e4218842a68151029e2bd47878f311412281c2d7878119361dac1d584b7125618544fd8a031c860f7c238839f073a2a24087811500d20a6c5798ecd008e0a046bd8aeb190e021c32280890c9a2c9442188c71d3227a445786610a1e099c248857b139e0e8c52386e913620d8c5828d670b21032e271800715e20ddc31083a10b5e075c0a7892a818b138c0038af106ee18842768af10b760ddc0a78af100c612dc1ec40b386562a743738adb0fa50276021820f0195026e395866680e72bcc27b885d01ed00be021803d07d62092016c02b047a257a012c71d05bd001e55a862115e6001c68980250b16236c2c2802b05ee06c452b8e431a260cb46b3832b0aa22a74322816b0f76007c00d8f21014211ec6bd84870dbe1a842de8f0f036a0ddc2d78add09be07f401e871d052202dc062852a804b2bcc17b809b11b603440508af5004a04bc25884a308fa04d2012c621156a3c847668007005e2bbc04d8d130b0a349c13b802b1ace0cb41958a9d1c8615443228af51e1e00b43108ab5000e3c3c57a802b013200dc05080d10ed6326c04d8e431a260cb46b3832b0aa2161454e8645005e349c13b8af311b62bbc0d88ecd05ee3c844b189d7004a18d4565865d0f560b841788da5047a35ec190894f0dbe16f405c80731532137c08240738dc6395c4d8810b0a9606b44c6888d0a7e1472012caf313ae236c7218ecd0bfe0d1c25d80251b4a253c2de808b0c82321c4cd807311b63cc43b98487141a24f40f88a1c80e70a8c4be88a5035a10643ba8915163a1672016ce99023618c431a8037014212140688c9b05ee2e9c09083610b7a027401b802b014203443b58ecd05ee359c1ac898f063202cc44a80251cae00b428e814700e502766bd815706ee12dc092825b02fa04e44ba8aa90139049601b86310a9618d40158ab5013212140688d671e422e9c3108377096e263c3b3825b1af6239c36f885b03ae16f404e85430a8e0a14114805912ba04941678da482af3aac24289e91e1e2bd47218e570c5201cc5238364823700ac04c8037090a03442c58e4303620bdc6b38eab0bae35ec36f885b0b7a27a40ab83770b5e12dc3b3831711ce065c2778577002e08f44af858907a20bbc2fe89af0206046a0fec17b03d6029429541b5890a390c7668af31d56395c4d88653035a09a44c683a31b4a184456580250c521e7c74c40c181820a1a0c4c47d0946028446d82f701a204bc25881358996042c450893f009627842ce41219ace1b7c4ee8d7b112a147208dc8330ffd042e09784a302010416240847d0ffd02e645f81b1007a28cc47382130e39026e00381b10772059402482f7156a188406880a101321e4c25383b7133204042828887020a042c155402f81362ad4017823f0c4200dc58985b101a20c7418b884d05fd026e0178007047e2c4c2d881b105ee188426f88e7007a00dc18e8317034e06d42b2826104aa0d5443883eb04222b4444e87d6806f18bc183402f956a188424c8a6701a20c7403a85b1062e2c4c04c83eb15320a0456881a70ae62132003caf305ee1884050809b037a16c400384a70f2603440e0831d01320c5c38e8b250502239c24c81850f360584426813506a6141435a80ab10a60814090809f0d75001e57a809b0b6206f455a82f70c42034418e8099062e02e401b80b901360c7406885b1156a18840178af3159600ac0038ab50132026c18e80d10ed6046c16b8d670656154446d85b1037a121474c8ecd1d563c8414a800f002201740fe86290c220e8c0c4802b000e2ad404c809b063a03443b582d71ace0cac2a88af3090a3a647668eab1e421ad46438c9b15a201d40698129153a09ea0c4cd290652062c266841d1006321c64d8ad100ea29d4094895b04f500be0178375153224b403a83ea805f188404d85b1062e026418e80d115e6236c0de80a105ee0a0438e8299030a058411d84990f360de42a18777108600bc35a86bf12ca2cb2017caf315960344194802f00ca02ac214802d07ba0f3201bc4110e5a08f431780370b6205fc0c4872500ba2c9201bc84d006e1b945098a9915a10bfe568807516790be631a8acb0c1500de17b872d0c6a0344208823d15e6236c55a8621006e0c740688af3156a188420e8295164a2a6403a83ea806f00dc579852d008d00de4268099063a034417b866b006e2cf4568427b890e1adc78789e904d102e655a809b0b6200ac0038099063a034408d82d71ace0cac2a88af3037a121474c8ecd05ee3aac79084e109be239c787829500ba09ec56582f9063a3cbc79880b90a9a0ecc56842f983fa18a430883a304d227a435b8a9d0e7201b40d387d30ae634a417686e50d6a0f743b7427b80ba06f417b872d0ae6) (ReplayFast.packedGroup 6 0x34ec119807301a2214c15b8771000e18c44a285e480e7013457b825f03622c8c59083eb0056028417a8a3d1a7a34ec119822906de03440bb8d3d1a761ce457785d10a7a1cac0268af704be129c78781b10fc22bcc4f18e43124a00ac6b383490a923c8417a8e991a2608cc0398d7b000e1b9c2f2864508ae02b20bbc28b0bfa10543b886310c320bb40bb847882a32bdc0d884a30952052c3b8829f03ea17f40b181d1069a00b400380b50a062514453414b8b5a186418b4079894612a415b877110d6186418b4073894612a40158067061a0a7c31882ec809b0284015873915de0bd451e8d3d1a7608cc398825b00f22bdc02684a90946105457989e301a2114c5788af504be0a340d885af00e6028417a802b051a0adc3b887b50c620c12039c2290a7a00141b6873300e6019c0e340738362097c17a87b505ca1b44175830508a2031c31886d8809b2bd412d8af704be013401b81b100560bd403381c7014203440858079009a061c01e8946809b096c57b873915de00dc0d8802b04be3c3c3f089251ace0d242a480a11e420bd474c8d3d1a7608cc3988b231af6289c00387b50dce17946d2880f101a253c5798ecd01a2139c1c4830505d61bd431886df131a16fc02680490396390c1448a83114a17f4503806b0296011c0588c87142d013657984e7014228f45908073020203dc08584bb13e22534023851d15e219d410d82450bfa0ecc2a1804d06da054424b407995ee2bd412d87b506b201e20e3c2f51a7a34ec119851d061a18c4586407984b62bd412f82f5147a34f469d8233000e1ed42f2880f00f2146430085fd0cbe19d40d88275045901e657a825b0f6a097c39c8aef1a7a34ec0e380a105ea00ac1468af504b61ed451e8d3d1a7608cc03c82b708921dc431880d10609071e114853d0da21ce45778d3b05ea00ac0508289038e1cc4591828d0d12204469e8233164200dc1f5802b051a112441784a309560d34229850315e20bac17285af018e11440c58658845b34f469d823303620bd44a688a1045a0ba213ac7710c620ba212fc243000e179212dcaf312de2bda0b6c5fd051a05b4224424d960212b41ff8940847704a4131423792de2bda116c6310fad02b67218da5129e02b476685bd028d08164eb88db0bfd07c600381f083fb0bdc31e41f188aa177a0edc4af0c35075e57884b70fb506ee2818947004906d65288952802b005457b4171829a1a9200acacb0c6a06c400b8011002a046c0b84181800626320bcc18102f207d20b8c1b10c6a2bd4068860b075e06ec2bc8589002e00540b88d2706420bc464d8af1006e004446d81b503ae26d454a8a751a26321c4a388a30d9611ac0fa41d795e2162c7668da50056359c64d89cb065618d430589fb153a253c0d880d1080235ec36f820715de0ebc19082f115ea005472b80371e1e2b14560801702e215e47218589136206d44f889ef1d5612140c4865312ea1404457898d059a1d0c35489a7145a291c05883a3070a1efc757825e8377005400888e6836b06c431a85790b122b8c00b801502e22bc446d802b0c1603440038aef01fa0ebc190803701420bec5de8ac5158200040da89b903761f0c540870b0ec21e1447f41bb802e00540b881b10af20ebc01580d106420bc457a8af101420bec1b381890a0217f444f88530d1a0a1a0dac0a10ec617cc46a89d713c2259427a87d703b617f4143889f02da0d3422141ad8a02079a0bac00d002a2b1a0adcd7b144e1d4a065cd67019502a66b3872f054e02a20acc5a30b01055e3af884f1071055657881090252106a0a9c5b30aed05460848710818f031c0b18175160104e609c8af680d701ac126414f8b161ba20a3ceab148e12144f482748273001c327413595ee2a7c3de88ca824b2bdc405800712c62b2c2f240b78b2e1a2a049c0b701260a3a05dc0bb13bd02fe2db817f06ee239c3cd84fd017e0a3a090caf30017002c271812100560bdc2d7837709fa0a3c049822c82430b4c16c800b09c616bc2bb839f073a1c72082c67512f61792005cacb000e202c572800b15de2244050802b05ee02f450882d9046a08f4169823f12f225ec3558105083a0a5408dc8e7032d0416003876101822742062c0b701260a1a060c1731201002e579802b05ee02840bf85bb06ee002c27184fd085a02fc148823f047a0b64213400b86ee202c0158acb05ee002c050817f0b7608dc41a852f09c2137c0058acb101608dc2dd802b014205fc05e8083059608fc0dd408381760302005c377005605fc2dd892d0a56002c5658af28017138c050880b000e2b9417b8834800f03140058ab5000e2bc41bb8621096e0264082846f015616bc473808312550416578805906790316003800d001e0044288408395ba29640eb406f87fa0fc42f5400b95e6001c578800b0c6a2b2c1cf839d0e3a0bdc034c0d100dd002e57a800715e20e7c1ce802b0e3a001c578839f156a0ddc310800b018a2482005c00b020a2bbc0038af1073a0e7c1d0818b05ee2ad4068806915e60284448800715e216bc1bb8ba70c4212dc4c78099062e11bc3e088e70a2202d456e81d7010611444a8828905220ac42ee875b0c0226bc3b681030e7e056c0aa830910161392005c00715e20e741cf83930b5e01a45798ab506ee2e9c310800b01420bdc38e811b096e026418b80d108de))) (q (ReplayFast.packedGroup 6 0x138c00385e681530bdc05081bd13c6278456a8063009d022e0de80a9000e1024164808b102e1c72054c4d909be230a045c1bd15ea2bcc4bd8bbd00f6028417b802b08120a5403080550cea2b943cb828700ee0a14027c0a105ee00ac0bf80830b6e0822005c00b177a2bca005c00b12de2bca005c04f15e62bc400581bd03fa2bc411e823f1186174c1b881d680e316dc47384fc809f00ac05082f715e202dc027807b15e625ec20480a900f602741f5803715e216dc0de80a1081208f411f82591186174c22483710ab6030c251889f055e01c404588b08153183c17b802b01420a242fe809d07d62bc405680a901c2098a054caf1013a0a141b582f70056028414485fd15ea25441f580370b6e06f457980a908f2188409f80d7073a0d9c1a68a6b09c605e40fa8139018e18c419a40d795e20a5406c8280816f0a4411e823f1186174c1b881d6815b00dc0de82af00e2185c054c4af011712d402dc8f30359013e579897b12f200ac03d80a105ee02a4027807b0812016c05480b7037a146412c813903f9016e14a8af115e6028417b802b051202b411f871d01de067c0eb404f809e146457a86750115013e1448af508122bcc20e8299009e2bc411f85d30b6e028431784a90d8a2c1c22280eb018618ec38e404f8dca2bc414c823f0ba616dc0de82f70812013c11d80c2809f001c1218af100b622241fa804f07f2119410182c905960b1c187818b05761fd2061c0a115e20fac14284470ab6230416e40b985a20e2a05bcaf315e201ec20484e3015a138c054825902ba2bc449480d90ba502b614a85b7037a028417b802b051208f411f871d0ba613640f1824f01860b5423585370662278c56a40a98056028417b8291047a08fc529408b800e11542f3408795e2162c72b8e431d5626c4242865280f7258c579402f95e600bc03d8acb15ed01ee57b81b100f602b406b80870dc613840564087815a035c0548e99010e36940158d67124a0d24578808b15de17446898585153a253c3148e431cae26c4766854908b2162c326802f15ea1f840d887310c6a2c8c05b88ab1e1e08d46bd8a270dbe26343a180b881af00bc078801481733c845a940ad810e390c492802b1ace15246d28459015a2bc42c58e570c9a00bc054808b15de174474c8d130e620d2431a8b231e423b342c28a9d129e26c431480b90e860344262815a81732bd43f08b531e1d02de0d8802f0c6a003c55d40ad805e06c431a807b032e003c00b8aba8153021c4eb808b15de174401781b100f62ef45628ac1147a34f469d823305ee18d457a80a1153e02b40548a071412034428382e1098a08f40cb8af111b602e419080b7059a1dc401b8166816f22fc4eb8d3d1a761f9c3f586a909d610fc1978a1d1206262457181f7119102a657a8a9f01a202a2056caf5153e06c403d84e30152035447340a9805e03f400383ce81172bdc017808b15962bca045c02f0c6a182a043c1b1005e18d404380b70ba214945774087836200bc5798af7159601ec1db802f0c6a1e9a03dc02f0c6a004c0ba40798cba2bda039c2f915ed00be57a802f00e62bcc092835880e700bc3f0802b1ace24941a4873915de1744689807315e2161454e8ecd15e6395c3988b231af6289c092808b0dbe36946438f210d4226341038c9b154e088c05888b91e1e01f41dd4073805e01cc57b86ed009a2bd2039caf500f201cc0178af7153e178457989d7140e01ec06b88e103e101ee591873915de1744017807300f234ec579807b0c5e18c40158af703622a7c2f084e30b5e28e405082f50e621c6427989251ace0d243f085e51e422c841238e430a92275c22b8da508b23c3c04384db039a0a4414481690a3a074c085408795ee275c22b8da5117e390c5048a071d9a00ac6b38d130742166c2ff804703f6326c28b8c870cea1dac1ac8217015206fc6bd894f0b7e22944818a27100a24540588e5901be160c4ec86550f7e069203dcaf703622bd454f85e50bc2138c2d7857713ae0e8422b80d7061501e6017844e80e7001c57b4067923e04f41ca404d84be2bda017c07315ea2bdc03c840904be34ec017840905ea03444788087000e25340e5869508aa281c541402f809a02845918b2107d601cc57a8af700f2102412f84070fc23c3c39c8aef0ba200dc0d889250056359c1a485491e420bd474c8a3d1a2634f469d8233045214f439580d100f6034401b81b101420bd45908067030e187c487802f0c62042c28e407b9af6001c3738695101625146d28631129e0e240568049071a09342fe871280f301340398079006e2c8c59083eb014211242fe8229089604ec03d413f8cea080203dcb2316420fac3b686191282147203cc73915de0134039807901422c8c59083eb089611242fe8af515e600dc0158a3d1a7a34ec1198021144604fc01e81d30396052c23585fd006e06c417a823d09c20a3c239807b00e2185c0ed8af1126e267c4f080d10875052e0dd84df01ce160443585af03122bc209fc07305ea021a03ccb2316420fac05085d103620bd40248539016e25cc281899880e72bd40398409027e013439c8aef16462c841f58a3d1a7a34ec119873100f208a4002836f0e660544318877102c6185209fc14b09522c8c59083eb147a34f469d82330ee207d42fe860d082604fc429822880e72bdc0d88a3d1a7a) (q (ReplayFast.packedGroup 6 0x1c28685e50812031c46d807f00ce00ac046850d09c604e457a8417000e17940ae8151081206a41818077050a02a4349817f02d617142af81eb04e2204c51986ab0b9628940e58a4e818f2bc40908991050902be4f18abc81232bd403f80670122143406781a7028a15940e087290151024620b80070a1a1794204802b01420c0c41e87f7018e03ac38e407790a601dc39480eb10d1019e015808d0a1a138c09c8af515f6105c00385e5081202840d4830308fe06ec48b855b00ce05bc08b81c10946185423b80af0502069c01e856503ca069c2b9832712cd0236046895e80ff2bd457d8417000e14342f28409014206a4181805300fe11fc0dd89170ab611240b7846b022e128c30a809102ca037c30c861481bf07044e38477016a02bc14086e3052a069c02e803d15e208041d080df0bf227d407183a1000e17142b181ff1209038e0f2860d11e5024620b80070a1a17942048afb0c2a00ac050830300a60a1c0b180910c3223ca048c1a9060607ac0f482710b8a116c51983a103ad01fe01580a10606097c57a8afb082e001c28685e5081206a41818853026601fc15b8b0700ee05bc25185a70122102425c8990812323cc02d850103ca059412a857d007a038c048870c84bf0a140bf88350f35070625b89f683730b4404740538a1a001c20b8af50bca0bb405084a70f26097c57a8793082e001c28685e500a6065414c81c101320a02029c417000e143457a85e5024a1e4c253802b01420bb420482f703820bbc57a88d90a1a0c7420b80070bca05740a886a70b620bb428c8ae5027e138c06c88e50372076c0de82c301a2250c02941b991b20c740e082f70f26129c05080f5009622dc16d80650372026414042ef8a760bba12fc11f04be0124181816b01850bbe177871d01790bbe068850485db129c20480e1163d0ba61648aba85cb269c10442df80be251a020c04115ed0b762fb8af685b319cc57b42d5929a2bda169cae915ed0b3e2068af6859b2ef457b429b905e112423589e30661082618d829a83370ef4495413794b619945958208813704dc0cd809a826f321c64d8d2709ae04dc41342cb9ace1b7c133895d1b1e364459187310d110b261ce801481531a4c05442c79362359c4ee8799148d023e2d587c5011e082215dc48b15e108d66b38805046a1d0c5a781408563045c09d83de855f35ec6938aef15d61b9c52087d28557034433142a9924e0a72153c5030545026e6938aef09ae026c05842a38142129c08042a195e20e1435982d0853f395c5538ecd15e2390c2c5807d053d091e75584d3148e12cc1234201800e0414100429f9622093a14dce99090a0a72146c6df04cd0a2e18e807084f7359c12082a10c4905164f189e10d45050e0a28143055109d6204848284cf155c0178a2c84c7031441a842c82df0284183816f0952112212fc30302ca215a12dc3cb0c6d083e181820f1495093e0438a47048f22bc33082468497326c125424795fe082210dc6e916a501a617b8068842729441094175847a00ac10d4013802605d2104c2090a1d07de00381f682ab04340aa404795e6011c57b42458efa11b209fc007027e2bda012c503004908161028af280cf02840338af6846b18ac10b423385ee295a100c007040108b6204822c84570bdc11541af847e21da065c02b019505060d78140846300ac23d422d88d625fc22642298056359c16b832a84472a7443e88de84370bd45a842179a4e2bbc3e8849a8413124413342039a5200ac4b841fb9a5200ac6b3834880c3018457b404f809e2bda005c00b15ed04860908af6820b041457b41f183e22bda003c00715ed07de2108af683db0d0457b41e38ce22bda0edc6b515ed074e34c8af683a30c0457b41cd90ce2bda0e5c9d115ed071e58d8af683771e5c57b419183222bda0d6c94515ed06963728af6833f10c457b41958fc62bda0c4c89715ed061e3bb8af682f315ac57b4177899a2bda0b4c45315ed00260048af682cf115457b415d92f22bda0adca0715ed05464bd8af6829f29dc57b414b94da2bda09ec80d15ed03c653e8af681df203c57b40e192c62bda06fca9715ed03665048af681af2b1457b40c995822bda063c0bd0ac1030e43489848173294405c405195de1d7c02840bf825e2a2a05cc68308b502de06e8a810256206a056c50103d902a618181a90a162a8a045c0a1094e2c2c0e0871c80f7326c3b580d280e3034403a406181a2013e06c8af3177a013c53e8a6d027206f412181fc809f013c11e860e809f16dc0de8af515e625ec5de802b01420bdc20485d3015a013c3c98230809f001c2e985b7037a2bd4579897b12de2ef4005807b05ee1024045846b016e0b6416486310c5e369402785190bfa065409f84e309b62b2429b843b0fae1622027c46b15e6236c721802b01420bdc14380a9091224dc49e80b9037a013c03083d500e102e639982351af60b5c19d84590056359c19580070b6e06f478784851d563b340508e99005e3644373894f0b7a27a445780b9114e02d41a240b99a521f4c36f8923131a0324452814f148e0e8c05c85b7037a170c46180eb0af902e632b8277089228b425180b10a96194405c40b7811606f426c80eb118502b6147828912a202b4003813f15ca0a5405f84e305022b24220834d08d610cc29b873b130610ea056c2310722) (ReplayFast.packedGroup 6 0x390c2de89e900a61f2c18e828b037a028420481af1e4216c4473805b0ba608ec031834b0c59016e2c58da51cae016c30140539d323aac2428da50056359c64d89cb0656321c3b580d310fa2a744a780070f26390c2de89e90b16182c3178631063a0a2c6bd86df05ee3c8403a828b0252121c3c9831d014206bc74c8f2111ce150c3cd8a93016a0d14314805280eb25543358e5700b61672038c2170b2216fc4f480711d32369438e87931c86162c4528081127a24dc44280b10b063c84263407191ce3c8403680a1081206bc17b84a705da1e4c40380670a0a1f040b0406d8b16390c04088a5127a24dc26388851055016e4d8893d098e289c51840319a4e03844ce803080a73c3c0a34031805a03443b58f210056359c1a481bf0096028474c8d7b05ee00bc6d28c8701ea1d543358605094e04ac54e86df10fa326c59c8ecd1c86121c4a7888d0cfa0e042de88a51a26289c2ac8f0f00d500b6286805315de2bd420b802d0062001c4488afb05ee1794204815102ba0284355805b052a1bfc47288b710da03440d7804b0e2a042c33580f711ce04ac1d9812d13c612a41f5876d06de2b8430c860d04f2150c4358b2e80b72bd420b850d00b6001c2f2815100a62bbc0ae86ab0056028420482f7112200b409f8105149e146412281910be21d840b98a211072088419f866d0a7a09c40f088db04b5016e015841715ea014c577850d000e17940a8815d0d56016c57a84170a1a001c2f2815100a62bbc0ae86ab08122bec17b8891006200b437f88e5116e21b4068804b0e2a19ac30f831e80b7041402d8a4e80cf2b4c59840318056105c57a805315de1434018815102ba1aac0508231000e224417b80670dfe065457c85f10ec22b940604067806200b420b8af502ba014c57781510d56224428680d110da0bdc00380a1036205ac01b80670a3217f4572820109c6239445b804b0f461c5458e817b03d6128c052822512d9019e0b5805315de08c4018815d02a21aac28681b1082e2244436802d05ee001c0508083050e0ad446d88390ec2293c45b87a31231016e00385f115ca246a018caf5082e143400385e4805b2bc420b8af500a62bbc286805b000e224457d81210bca263c204815102ba12dc1bb86ab01a20bdc033809900620a541c088e700da02840038175005a06ac0c5883904f21a2421188d480632bd457d805315de105c28680070bca05740a88af1096e0ddc448809900560bdc0508409131e16bc141813f05321d8428c85d3107209e401882b880db2bc41bb84b70b5e14442e983670c95019e286805315de105c57a80070bca2bec17b815d0812224437c88430ec209b202dcaf1082e2bd428684b7000e2bec2f284091321015e2f28af480a72bd402b8417000e14342f2815102ba1a9c57d840900a629440d4805b0df2076c43c89e105b20c740e0886d0ff201c42a989911126222c4be82850c2e11a430f80b500ce2adc29a893f029a1f6421f846b071e1ebc21482c3045e2bdc57a8a510cea2a4452185ec80cf034457881b71695016e57d805b03520c0c2d88057082e001c28685e502a205743538afb024a10240298a510142236c033807500a6236c0d4830314a2028428686ff085219f418e806507ca075407a89e300d901d657c8a4f15ca05dc0c8818b1026075410580f502de20bc41e84a308d602e43a282bd063a2b3c30c860d0ff9016e02d818509c206aa02dcaf112520e74434805a80db1f6447f4067882e001c28685e5034a09f4527405780da015a02dc30315e2294c0908a6f096e1c0a02bc057024a2bd202bc417000e143474c80a115ea179457d840902a23c3c033851915ca04fc79084e3052a015c04c87951af601d40d1828114a601fc25c84b10382278c03b83750b6218042fe81a904e613f402d83eb026618cc169407790a6121c03b407f8056359c689832d0656146c0298e4315ea2bec20b850d000e019c04c8ae509c6179420481510a3204fc74c80a11e1e3c8402b80750346294c2c28a9d0c8a0a543ca8d7b0dbe0a041ba85b10c0217f40d487391d9a2644243807704e613f418e83eb050a13041b4834d0ba6113432484a300b6092c0be80cb145a25d42ab824680ef00ac6b38d13065a0cac28d80531c86161454e86450dbe0a540d1828101423a641818ecd1b1e0a44350816b0b7a0a141b485d3048e092c13340758c0217f40d4825904c201d418e84c100ee04b4097805a80ef01d442988e1098201dc106821104161a4c47981f50ee204ec419407780ea214c2d880a103520c0c0f581e9066e17142c48501020607d43b888330c2e11ac09d8a33151a18b4087896480eb06a418184b9096223cc02d83150fe5015e02988e103523b34689850d06aa04ac02b820f0cee02bc2e2816504e609840e08d8f14aa35ec03a802b1ace0cb4195851b1c861b9c32282950b0a24fc12586df10762414065828d050211ac50785bd124e205c798824e80eb294c06685f480cf2bd420b80070a1a179420481a90606019c02183550256083c2e285890b2a059403b805300fe143405080af0382015c074808d00a619dc18188db127e01d433f846b10c5023657885b70ece0f5c04c828080ff19dc021801d00360284181871301862ae423580e501ce075c46d89e680ef034433540678a1a02440e0809100fe019c57a8afb082e)))) (q (q (ReplayFast.packedGroup 6 0x21ac031853701e608b2031c06313c6167445485cd0a82151414285ed057a26443a883cb1051018e0508b2714c204340ce4061852a0264540877f13c2252c5008ae100ca2644038404f80162bbc57980e11d3205440ae84090056359c6bd804f05da2bd402d86e1034a293c64d803113f6090c36f802d01a20bdc17383210622129c01580a11b4a00dc48688d5043e1dfc12086e91cb22a6a02dc0d1094e028417b81b10092235411989990145013e57980e11d32390c493800b1a4e2bbc015802d1b4a359c6bd80190dbe0b2c4c68b350e561c0437489b11cb209dc1e58d1315ea2adc59c40198016326c4fd400b95e6038474c802d1b4a08dc0158d671af606f40318e43193603440fe89cb0656002c57981bd005a07f41218af500320b340a8815d0dc2069402d8a4e801734a439a8aeb0dbe253c0058a470c52249c027898d04aa363a005cf0f1d9a2bcc11b8eab01c23a64242802d1b4a018c7218d7b1936272c19d84590b7a27a445783a3037a07f40158d671a521cd436f800b04b22c2457980e1037a00b40fe80631e1e3a6411b8ecd04c2018403f808e80172bcc070806300322bd452881bd0056028420482f700ea2bcc20480e101a2002c0de802d063a2c942ad82f70e5a18bc318828b0056028423e83eb042a05fc41a808d102615b40d040758536293c03a85b102fe020c409407595e60a2c07083eb037a00b40fe823d04860344005831d164a026400c8af500c6294405082cd02a21024003818d00ea294c2ad883d105e236c581808a811b06f42d88a44811716c40de80a1005a0bdc068831d0e5a0ecc318862f011203fc509804b161e20ba031caf3001606f401687930e3a07f2005caf3005a002c0de81fc80172bd400c8af3052a293c0d2820303f634a400382cd02a20384015815d02ce01d47878237090a3a64755802d1b4a3b342048d67005e35ec0458e4308b2002c12a8d8f0dce253c2de89e9115e023431482d7148e1f4c1d186df131a0924168808e80172bcc0168da515ea006414a8a4f034a080c721845903f634a4070802b046e121474c8eab1d9a359c0178d7b00c2002c72b858b05ae19343e989e915d61b7c4a789b11e42018c49b893d110a26343a184c680c73c3c7668af301c208dc74c8061005a369457a8019052a293c0d281fb005e34a400582d70fa62bac4a78629148e0e8c79089cf1d5612141018e4308b2162c72b864d13d222bc6bd802b1ace1b7c46d8a51000e0b340a8815d02ce01d409f80d50142102417b867f0c6e22ec50d86831e62221403183a6811b00444614063931a01fc39b401995e60234318809102d6059403180191a26024457981bd005a36940158d671af6161436f898d1b1e09540fe406381c200dc0de80a108120bdc25382ed0d3a01244b982750fda0d440a182a680333b3457982371c86038474c802d1b4a06f468980910136253c4938a4707463c3c6bd832d067611642de8485055222bc0dc8e4300c639643a18af3005a36946bd8d13065a0cec22c802b1e1e359c19580e115ea3a6411b8ecd145200640cc87010ee61b9c4a785bd124e3c840a3409b8056359c196832b1af61b9c6c7825503f9018e7668af301c208dc7218e99005a36940158d671a260cb4195858515d6253c4938a4707463c3c6bd833b08b216f424282a9115e023c168824901362bcc46d8af51e5e3cc42a6806313c21a04145877281373c840a340638b6206f417b80d1063a018c155899b0c5902467668af301c208dc74c80610056047c0168da51ace344c196832b0b0a2bac4a78629148e0e8c7878eab090a081c4f488af1af61b7c04e808f05a209244c687b7090e3c840a3408d95e600b4305407f84920b4203dc3a301620a8404740779ace321c3b58c9b0b22026c577407595ca2be457a405b800e00c42f28af480a712ec2ff403195ea0384016803115e200ac0508409052a0bdc06881af00a6129c3c983930f821c740348b2502da18c4317831107ce0aea029c03115e2028414a84b7081206bc068805b0306063472184e700a6321c33d86ad13c20194040874d00e1014e016802b1ace326c4e5832b1e1e03443b580e1046e2bc47668e59090a3a647558d7b005e369403d8053153a1b7c1118239058e08d44f483a307060b44047407195e212dc47385af06ee0cf41eb83d90ba61f0438e81610665016e070802d046e00c47668e590056121474c8eab031e06346bd8d67005e369406e8a811936321c4e5807b1e1e0cac54e8223129e27a4457805312ba117c52383a300b60b44047405b831e06345408c8700f600b46d2802f0056359c4ae8a2d0ed6326c0708e99046a050472180b1094e0bb405b824080a72bc425b876b19361f4469386471136230a018c02d005603840508237090a3a647558409052a063c0c68d7b1ace3694472869100a600b414a8031037a016c3c9871d03f9016e070823700623b340df8691005a00ac2428e991d5635ec6b38da51c8627f416b867d0702321c195833b1a26161422c8f0f153a253c2de89e900b60a2c3b9405b80b60e8c52381b3124d016e4578f2104fd014e16d8c9b01ba2a044db89bd0ed606bc4e58ecd190e034c1958a9d10fa253c0388da50056359c64d89cb0656321c3b580d3153a253c43e8d7b0dbe3b342428e991d56102417b81bd063a1044592823d0f26) (q (ReplayFast.packedGroup 6 0x35c064802d0c162bbc068800b05ee001c152870b150202043b081b10f0900ee7908af10b16395c3268629053a3b341d183a504fe3c3a01bcaf10b163c8457a835d11760602019c00b000e015a012caf105ee0344335802b01420404254810b15e600b417083110c162bbc018858b1b4a390c6b38d270a92116472b864d090a0a746bd802f05ae1f4c36f80890016001c01288d101a20bdc089802d0b163b346d28e430016001c25d80530be6032406b870b08b6240c137814d12921fd441b898d1e421d7c3a1856f098d009609180b5114e152c02b802f15e20b5c3e9858b005a3694721802b1ace152422c8e570c9a3b346bd80c901ae05343828d1304ee3c3c03a4021803a0ecc0058007114200cc0008af500420344579801d002e0bdc1d980a102020054012402185aa0082019c01701a22bcc01680990f822b1c0348035050a214c12c8b068043059c2f2401d806e18d400b8021003a121c579802d1b4a0114721802b1ace01cc693854908b20d2457780991666001474c802f1af63b3402d8ecd006e18d400b8021003a2bd42438af3005a36940228e430056359c0398d270a9211645778b3301423a646bd8f0f0076253c03285bd05ae236c03088990dbe263445280770b5e0dac25b80d115e6236c31a809900160bdc00385d3006607143e08947069a1a5a019c0790486046c0cb805f09c60f8c3a380330bd2247402581d313c6020203bce570e863c8410d406581322bc403281c503861f044a385d3069a1a5a032c0d115e600b401b8af106d612dc57a847f01320bdc03c8031009e08f418885d300ca01dc3b885fd00fe04ec41784030a2101fe57885d3057501de57884b708fe028403b860107d22cfa03bcaf1096e11fc389844905be0ac202dcd13065a016c15787d3129e01c472b89b11e1e09dc03ac2cb00dd01c616486e280df390c72b87431e42086a00bcaf3005a005c11e806880cb2bc42d283e0807700ac6b38d2706921bd454e403795ea0344579802d1b4a2ccc002801d008a390c0158e990016359c17b804d05ce08a418e8ecd00760e8c01b831d1a4e2bbc00580070bca04f407784e7005a08a46d28e43005602846b3802f1af60b5c15787d3129e1b7c03880611a2609dc1658927148e261c0f680770ca100de5788e5906d600dc37489b1129e2a7464d89fa806f2bc425b8e5901a22bcc01682f700160134173831d1a4e2bbc00385e5027a03bc27383211b4a00ac0508d671af6291c4c386f514521b7c3a182cb131a00dc03783df0212022459c85ff0b1a2a044c5818680770344579802d0016013411482f705ce0c7400385e5027a03bc273803b1d9a196c0324071863a00b46d2876b0056359c6bd898d124e291c4c381ed0ca2321c0588c9b0b2100ee579802d1b4a0114721802b1ace146c22c8d2715de12145998005004200740508e99005e35ec01d82d7055e1f4c4a786df0b7a0aa4165898d04ee0184689403b8056359c28d84591cb216d414e86e90dea00ea032cf0f004200742438f2104fd018606882f7166a1cac51380db07961a0c09880890101016e196832b15e600b46d285bd129e161454e404595e6016c03083b507920f1457a8045005a129c05080d100160bdc04c8b1f138a11fc0e884030c0217f438e87c105ce00c403c83110cbe0934271815880c71c740344045808a01841da83bf0575011606880a105ee0ecc1a984a70a0a2bd403083c5008a2bcc00588db01320fac42981d10e2614e412c87c100f20b540e6813e80c32bd403082f7094e02840688101020e04344cc850501ea016c579806300ca01c41cb801480e32bcc25380a105ee03d406889990a0a016c0808061021a041c03180650c6a00b438e806880cb2bcc4f081690755018e1ab8af3005a034400582f7000e0c4c04c81d10e3a1f04034807911de197c16a815b02cd018625382f7014203444cc850500b62bcc01682e70e3a11fc573405b95e600b425380a101a20bdc0e28643007e04040848af5009f002c17b82eb05c218d4026403181a218c419082e08033090c03c400b801600ac6b38d2706922bcc0168da50062253c00c8a9c80633c3c57980e1046e013c5238ecd07463aac74c8485005a36940158d670016349c2a48339081200c402d8e430b7a27a41d2802f1a260cb43e98af515de35ec13b808f05960b441248651096e264453c8f21028d009601e8043004a0a12018c0d115e6002c0708237009e291c0168da50056359c69385490672121474c8eab00c22bcc0ae800b15de0544370802b01c20284016840905ee129c57a81a5149e00c412182e702da0c4419081b1006e01242cb88d5021626645808973044e26fa030ce430b7a27a476683a3074a2bcc0ae800b15de054437080e1046e3a640158d671af62bd478781a5149e326c01889fb04861b7c0308037036200b417b82e706420c4404c829511ce00ac0508da50f7602f40b58111017626342fe806303be01942d7886b15e21dfc05f40658b02023c2e9807e80c7042c056406195e600b40058aef15ea102411b815d059a054437081a514a2293c273806105ee00c412182e701e2052c050806307660434083847f06de11da031c0ff01c200dc01682f705ce0c84188867d15ea294401580a1046e10240ee804303aa077c14483eb0bfa018c05084a3017e08b429b40639602) (ReplayFast.packedGroup 6 0xbdc06882e30486236c4eb82950016001c57a88cf0052121c45f80a1143a17a479087050b8a265c01c8f0f075a005c21a878a80132e4400580071226081400488c9019205344538af503f2009201ac1c501a21d92019c1c50c860424019802d15e500ce068804f15e90086001802115ea2bcc01681c50022003c14a800d01a2002c17b8007119e013c18e8aef1a4e00a431a8079048617a479084e30a22065c01980d105ee00fc151403391b602840198d13007a3c3c579802d1b4a00ac6b38349005e0cb43e98aeb129e081c72b8af11d9a0bdc6bd8e43010e162c34d88db04ee26c445789810d020b2c3a189a7148e0eb41d18847054204da019c8a314a210aa014c8cf00161d2c0c981f0804300841cf878c804b002c00388cf026a03642f4402195e20084577800301a22bcc01286d11326010c03e800d15e200ec0e280d105ee18d403c80c901ae054c1218044804b000c0068af1004200a4579803b059e00dc5788003004a18d403e402595e200a41678af313e200b4191802115de0714008800f052a000c003881902a6090c4538727004a067c14189cd118a00ca012caf1000601f4579802d000e2bc44f88029064607140a98009001e004440c80d1006a0c84188800305ee03243d2857715c6168c012803f10c20d4c2c980f9050a099412b84a5095a151c246874e804b2bcc578800b05ee24cc46d814d004a1b72022caf113e200b417b800711b61bbc0b8846080872bc457989f1005a071417b80070742118403e83cb0c6a01e406480d70ebe090c3c2403b8016001c46982dd15e900de5798af113e22bbc0e280d100160bdc00383a11192009c03e80790192035c12188a7029a11844628a810cd500ce0ec81f68053000c0e280d115e600b4170863500f90086001802900ba0c7406884b7073e01542db8127050a008408c402995e20086579807300f9007617b823d03860b8a009c02d0c6a03440d885cf035a004c11e807115e2005e0f1805280070114015800b1af62bcc0168da5002e18d45a38021048604f407781fd09ce2bbc6938c9b13f62bd400180290595000e02280d115e6008409e80ef09ce0bdc01580a1003a0ecc04480170c6a002c2fd80251d32121404c8243005a2d1c0fe8da51a4e359c6bd8c9b139602cc4a78e430452146c22c85bd00062bd404085730bfe0b9c188862f0c6200bc17e82a91e1e087c01b8033121628b40bc8047167100de01680d105ee0b9c1918ecd00162bc472c85d30e86071c0538a29027e062c4c38f2105aa073c0f983a304ba09a2014ca951672344c296804680072bd40688af3005a36940228e430056359c01082430452146c22c8017168e07f46938d7b003a0bdc05083b30112002c31a813d01de139c64d89cb0166253c2de8e99090a27ec36f85fb004a00dc1288003131a0aa447e876b1166011c643859100660344579802d002e0084121801d05ee02841d98089001618d409e80ef09ce01142fd80250c6218bc173831100522bc419e8059022a0a1415d809f07f500de02280d115e60bdc01580a1003a0ecc04480170c622d1c3178021048604f4077802d03fa0b9c188800b0c6a139c2fd8da51a4e359c6bd8c9b139602cc4a78e430452146c22c85bd004a00a44fd8aef090a3a6401780070b8a2bd45288d13152a28b416582a900662bc419e84db00b21ea444f83fb057500ce76681691e4201b2014c4e701022bd2012c04b0e1619aa010c0170c6a002c00385e515e9005e0688af3005a369417b802b014200741d98099090a01147218e991ace35ec30580171a4e152422c80210806251c3e0803105c20c4401285d30052009c085810105ae12a4059894f0c52152c01d8a4708ba119c091402581a22bcc01680990042100c3e082e1062201a4121860b15de0bdc0898031002e251c050801d076602240228007006a0a1415e88530156027c0ab85110f4a236c1e585c511fe012c08585008043026400b8af3008a00741d9800b000e00841d085d3004a000401b85e515e9009604c80170ba62bc40688af3005a3694721802b1ace182c693854908b2395c2428e991af60b5c059894f0c5226c401787d30dbe0e8417b80a10112002c3e08ac700d200c41708029004e090c188810b020219ac254802508d607d416280330192035c2a5803b148e261c4f882a504921c1c4c68d91000616840a68253058100860108af3002a2bd4016800b009a173a010c0210952128c0688099002e2bcc016860b15de0bdc00e8045000e1f04563806905c2044c01a824306220a141f582bd10a6227c0ab8259105e11ac288886b11b60f2c4dd867e806f00b412185ce8003034407e8e9901a22bcc0168da50056182c6938d671af60b5c059894f0c5200bc3e986df05ee0284044800100ae261c124898d00860902000c0d115e6000474c82f701420224242866b006d015e57980d701920004578858b005a3694721802b1ace182c693854908b2395c32684851d3235ec16b80b3129e18a414e802f0fa61b7c766876b07460e9402b8af3090a3a6401b4057990e2bd40258af10b16395c721802b1ace35ec2ce893d127625244c682491e4204dc2508aed13b100de578858b005a3694721802b1ace182c693854908b235ec16b80b3129e00bc3e986df1d9a2bbc7908af500a63aac01b835d0d960b2c689827680a7))) (q (q (ReplayFast.packedGroup 6 0xc15f800b00560bdc0038af5000a2bbc007802b00062bd400582f700222bd431a800d005a034417b81c5007e190c0278109054500360168003001a034400e87930501004602680a10179003e4eb88bf11b6028405e80830486013406b80c9001e06d421e8705004a053436788a6801f05ac0d8849e80132bd4001800d0002034400784e30012239a007caf10b5e02840074009838a0022007c2f70056098a006c02b05ee08fc00640018056000c57a82f7014202f411f800b009a08f40388001000600ac17b80a1005a2bd405e800b009a18d4068800f094e004400182f70056028405e823f001e1e4c3e0401185c21e4c389871d0786190c08482a2801f00b46d2802b00061eec6bd8d6715ea001469383490dce253c2ae83890bb23a6472b8e4313622bc42c582f701423c3c41a8f2f1d9a1bd436f898d00dd0006001802b05ee0284041800f15ea02f4005804d0c6a086400082b3050e05aa007c2ad045500060d8800f00060bdc01580a1017a002c57a804d0c6a08fc11e8011025e00042e987a480032bd400182f70056028405e800b009a18d411f823d00461e941d083b7004e000438e401190d61e942bf802711cd003e17b802b01420344085800315ea02f4005804d0c6a3c3c11f8083018a20d4435800f038a1f04473858101da14ba007c2f700560284068810b10d635ec6b380030f76157401680051a4e0d243738da5129e0e247978e9900621f742bf87a507ee2c0447383a107320e7c2e68e431d9a2bc472b85d9127e0b5c4d8890911322ce436f826700dd003604a80bc8013233c00582f7000e17a400c8640800b03440de831d009d000e004800500060034007801515e62bd401580a1119e3c3c01688f511d223e447b8d671a4e0d24068800b05ee00bc6bd82d7127a24dc3e98885055e1b7c350801715ea233c579802d15de0344008877f005218d400e802115f20a5c5984021805a002c00385e90486004a008cd7b0056359c0178d2705ae1f4c36f8349055e22143508af315ea0284787802d01a20bdc64389e508560ec409587730022190431a8099003a019a00bc1b10b2e01240188821009e0bcc4d08311008203643f886350c5e011c643886108560ec40a48010802b2bc41f683930575004e3c9806880232bcc0168da50056359c6938349005e0b5c3e9887d1af61b7c4c685bf0b163b343b584e30b023c842d78c9b1cae164455380b111720eb40b487930c6a018a007caf3005a003c46d80030012002c0038af5119e004c00888ef0fe1004e5798af50006233c068800b000e17a432080fc8023056c06c84e315e602844eb80d100160bdc077814f02ce062402381bf07622794212858114a200e44b081b10782072451b400f801e0024578800301a22bd41c9800b119e06c42cb80fd09b6197a007c00f00122bc41c9800301a2002c17b800715ea233c05088ef0bd208740aa83c707920402007c00915e600b4002800301a20bdc17382430e3a003c5a38af515e20e4c0058007119e17a410e85af06e6066a007caf3005a03440278af4801b03440de831d15e600b40278af480132bd40018af3001a001464d80090e562cd445f88cf0c6a275c01680d10016001c0d880fd157600442f4801515e2138c1d0821303dd0026579802d1b4a35ec0158d67001227ec36f898d1a4e0d24575894f000600340028f0f001e004472188a515e600b46d2802b1ace152422c85bd13ae3b340178d7b15e2395c46d858b11461d0c4d38d130412004c54a88af148e28b403d400f9e1e2bcc0168da50056359c0048d27069227ec575894f1c8635ec36f898d114a152422c85bd0142000c45f800d0c6a2bbc4eb8ecd01a21dac17b802f190e164405885830c4e0824457800f130e0e8c047801701a200b431a801d000a000c17b8099128e239c2e9828108820da4404401795e2395c15088db0b1616a43e685551a2606c407e8705022624dc01b40118c6a00b40d882e8801f390c2c180d1005a18d400e87bf070a0264038400d95e600b46d28e430056359c0048d270a9211641a4800313ae3b343b5800b005e35ec37a8aeb129e16f457a80290c82238416a87a11e4217fc21e8c87037e326c689872f0926020459488a50b0609bc1358f0f149a283431382091e6209a414f8085074624544f989871cb216841a7400995e600b406881bd063a013c57a400581a20714002831d15e600b40278af4800b0044007800d0a2200840e280d115e600b40028109009e2bd2002c2950006001431a802915e90016579802d1b4a00ac6b38d27069200841d98033000a04a4456812b0006326c4e589fb055e253c01d800300420ecc09488ad15e600ac6b38d270a9200cc721802d1b4a11640028349038a034464d89cb055e253c2de8d7b13f61b7c17b82e304862bbc089812b052a1a3c513898d114a00d41cf8e570e86005c004403b806a00ac6b38d270a92390c0168da508b216f40e282f701a20b8c1218aef0226236c4eb8295073e395c4d8803b15de002c003893d007a2bbc00580070ebe014441c8a5d122205340648204807b0a4c01e800b000e035c0648af5029a009445381f9099100f62f28af4807700ec38288bf15e900ee0168da51a4e2bbc721802b1af6344c00b827705961d0a01bc93d000e05a406b80c9029a20e4453875f0e1d005e76681c5005a) (ReplayFast.packedGroup 4 0x2ec003813d01de139c0068e99114a006c00f8af5090e3c3c6b3855d08b216f4173831d1a4e1464011800b005e05ac07e828f027e3c8416a806b190e29d413d400d95ea028417b89d7087200340b581b104e210bc0f3400d875227aa003c001005a034400485190016001c4778506801335ec0158d6700061eec2ae802d1b4a001472184590002146400f801b0ed6002c01780070486177c2f480731a4e0d24373894f0b7a00345788e570b16236c4d88ecd05ae1f4c36f898d0e860b944d38af51e1e121c0ad80d91e42002410d824f130e3a6408e871f190e2bb41c240099e420022006c0070016000428c82430bbe08fc11e807080130e8c2438268800b000430085fd005a0014578839301a20bdc004800515e2057c3c9871c80130b9c188832107ce0aea002c0010a3200b4068800b05ee001c05085fd0c022bd4004804f062200140c1819301de07c447785e900f2138c1ad886b021600fc3c9871c800b000401586010bfa00b4004803101a22bd40018233000a2bbc25380a10a32002c17b800d048601e4049813f0cbe1dfc27180fb0a862b7c216400d80060024119802d00022bd40028aef0c0217f425380a10a32034400582f7000e23bc2f484e315f20d6c3bf80968013071400487930e3900260168b47002500060048001005a)) (q (ReplayFast.packedGroup 1 0x34417b800905ce0c746d2802b00061eec6b38d7b0002263437a86de800300b46d2802b00061eec6bd80d1001208a4373894f000a390c00082f70142) (ReplayFast.packedGroup 0 0x2bcc000802d06b100065798ecd005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400000200000800000400000000004089004a0000008202000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400000200000800000400000000004089004a0000008202000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400000200000800000400000000004089004a0000008202000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 53, 59, 85, 87, 90, 100, 103, 107, 114, 158, 183, 205, 230, 234] 0x4400000200000800000400000000004089004a0000008202000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j6.mp hpred)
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
