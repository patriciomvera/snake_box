import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1b435863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844e899) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c456831) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e639471863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c436831) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc70881)) (.fork (leaf 0x1722d44a835) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ce38c53867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb4d62234)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be344678c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c62ac51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c6985b)) (.fork (leaf 0x16625449883) (leaf 0x1308b0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x110a1f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622b45582d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c6785f)) (.fork (leaf 0x1422644a889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2444688b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5d03a)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbdd742e6)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x120810))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14e29451883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1541a815)) (.fork (leaf 0x1722d44c839) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e635c698c3)) (.fork (leaf 0x102a03) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d2394628a5)) (.fork (leaf 0x17627c4d81b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1da394668c5)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722c454889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xba16c2a853)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235c69897)) (.fork (leaf 0x15623c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x5)) (.fork (leaf 0x17e2dc53897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14227c4781f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb8d6a236)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b235462895)) (.fork (leaf 0x12622c41803) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17a2d459835) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb0d5a2b2)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d439835) (leaf 0x12681c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x202384688a1)) (.fork (leaf 0x13e2744d88b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744680d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc5a899) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4e891) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x11e80c)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3346284d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844e891) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b23544c859)) (.fork (leaf 0x14224447889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822e45a899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635c698c3)) (.fork (leaf 0x10a177) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x17e2ec5b8b3)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61d439853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda1ac2684b)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x11e23445883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb6d66234)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be3446788f)) (.fork (leaf 0xe21bc3582f) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2ec5589b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x2022043f861) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e62dc59833) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1f63cc6d8d3)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c234467891)) (.fork (leaf 0xf21d439835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2b45282d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22844c889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822f45689d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15a2744888d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x610a212422843084)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbfd782ee)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b43584d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023c4748b1)) (.fork (leaf 0x15629c51883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e636c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1422744d895) (leaf 0x115623444))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee39c6b8c7)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13225c4a889) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xee1cc33863)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0x1962ac45883) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x4f01e)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xbbd702de)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 3 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f63cc59873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762cc5583b) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b23544a855)) (.fork (leaf 0x18624c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de39c71867)) (.fork (leaf 0x17a2744681d) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb2d5e2ba)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822c4568a9) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2444788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45b899) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f899) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xc357f2fc)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3446684d)) (.fork (leaf 0xde1ac3184b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744c821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c4c859)) (.fork (leaf 0x11518f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1f22e45b839) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e6354698c3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12781e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622b448831) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62744d81b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1722dc5a8b3)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1cc31853) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae2644b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xba15426845)) (.fork (leaf 0x1f62ec5583b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19226444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023f470881)) (.fork (leaf 0x16a2944a835) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c53867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb5d64234)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21bc35867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f636c6585b)) (.fork (leaf 0x13625c49883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1422741081d)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043f87d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ba2844e895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1be36c6b8d3)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22644a889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2744688b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x79072)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11d88a)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b43584d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023c4778d1)) (.fork (leaf 0x16629451883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e635c69853)) (.fork (leaf 0x1021f43a86d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1be35c678c7)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22e454889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb215422815) (leaf 0x20238440861)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be3646b897)) (.fork (leaf 0x15626c45883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10613f) (leaf 0x7)) (.fork (leaf 0x17e2dc53837) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e2844f81f) (leaf 0x13a844))) (.fork (.fork (leaf 0x10615f) (leaf 0xb9d6c236)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x131832))) (.fork (.fork (leaf 0xe214426849) (leaf 0x720dc1a833)) (.fork (leaf 0x1762cc5589b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3646a895)) (.fork (leaf 0x18622c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16a2cc4a835) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13a2544681d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb1d5c2b6)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822fc5b89f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44680d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc5a839) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23a472869)) (.fork (leaf 0x1c22844f89d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xc2d7e23c)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3746688d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da3345686d)) (.fork (leaf 0x1822844e821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a224447889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722d454839) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b859) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2d459893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1f63cc5d8b3)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31853) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xde1ac2784b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15623445883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c470881)) (.fork (leaf 0x1722dc53837) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4b88f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb7d68236)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de3446788f)) (.fork (leaf 0xde1ac3384f) (leaf 0x122814))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2ec5583b) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3646a855)) (.fork (leaf 0x2022043c861) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1e62ec59893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a473867)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1378be))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3cc728e3)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d439835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023846e8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x103145) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45b8b5) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc0d7a2f2)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de344678cb)) (.fork (leaf 0xda1ac2682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c629c51883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1762dc598a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2744d895) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1be36c678cb)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12589a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x13a2444688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x9611421803) (leaf 0x5702e)) (.fork (leaf 0x16e29c4b837) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xbcd722e2)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3544a855)) (.fork (leaf 0x13224444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7e881)) (.fork (leaf 0x1722d452895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee39c71867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11a804)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc39837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622b454831) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x104159) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1822844f891) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xc4581300)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 5 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3446688d)) (.fork (leaf 0xde1b43584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844e899) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f23646b859)) (.fork (leaf 0x11018f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc4c839) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635469893)) (.fork (leaf 0xfe1dc33837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1e22c456891) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1762744d81b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x17a2ec568ab)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15229c52889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e2644b893) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x20230440841)) (.fork (leaf 0x1762ac4d83b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2e45a835) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb5563234)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c6388f)) (.fork (leaf 0x10216d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63d4798d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1aa34c62855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762dc59833) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17a2844e895) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644a889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15a2744688b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x6a054)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11d80a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1de39c6786f)) (.fork (leaf 0x15629451883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e635c69893)) (.fork (leaf 0x104a07) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762d459893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3946a8c5)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe618c29833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22c454889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x85)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb956b236)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235462855)) (.fork (leaf 0x14622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x16a2cc52835) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c63867)) (.fork (leaf 0x17a2744a88d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb155b2b4)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234466891)) (.fork (leaf 0xf21d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4e89b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744680d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1822844f89d) (leaf 0x13c848))) (.fork (.fork (leaf 0x10a163) (leaf 0x11e88c)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a3144684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc758730c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227448821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x16224447889) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde13c1780f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x10c177) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee3cc5b8b3)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622a452889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbe16c2784b)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13623445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x2023e460881)) (.fork (leaf 0x17e2e45b897) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14227c4d897) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11b806)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc35867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x15a29416825)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ba3646a895)) (.fork (leaf 0x2022043f841) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422744681d) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1d239c728e3)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d439855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x116a2b)) (.fork (leaf 0x1b22e44c889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2d45689d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744888d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc05792f0)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 4 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43582d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16629c51883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62d459893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17a2744d895) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1a233c668cb)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762b45588b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d89d) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be35c69897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5602c)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e25c4781f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xbc5712e0)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1de33c6588f)) (.fork (leaf 0xde19c2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa3144a855)) (.fork (leaf 0x18628c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2e45a835) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb355f2bc)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce39471863)) (.fork (leaf 0x1b62744d893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1c23646b859)) (.fork (leaf 0x19e27c4888f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12222408809)) (.fork (leaf 0x1822e45b839) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc3d802fe)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844e891) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635469893)) (.fork (leaf 0x104177) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e22c456831) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e639c71863)) (.fork (leaf 0x17627c4d893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3cc5a8b3)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61d439863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722a453889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e27c4c897) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c2684b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023f460881)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee39c63867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x139842))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb6565234)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21bc3584f) (leaf 0xce595242))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a626c49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2022043f879) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62dc59893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17a2c45682d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722844c889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbf57723a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c629451883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be36c6985b)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021f43683d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762d459833) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de39c678c7)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61cc31833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xde1ac33863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x19626c45883) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10ca17) (leaf 0x87)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba56d236)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b452825) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f62ec598ab) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3646a855)) (.fork (leaf 0x14624c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ea2d459835) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb255d2b8)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e821) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xc357f23c)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 5 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc8589310))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844e821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13a2540e815)) (.fork (leaf 0x1f22e45a899) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b839) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba354668c5)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22a452889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1a233c2884f)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x13623c45883) (leaf 0x12b826))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238460881)) (.fork (leaf 0x17e2dc598a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb8569236)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1de3446784f)) (.fork (leaf 0xde1ac3382f) (leaf 0x122894))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde19c17827)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x20220430841) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1722d459835) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2844e81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc738e3)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc2a835) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846c8a1)) (.fork (leaf 0x13e2744d893) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2b44e83d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x109145) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4e899) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc157b2f4)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 4 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c6584f)) (.fork (leaf 0xfa1b42682d) (leaf 0x121812))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x1662ac51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b634c6585b)) (.fork (leaf 0x13625449883) (leaf 0x130830))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba35469855)) (.fork (leaf 0x1021fc3785f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x10f1fb)) (.fork (leaf 0x1762dc59893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1b235c6a8d3)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x10f1ab) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x5b036)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c72869)) (.fork (leaf 0x17e27c4781f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xbd5732e4)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e32c4784f)) (.fork (leaf 0x108a0f) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744a815) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722d41c835)) (.fork (leaf 0x1f62ec5983b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc78881)) (.fork (leaf 0x1722d452835) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce38c63867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb4561234)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c456891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d88b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15222414809)) (.fork (leaf 0x1722dc54839) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c22844f891) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xc4d82302)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b72164cae10ede0b1e0ef827e858b0324077812a8587216c42e8af0857f16fc5ba85bc8573252c49c839884d32b843b78268856b032c09540db81b6049a159c0cb047e04ac084880e8563250c4a58ae3067a0e5a157c10902550446088812a854f21345cd884a85071d8c141429b95b619ac40980f3047d089e1138ae284fb09f457042878fb61e7c4084283927216042df427785fe0be40924275825608fc3da885284e72b740af842f02d9041646f810511c909be56f815504a109ae33c867f045509a60e8828684cf1efc46f426591ce2e64472425d84ba1e3a131ca13035b06b456e425d8e121c1c11f4249909e2e5c429423f90be2164095423d81fe25e4093423b89da217c40a423987c208de23f845a846b12045408ade845723bc115423387620e5c116c34706920492113c227118a08ae479812a845321dc43d8126844f2b8c46081091189086619f833b0249083e1828182841b0d141a18124840b3dc47c0417382e6374a100c1731ba107fe0b98dce83fb05cc6e641fb82e6372a09fc13f19d107e609f8ce683ef04fc67241f5827e338a0eac13f19c105460a88cda839f054466c41cb82a2335a0e3c15119a9070e0a88cd282af055c65e41c182ae32ea0dac157197106ae0ab8cb68353055c65a41a7801632b20d1c17118ad067e0b88c54833b05c4629419b82e231420c9c163186905a60b48c24831b05a4611416b82d6305a0bac16b1829054e603817502a62fe20c4c17517e9061e56882ea829b2b440a6405f95aa017a0c1c3a9072d05fe2fe85ff15e105f63d489db133d05e63d489db0fb105ce6e380011b9105b60d48adc82cf022c040416595b619cc5b1867082c330b461780998a7e02645714157996204c46594151999e33440a2cadd02c2190456f4141997e2cac660413f99ba04d466f4097993a326c5928c708017002c64b8c84801705e404b817118b205bc625816d187605a46158145028205440ab8165027e002c7bf8f7d1775002e0058bc8827f04fc5eb416582ca2f820abc15717dd05460a88bfe82830504607414582ce307204bc17102de058c0b4816b18da31bc62e8c57188e312461f8c37184a305c0b98153028a2fdc5fc8bf317ce025c5f24173980e300c0b9417982e205bc0b18c81190631c40bb8c6918ae312461a8c2d161e30ba0bbcc7118b62c7462e417582ea2f8c0968be482eb05145f341738bae2b620b8cc4d0266313a0b7c16302da30e20b1c16f02e2058c0a981451812302c6018bf717f22fcc5f3809117c905c60b58c1882df05a4613416d82da05ac0b38c1a82db05a4614416b9822000c6094169983e04bc61041678282058c606414182a205045fe415182ae05445f6415782ca055c5ef416582ca059c7be8f7b1771059e0058bc682cb04fc5ea41638282054c5fd414182a205045f5415182ae05445ee415782ae058c7bd8f79176d058e0058bc482af04fc5e94153828205145f4414182a205045ed415182a2054c7bc8f771769054e0058bc282a304fc5e8414582822f640a281511eea3dcc5d8415180162efa0a2c13f179905060a081451eee3dd45d9414580162f020a0cbcf027f2b545e5400b95a22ef2004c00916c2002a09ec00916be002a09dc00916ba002a09cc00916b6002a09bc00916aa002a003c0091686002a002c0051602001a09ac00515fe001a099c00515fa001a001c00515f6001a000c00115f2000a098c00115ee000a097c00115ea000a096c00115e6000a095cad715a62bb2094cad515a22baa093cad315ae2ba2092cad115aa2b9a091c00b158e0022090c00b1586002208fcab500150476559800a82372abc0054119954a002a08bca83001504564b8800a822725bc00541118fae001a087c7d5000d04363e9800682171f4400341098f9e001a083c7cb000d04163e4800682071f1c00341018f8a001a07fc797000503f63ca800281f71e1c00540f98caa001a07ac653000d03ce328800681e3193c00340ef8c9a001a076c64b000d03ae323800681c7191400340e18c86001a06fc61f0005037630c800281b7185c00140d98c2a000a06bc613000503463088002819b15ac00340cb8ad2001a064c567000d031e2b28006818b158400340c38abe001a060c55d000d02fe2ad8006817b156400340bb8a46000a05cc521000502de28e8002816b146400340b38a2e001a057c515000d02b628980068157144400340a98a1e001a053c50d000d028e285800681431424003409f8a0e001a04dc4d10005025e265800281231324001408f800e131c0024085800e1314002407f800e130c002407d800e1304002407b800e12fc0024079800e12f40024077800612e40004075800612dc0004073800612d40004071800612cc000406f800612c4000406d801212ac005406b801212a400540698012129c0054067801212940054065893a0022031c49500110176247800880b7123400440578882002202ac3dd001101461ed8008809b0bcc002404782e20012018c0b5000900be0598004805b01fc000402b80ee0002014c06f0009009e0348004804b00b4000402380560002010c0290001007e0028027000d00760028023000d006e0028021000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x35c21f8ce8911ea3a2a1f7c00502510f9e6d681771b550f7e6be8d7f1ade35c46b18b411ab50f7671b88611c710f6e36f8ade87b30e5458d839e87ab13fc56c43d3885e0f2a1bbc23f06ee04aa0d8c1b115b90f461cd8b4707290f2e2078b49080d0dce47888ed15e108de11b8ae4857b0e8c0e0c3c3073d069e570828f0509067e21a84128327139c408417782ee1df456c417795c20af456f878115b105c61e58ad902df154c2f040ff81fe2b920b1c0a90166203a0abc37311ea2b8a0a8c12d09b5052e0a5863715b5050656f863d0dde1b8a09fc88310fe049a005c141038204fc0a88169199a055c0cf81930016058c0b78171195a32bc0bb81a718ba32742cc8c2e834f30d462481a718ba327461f85cb15b1069e62b8c4518aa31ac63e8c851925064e0c98c65034e025c63c419f834e025c0cf8c7d192a002c65741c199d633d20a0cd091a0e070467b814119f107060b48cc9039e07e40cecceb19e505a60e0819d02d632540b4819f18fd0676655816b191e32120b5c16918f631e40bb815318c105a60a9819318cd054e0ce83d107a605a40b583cf02a50f4e0b08c3287a30e9c62143cf95b2300427f8c02879b36e40038dba879337cc0028df4878b38043f08e02877f2b6475b89651d710ee678b8a071e290ede7a083591e7d0ed67b0813d1ec5068e7b480091ed5067e0c98c6b03460e9c0b78c468327067c1da816103250ed61d38c44876737943e18de6874f30f41908c3e873b326c64e860b0c0a04aa1c5c82f104a274a1c4c08d01010e1e27185be87071f9449c84e510210e0649c84ef0fc620421bbc7a710310dd61ac846286e3218c1b8434387660ea41a185c286e321a40954247828a0c8436e824686db15bc2b8812686d7267c5c989a086cf22fc571425184a22b7a1afc45f15c90d7656d841d032d0d6e3378ada86b311c4572435795b2179418583558be204aa1a9c41508322bba1a8c7c111d10d3e1f683eb02490d3620b841b15dd0d164b28ad886532b8c4628b93118d0c2e56c85e5017e178215cc8c115c50406474810111bd095e12b8128850f181c3048af081e727744ec89d713b604ac300860315e102ee77d89df1df902e62078b4d081100ee341867f15e100e63f18126806f1d8c3a54035920a23fc095402995ba098c21b8025965a06ba011c70115e100860128ae515ba0cd456e8023004a00d401d8039006e2b6c01080b915b22b9417282c9140a0ae40148003025a257c14382d901de02ec5098263035e2cb418540bb95b62b9450282c905ca0a1c16c82b901de257c56e830b15b62b9450282c905ca0a1c15c82dd0f420bc403f895f01e62b8c19e82cb0cb2049c05b80ba850f0ae4194828706460d0e29c8ae2867708fc40942b19a4a34ea085cd6f04b635c2079c10b15c20adc14040df96d217aa06dc8e916e2238a05cc023006a00dc0128039005200ec0018021025a036c0798adb15ca281416482f101de0b6456f82b112c20b7456c82e50aa60c2c17987810dd2037c05c87a1024d0ce61f0842d080d0cde4648ae281b302e406c812686172b7c2a9830b14f6098c3c086e0866b0f84197c42f080d03ce56d8ae505920ac456f8adb140a03ca194c7dd0aea204c2e085ef047d0ace4748b7311cd03ce53d896105ba1f0407988e10a961ea409540f381e60acc2de427f84fe2b82184c5f30cf21e3a179cadd03662cbc0d642cd939a2e5c4e840ef81de2b6a068c0dd01a109a6315862282233ca409c8f2a8203030c08840db806e00e401a8029007600940108023025a0bcc56e8ad915b6000c5728a050562036c0af842f035d036e5728adb15ba09a44b280db165a0adc0d78ae114260ca408582f715c6031419e81010175036e5728adb15ba09a44b281b3035a0b3413181450652042c17b8ae3018a0cf408080da85e7008c01a803715b62b6401d802505ca2b92165cae1056e0b3205dc2dd15b6036c16c80f3025602ec3cd82ca82031f0419740db95ca1f0406d8309055e272c24082f281b70b7456d80f30256099405d81010f36036c09386590cd90cce77d8efd13ce27a409542698ec62b8415b8268865f173415342c98ec60b22193c95704c90c8e1cc8b5107290c862aa8ad88637396c73841379d8604dc76243039e960c0a143c2dd025608fc3d3881315c61f74143431996a61182162c6e915bd0a6e4098859058a0a6a143c33d0729042e56d876305ba0a1c3d385390a66042a185ca7b0f82272c47082af01e50c2615782d9139d042e093812b0cb20bc2080c1010216273a09dc13b1ea90c0e09d8f5285ff27644eb8af085f315d42e040ff88c62ce422d40db81fe036a085c10b021e203a140cae105022cdc13e42f78ec615cc2e041018202040c40742f5907620b440942f395ca0fbc22d8b3908c50bc656d866f01da19b2157c2f115b503ce06382ae81df03cc077866a855f0abc09542d985b22b6a178c0f501e219aa175c63102550b9615882d305920afa171c46f03ae117a157c2af021a203a05dc52b017604ac3da88e685c311bc22f42af818e0aba16fcadd086a06b216ec8111736203a16dc90115e104ee7a7813b1ea10b5616a8ad885b30384071866a85ab17845ba85e285a71d8c2b985be85a315ec2df42cf92a6239a166cae103d609f2158c93905610b2e093865901a3034433641b38366)) (q (ReplayFast.packedGroup 6 0x16fa291c435080d14862f785370b85147e26884dc8a3b107456d86351412268226bc4d715bd0d0e1d885ef0685146e06780d3024914663ae85070ea9145e509840a8a2b24bc49d82fe849b284c21a884a8497092c596824c83df07bc0f684be890f18f42434117822e2bc224ac23f0dfa1252289cae506b2075c1af451183ca078c25f450f95e20bfc4fe899e8a1b1dcc3bd82fe86170c2c20180b309a1142e15b82888a130cd456e45078cb61964093450589ce0542281c14702b6113a280c147089d13fe53487ad133909a632c826889eb2b8c3d6849089e314e42f785c289bb268c4d087a90c6604aa26dc97712f2049a26cc7a108e1135e2a386f109ab0b145c0847a89a7079c0a144d193b62774095402595ba00940d6403f860a034c01f44cf807a034c01944cd95ca11bc0f2835e85c70b8c57244cb8eee2b7a264c45b098f07bc0f68124898b056422744c3836e06ec0944297856e0a5c144403f807e00ca260c587087112fe18a83170249125616186f7047d124e3dd847089232b8c49882b8891f399473c448d9c7a394a240ce131c4d0f367098e2c878b0f341e244239aea362a1f3cd751b210f5e1848d5e879f35246af43c99a92359216bc2d71a7506a60d48d16877333f468b43b7835234421d9ccfd1a2107ee0e383e71c7d071e0c683c91c5106361d9818d038e07ec6ee43b3876638520c6c3b5031a12546d143b58712123c6c64389870e12346bb4387861212046b0430986120f3c6a5430985ae0ee469e42d783aa0ed469341d5835207546894167825e004c10681668353070c0d48cfe800f1da4003830881630b5c05842ef87ae0bba1bec49306f9073e248842282a7054c0e7417582a6322c0ba83891945070e0a981c3070e3232088c111076d0efe1df83b6897b3bdc78444bb9df23c1a25ccef71e0d12de76c8ee8896b3b6477344b39d4e07fa258ce851d3512be7438e98895b3a1474c44ab9cb639ca254ce331c91129e71a8e48894b38d472544a383ee387a0b9cd9702e512866cc8172893f35b46c0449d9ad6360224dcd6d1b0512666a18d548017002c69941f9801634c20e7cc8b0385054e0e7815318c5073e62f8c7683473d5c0d1419d9eae3d720b4c1691a3506260b48d18801705a40058d1c82d706246804169893206740fc81cf02d605a466544998312341224bc1891a05068e7ad81a282773d3409d43b79e760eda1d3cf37074d04467898110877f3c4408842019e1e08020ffceb503fd07f675981fc826f3ac409b83bf1d7904de09b8ec887cf38941e4c3b31c2107de6f181f683eb37840fa41cb9bbe072a1e2cddb038d0ece0fd83c5079237641d98de887930f246fb43c5878a38120b9cda902e506ae6d381aa833736940cd43cd9b4206320fdc49503f60f346cf83e71b5d0f361e68dbc892b3624247cd73091b3574240cd47079f34e41dccd23076b343c0eac1a919f5070e650817483530e241da81d50386330c64f81a8876b33ac676438999120e1e62f8c7282c32fcc0b0420597e205820d1c20503460ed47b341a383463dba102c205070e0ed47b2438783463db2088c1111e4e0ee478e411182223cc2100c2011e4a0ee478d420182223cba0ffc1ff077e3b020ffc1371d9907f60fe83bf1d7d07f609b8eca83ef07dc0fe83b31be107f61e48dfe83ef0f1470641f583ea07dc1d98dee83ef0f246fe41f5878a382a0e5c1cb03ea0ecc6f641f5879237ea0e5c3c51c11071e0e381cb076637aa0e5c3c91bf1071e1e28e0682e705cc0e383e71b6d071e1e68dc4835708040d583e71b6906ae1e68dc2833707fc0cd83e71b65066e1e68dc0831b07f40c683e71b6106361e68dbe831306240fb816b198e072a0c4cceb19e105d60ba81f5038e06ac662417599d633ba0b0c19b071205840c6817503120f3a14dcf1f14263c82064c0c905350976003825c852b0a441478295070e2b6a1a2c48106a1050e098815902850206097808901010a1e1a2890b073509a6098826881e7275c4ec828701e505e60028178847308e457241998b822db42e3413d875e04f420c8498832f2b6c0cb8b29033111862308ae481a3034456d448988c22b9222dc45b15c9118e2318ae4890f1b9c56f44838dc62b7a23dc6e515bd11de3708ade88e719d456d436186c22b8a238c0010f3104e609c8a1a88bf00143ec445d827a126222cc74f15c1115e3a58ae088ab04cc2b6445391862b8a052c32115aa0292228c8c515c5113e098814286c70d8c571436586ca2b8a1b4c36915c5113609a8656889704bc0404033825a00ca0d7c1af15b905ee09a817a889304c4311424b84962b7a126c24d15bd093e1278ade888f19c456d44458cd62b6a221c67315b511063368ada887f04f4555400980122aea21ec45d15c90a161428ae08877179c56c4439825e14a221bc5eb15b110962f08ad8883f17a456c44118bc62b62206c75315c1100e2f28ad888031d3457041b5940a0d644cd404b809613d456d416b836a05ac6528c9b193a17dc56c416b82d63212189ce89006a3a2a0cac19515b50c36186831302490ffe56e815902d90bde27782f687fb2b740aa81b703650fee4ad87dd10a50fde00484a2879f0f3c602416b82d6323a1dbc3b71e890e9e1db8f4282c305846184389874e3102198ce37066238e219fc12f067e0e221f9cd6f0dea) (q (ReplayFast.packedGroup 6 0x12da0e5c1ff0969066e0cd81ca83130624696416982d234ba25bc64f096d07de3278ee483eb07d42e581f71c411b560fa8e1c8d7307d470d41fd9d4a07f2359c0e50d7115de2bb8ad885470a8c3b78ada8b23164456c462980f61aca29ac29101aa142a0f3c7db03cd100e2b987730be6100a260c6930a6a13020b3c00d02cd1626446858888a3114457144498d2218a432c84488a831a4c2a0852d09811b4e1ac835e87730f141dc461b8c362b7a1f2c3e307ca0492368cae5069e10f2367c0e7072d1b36146834c8d9713ac40b46c58f5a29a446546c19d4607f235fc87b0a9e099235ec05900651aee149828b15dd1ae607381248d6b0f1c1cf46b389a218cc4ce46b18c5a1122328c9db0f72273224bc7ad0a7d0de624b84b480630de41f88ae2805f00bc0188220830f1ebc0c341379d22194475081368d5f1d8c200424b84962b7a356c69f0d3a049a355c0f502550de674483791d151aa63208ad8880310045c484568d4f38dc5a78e3880731f9401c469795b2256c212468d926a24aa2bdc57b0a621a3434b46a595be35641f98d631af1188e56d84ef0c451a8607284be84af095412b469b95ca11fc0eb84608d33222444681268d2f22342a8843887bf35fc1ef8d591ac51a5626889d08d1f1dac340468789c60542341c1750ba604aa340c93909de1702324cd6f0c9235c233fce951e063a8c77981fd0ceb193c7714673886a05b221fc761140210fa338cb4506c919be29c812a8cdb052c4cc466b92a6237a01bcae10a0e00da1edc77707b519a63b1814715b5199e3af853d0b7d065656d841d032919964ce8b7d1345065602481948cc31efc238465f828e0a7c10e465d8fc613621a8c95306a10a0e27782828caf0d941b4808d05ce049232ac3dd1c81043640c855b021a04aa2c4c5890a5d0d562f783548c272b642018b6f083d011e10e804704411336572861307da13341a7461395ca11bc244846303c60832266c20d099917fe10c859e8b2b162c32d84fd0a0912ce237836088a724fc4a48af0840b2b8c2ff845282d708146868add15b633e42ec816b1a2a34a214dc29b0b29125e30984b2826f184c09b43c5840a125a0c6c5cb0789058610285cb02c2063471641cb8b96072a1c4c20502c20e246c841f58b9607d2251c5cb0945062610281888ca708140b541a982c208140d44169840a05a20e3c2050b9605840e343d7840a05841eb4387840a05841c341fb82c208142e581fb1ca50ede0b08205076d0ed61028161076918560b082050712362a16bc20502c20b5a0eac20502c207520e1c20502c2070a04bc20502c2025a184c20502c20c246b24499801612621dfc29b077d044614d811084030a6c10044b78c2a12da25ac615096907f630981fc83ff184c75481fe8ca3185476a464f8c2a3b5a326c5790afa049a0aec15d089d192e0858d7c8c931c44386812a8c8f04ac26887b7139d1916509840683cf1ef40f3445188a62e3c228415b885e056c0b6447395b611cc5be835a8c8735bc1388d7086030c0418381248c8332742fb8c9a8c73316c2bb8c5c8c6f2b8415b82848c4b2b6c27186238ed61102310c161040a343416b461f92a624aa27bc4f709be05420afc15f036118761988e2b1c1e385a30dc477170a0f6a30cc7db0fbe049a308c0d5052209fa0fcc7a31335002e10281f90c32342c30b8611001518660c4800a8c2f176467b46159d9e25ec7684205997e052c660416182c213cc10246139d5a252c755461182d605a2307c95b15b118361d683a08207043408188e08acf159c56f460b807a00ca304c0a3015e1042303c43b0142109226ec12b09ba1ea408788188c0b17c405685c48ab317c427585590c072dac2e046018be617d457845ff96da0cda2fecad9025613ec1ab404f95b217bc2a3843a8043008402780328bf710bc20942bf8ed613bc15f45eb89e600ca2f4c0410065179e56c855305a917962fd85f915e1167611f859d025516de11f812b0f52206204ec5b71031020e04e80828bc72b8415b827c8bc3154c46f45df8262049a0e6cd1f039a34820bacd6f0dfe35c20a9ce7d1d21025e0a9809702e9177670b8e2a8bb7347c33e8d208bb3347c0df8d208baf08ac06d82650f72152409545d59a8a35322e9cd6f0e0635c22e8c47b01d60f6a0f4c337018e0ae20f3c79f08e107760f381e90249076e0ed81dd024917364278b9510a1172e6ea87af1bad030e47480c311bd16e66b7870d1ae116ce37685b28b6f2d9c40b45b58c6627744cc448795be1bbc24345b38de62bc22d6ce811d29020e041844a8b530c3c29145a7825e04922d2c059099d168e054809f0821168611f812b0f6a21522b2cb730a9615922cfc3ad072d16763d488148157110405584428b37281411d45999de63c0a0abc157025116561df820102760e9c0ce83030345164e378812a8b0b0b04577458387362d2c1cb45719a9a358a2b7c685088915b621784068ad7030c2a5834515bd0ad656c855311ca041415a843a8ad314ec46545678de2152c23d4565845604ac3da88e88ac714c421c4561933603c44d1455f886e2dc4201455d8f5a156e40880ad1031156627585f10b89155e56c85ef0a9210ea2aacae503be1536237843c8a872b8c3d68a69057114fe2778a05102114be2a784388a53109c2094527928613bc292c53d0ed6) (ReplayFast.packedGroup 6 0xac41e4442380fe202a1ebc3d70216108a286c33d0a1921863dc87ab08bd054e0a981fc82d705ac3ca483d8ae61ddc41e45e98e1635e20e3cadd1a1a17640e34301860217a242bc4d7090e04aa427c6010f011c2e1f98d5a8c8f1c2c0c641078f6e041c4e943ef93b61edc4e94261811e01f4042864684bf35bc6b8864904c2097c1f7484783ee3bca146c28d05111c2e2a3842287831a2c1e046399c6e38e43858638908b13ec30940a9815216fa3cccadd1a1a17641c346558caa1e62420ce2b1069043e3c3810b1af1041e0878106907f364c38f483d8d121d7c22c40df8f8a0d5406f48399a521e5241ace410f3120ce0bf84d0905f078c0f281248ddf18f44ee86330dde113214dce45095a1e4c1bc8e6d09723a0414d421f843e2ca4110482b8562353a414c77315b1151e15883ce886f151c21b48279c3238aa412ce410f3239a23d8c4d1139d1a0e3d880050d051e1e6a78786853719fc14d47879ab21a946b187869043363c0cd480d98e22b64642864107ad0ed61da818c8b3312e433a859905351c1e2758812878318fc35842a5854a0f0438344c1824e12362a784c089031204246480b80f208ac2a4832688a323cc228480986b2118a401c3d500651fee56c895f0aa610ea3f8c14504a11fbe27485f103311f1e15b8ade8f6b1ed43e347d98d760a2206dc7b901b51f5e156828b05091f561aa81988fa71eb41b346e38d3e1b8a3e3c7c70f8902a605485c28fa3252c49a83968dc7154437147cf845614e419445438ae62b62249c7a30925069629e8542832f06940cb47cd8a9e1b823e5c3a715bd1f2657081d10c6d113e0f1844e8013258c00447c780fa02143d247c5809e17f23e1c07d0bf91ed603d807f0f4911c63d5876c844f1e8c3de8470840b08141134107820e1a8a3d9c145036510de042807f06aa10dc5b4804e8f6335bc1368d708f4f2dc421b47a589a2274c16687b70c7a04aa3cfc4d10599113e0a3844e8f3718f4166454d95ca0cf42a6478395c20a3415582848e0315fc27285be8d4721445b488548c73219c09543a78f82257c1a0c55314f61b82181c3a7060505ce1a0878302e5188635186390c410a6e3c1829a891b0d0424641618d4618e43808160871318e4351838889570d04255431b86820c6a0d4c63903510f5e31c86a307ad0e1e31c86a3070d0ede31c83b6876b18e435183b48c2b18e4351861485af18e435182d683ab18e40ea40978c72025a158c6a305610c26351863906111266351849880171a8c0058d431aad04ee3c1813a86071e0c18147998682395a3cbc6a31a811e563518d3e8f270d0472c45439286150a3c8cad90eee0d543c7c0df08751e364af84fd1095118e5728463167a10f23c5ca7d0dc1164e2b983550b9107ee377859281f32b642b9895f0aae17f2075c0eb01f2273a0e3c6a3068218e40e3848d0d4e07ea3c4c10b1ab11e1e6bd8d45079d0f9e1f3819a8f0b0d643d689a28e8f1eb43a346a78d4e388a3c1cf4714fa3d221a0ce4d0682393443e8e4e86832b8c1a08e4e87bf35a41ef47818b862d942e342718ae62b62136c27104da04a2351cd3503b234da325c41d0811078656f8d5b1ace192a0ecc1e115c21a8c0ec8ade8efb19d477947798fce1fa4093476f810a01f4268476d93b6268a3b4c42303191d9e4ed86648ecb238c5d288e08ec3281c20547579272252c1cf47558c722b64642864103a91d4e12b82508387070c31cc63915b11c266a78d630e111d4635c8e2e8e9f2b8c4a1853d06cd1d363488693024d1d2e186840a8387070c04b8641190d1d2627287e51272205a3a3cae312620cda3a1c55311d51cf620e840a8e77273c5cc89d08e731344318836a8e6b2b941f0869a8e632b841478ae103be09fa1d7c3a5075d1bde0cd8d791b1d1b6637b844c83570744142419b8e02066a0b9c701093635a40b98d7d0946364c25481ab06361ae42568e2f06f2391425c8e590db20a6a0c6c70103191c7e38081aa89431c04250471d8e0205ca0e3c701038d07ee38081fa8e3715d449c892a8c1f0f5402c860f109d1c6657082b704f911ae233846b03791c5e235845c8bd701642f54715851e142a2eacd7d07be0fcc2ea4713846a11fc4e5471194f61544370470f940e0daa386c41d08111a1668f86851a411c2e71b886b1c711c260858d788d5702ac3558442817b23cc05e88e68e0f11b422e470593922eac4e5466f8eb21d945784227844e2b8a12cc0050255089e3378226840b2b8c477820484a709641298aee89e3051412744b7896e2d8c27847019b3a0a8c6cd416982d2343468a46fd867a167a37dc6350f5a1bd64cc8bab13351bce4ee8ae309a214e4113421b812a0a7c10e8b350435132e0bb82890502074426546ed8f7613f409346e98aa6181a373cae5041a1532372c99d172226822c3c5870b16049a0dec1bd03722bba371c53308711b8646f8b9f11c11b7e4b08953073d1b6e4af8ad88db339b47818e811de63a5436086748a1b0bec286450b83a2142a23dc177056e11ea16dc8f905b51b5e31884428c9f025410e42058f5608121d7c3af15dd172e570829101aa09fa286c3a9073d12de29c85ef0b89127e1118b110449126e24f849b1ade35c46b38d5b1682356225ac34f08b503162e080c50b7d047e0ef8288822f047c08b430b95b2143418541ff83fe)))) (q (q (ReplayFast.packedGroup 6 0x15b237cc6f909291206707848082230444181813a8f13151421c444b8f7a13620e6c00d041a023422541c59a3e348456e81cd03890f9e0dd80530049077657086b303ba1c62158c7c10f15066e3e0895f1095043e0e183c51a2a20e41d982b1021e35141c3819b0f120f9a445c9610aad036e18780da8b7b250c27785bc903f1f7444543f7878e11f41fb47ab82ee262a15ac9570569036e06d8ae48ecf1eac3b3413d88ea04f2193c1d71ab1066618d84ac81b72b64193881f119a1d8c3f7895f12de25ec1f68a050332036a40fc57315b1036e39c822b15be09942a4812b01b61eac40f822c919b0e9c56c46078c5625e44cd4327864e2b62004ca7900110c9e466896d0f5a25bc4bd83eb07da0d3c28d822d0c0e0e9c19346078a36263215ac607056926262a488e0925f0fb44b748cd940a1eb44a184ef05b922960aa81289143146c1cb489d8bb61a1409540bd817a23cc194489b8a0e2622221c75d0c6a110a39cc63113ba0daa2c2c73910c10ab61568584910714ec46647d5910604323e6c87514be23c43a3417382e6345449747a392ee1e8a01dc8f1007519963e68126892f250c24b40db89a20bac1b585130c6208d406d4199833218ac3b185730fde1f541b5889d096e134206dc22b01b604aa0ccc7630ae61fbc11484e3033217bc26888a50cca228444d82d2914b229444e82d28df729a437d498d861e25b4119497195be1ab41ed44718aa62b7a175c4d1134211c417546258c4a049a3eac4710faa18c44ee89a08fab15cc3ea812b09c612dc114889b12e11f563b187d48df7281437d4411883e2de420847e5928613bc16e41c5838a04a201dc8ed045613b401d41938fca064a14ecaef04a60a7411044c1845213024c5c14502d9262631584408a07078c28149878c2e20e21adcf0b040100ee01d835a890711dc2418b8915bd260e23c835292670794040481f925608ac09682650d7e1524268886106d618ac093881f0cc124ae31889dd133d143e2a9822b0f7229ec47544f78c620d52193c30f07620e840f2808908960c8443a832711da23bc478842312c204bc2c78adf130e1dcc3bd850f0c5618c40958933130624ac330872b09ed261e30384d10cca144c11a898689ef13dc09349838c561de2499c9331152260a287c50f1406143c531899a930f1f0437049858a9e237a4c1c2ff0cc9220e5d08883027e00e40c949818cf618024bfc4d10cc920ce4eb89d9106525f60f181e5061925d653488d492e722a41158631133110663ae874d08ad067e20e819e854b106415249718c56266a0b7c77702dd25be21a840692db016401f496b8ebe160422b49699af21c7a136c6ff04b209b2305c51b0c15259e4e98b81139d22f635c88bc92cb13ac2f885c0918b15f446249638bee03da26ac4d515bd1d3e5cf874e92bb3914255494d95be2532493c92715b120366388ad9190a2034320895492b315dc21b49558ed20fcc44b494d874e2b624a2ca07083a24ee3d6881090371eb440d419595b60a7c0ca44819c460f7424048e59286139416e470d860a1c32471c8e5172a238a497c8391a9924b63f08408924f257c437491d90be173404f88168e171f6c3ef88d4866f0fb41f5833683d329a40f4445187ce1c2c0cd433795c21acc39841e98a761142086c1e9021a0cda0cbcadb007a065c3054915839639a40a9886292133a440fe490795c21acc1654903860a192a0d5cae1056e06aa480c14702851d6e3ad85c291f71b5471748f99d2607f2154c2a90e2d15a6479856891ef0bfc57889fb133d23d626d865d024d237611a82e091b3281c20e89a3133603c4086486586361e5c43248d5824e136c316899a8f471e8c33048cd8d1207ec36441a386b210f209dc13b034523263598714857314cc15c48c795b2255c43746a58d4a2082462c94309ca199a461c54d16b20b82460cb59087922fe04b83b2917b38bc45dce450f2d0b8619e82e0916311bc04a8220915f383c44c48ab94f61f04382410f9a8a35341e4810e913f3a0c74a4899879a0f7441a48979a8a0e1c3b487890c291a6e237869a912b23cc47346e38af21b8a449cefb13be3bf23c9c3d5084910de21b8ad889432b840ef85ca83eb12840fa471d8e3a07d2251c4a10945067638e84a2827704ec0ce44ab8f2612aa448c7931cdd1e5e3c98e6c831306243cb416982d21e5a38fcd950e3d1e56695879481bf037c56c44b5896a2b92113c977044d124e43b84928f0b281c3c24629883a281c3d682dc8a6b01fc31441d183a214d241ec83d15c10f064bc83c0834b069457145958fbe16520adc15b15b9100e2018ad88f0f1a744bc863f04d1017e1ea805e829b052c0a645e98bd21e1a1ebc22d08b506361eb818c911724c430f421b88de086a443c33d075a160a1edcadf0aa60f6a442c9dd0c761cea440c0f309a214e43c0487f95b21ddc07c46158c2a0632384cd7907cd17a62f4870890f339d473e486184561344430812a90e70d142894257800a095a1c4c33d0305066e1c4819a90e313444e9468b95be18fc345848283572b8414781aa90df2b642a98a7b009e10ec30384d10e76274c31e87b906a921b656f861b084a18fc435c09b024d21a6570828f03be0a1222ac54908a91e9e56c83550f4e0d5a433c0f5139521962568e8106f23a5436088639dd63b6c05d85989017) (ReplayFast.packedGroup 6 0x22344c248658f1a136a105c73515ba09ec13c8ad910ca257c262814b02b227741d388a9116a0ac4190820b04a122d6105824e915310f41c6898f0f5a2662432c54d15c51e4e572847f063114060ac85008e6b2b941f583ed0d651b8e0df867d15b51ac6093803913d10dbe744836f1d1503b629c80ec8d472b8c04a846f05cd17d656c85f512a210ea34fc3d5142605b2311c9a316fe267a305c34f15c9161e503851e8abf157c56c4491934a1ac2137ce4510c9095612a826e821f176408742d389de0b4a244c5370f011156509840e88832b6c28383ff940a18d4311405f95ba05641ff802700bd0cce1ea815a86131efc4e6417f8a6216220b9c4ef088103b62f788f308a901d617e8add086a101a016c30912be04bc43d854f04ca05fc03a80770b0e1eb44ee80ed12f60f841f5834f0cda0fb44f78a63116a22a447888ed12be05cc507851706e6281c016877312562b6c3c984ce82e71f044af82a70e760f54070836b11ee2814016860b15b503b60ab817f032e075c184807b00fe0ccc6868add0f8235142a7895f07e239d437082b102e612241ac864501da1244351466d8f8229e450889d289231f7474e430982fe065c0bf89dd0f5a04bc25f83ed060a1f8403d895f10f6153c3e0826515ba1b8c56d86e1140a0c240b9809c832f153c56f877714f61a7c2e8417395ba05fc0978a7d14f62b7c0eb87ad13ba065c25f83ed02861b8c244814b15b60d640b9419782fe29f40ab8a7b15be27743d681d711ba257c43d854f04ca39d453c885f00fe0ccc6868add1a8a0fc424881d710ba01d403b85870a9e04bc4af835914c6144c45a88a90e6a12241b9834712f60fb41a7802d0ee6146c0cb80e10e7620b4212419786d6281c5028197081512460768e9d0a6612420b9ca05133103b653d8adf03ae237472f8a7d13ba3b6c08581891aa2126479a83dd1c4627bc07f8347131e26644d1866d0c6203b44de814315b633e46908eeb1e16232432586531b0a383c0b949ef92f60f844f786e5142626d6070873a82ff257c43d854f04ca23cc11f87c100ea01dc2c3854f12be23c411584fb109a09245098a0f14221f8437089a7136a1eb44f78a6302fe0dcc3b985ec942b01bc038877912a6212a264ca7d09922b924f1cb91102516f631a88c28a4f2e0c222447795b2257c0b742c5858a278c23b40e981aa03a429345058a4e1dac29e8b750b7910c603780390a090fde15d843107ed28365728a7d14f612240f58ade9417152c47988ea93ff0c3420349f994f6272e3e089ca93ef2b740d88b0b0365099e2a98a7b04cd27d656c855312ae1ddc2c7843a8c23077c30849f392c20d024f8c3ed060a1022001c3130006006a4f7c9a3140e102a38dc95b0fba1c6a4f6ca071426103a4f5c567047d02e650380b893d31a641774047812a011a4f3c7e1066925be503896e902f2e4440b49c5885210cc577497390be09224b5c3ed045924ee498893a89f30cf44c644df861e0ce20a8c4df09f205420cfc0db033e2b6a238cad902ee0adc23884248f8f2b740a2863d0f8e05b2282c65b0a09230657288c106bd2406279831f102d230e56d85070881047e147811e914f10bc1f0840e903f1cf406d8ada8fab0c1439e47cd8a621e020afcadd085e057a0dcc1b910311e2608585d315bd156e11f8248819b033426841898312347c0b4865319f233dc5998d20890b2b7c53f84848843281c21040f18ab603c23adc7d515c500ee01d8ada80a7014c56e445188a2043a184c8a712e50b5e16b83088df31d8c4e2412182421be20e6c1e50399112e4bb844a85df25dc177474790ea207a0b7c16f15b10ef64b58ae0833f0bf40cf42a9877a0aa2170c2e115c91c0e4618ae48dc7074c48041e983d22b8a34dc69b15c916963a38ae286332b9418c845a891b1f34571441188222b62200c40115c10c4618885a484db1c0c136428790f61b8a0abc87b0919007e4a582868037055c7444019803600640e2401d803e00740e2402d8be61d6a015c02b005a087a295c52b0f1127960ec835908790dd631386e4846b08d41ba42938a9e136a09ec29302790b9e1738ae293c7076411a845a8bc329ec2f04135826a0c4a4f0c7e1131d2746509884c88332b84283841893932b94417854c938f12fc37e49c585461f224e1c0850b8521ae06e886a93770eac1d181bc935f257c56c43618f5e0d820bdc255036e05ea0abce8b0062055a452c32111c1170e56c83550256152420f42e785ce0d820dccb65102905960dc81c902c9088e0eb82530445014e01281b100a62292013c1b1004e05b22e0c75f0b82170c275853709a126960a2816c93271d4c56f498388fa260a4c8c3ed079516ce56f85b30d1213524c7ca07081126361ac84628c9f0a4423781df0c9d011e0ef846f008d198611a845a85df1e84330414f927215620a6c14d030e0bbc0a7426792ae099a35ec059004919c614f864e87cf1574095427795ba10d41f34125824a09dc35e436395c619c41b145d59a9a07846b485d4931714f449a85c2872b15dc1ca45e992c2255c1cd430983860f1468a88391a9e0c242f4810e82230804088467789de281433b44398d2610e24b7c42f07c2103a4b6c429119b105c20547bd8852102a078c99b134603c41bb43e387c60cba365c85f0d9511461c384508c2b356c30a478b897e)) (q (ReplayFast.packedGroup 6 0x257c37043db95b227044de897b0e061a6c0ec83da90cb068c4cc46af8a0e1aba2dec4e70b7920663d689311031210644685028db335642a3467993ba19e436c44d98c321362419c4ef1272204a410cadf1ab6042c40bcd6312d1025e04b87951a1a22fa3a7c1a515c51bb61dc882b0dda33da0d2c7ad14d21d3c0d24669893219a23f1c6e115c51c7622e86210936078438e449192f212420d4c78b03511e5e72387968fa7391c44844ab9c8e12aa36ace451121129636a84a48f871b5471846b98d72129238fcd7b0e3d1e3e6bd8820831306246a846738312354a005c189001505a60b48d508c4305a46a9445d82d2002a1e4c62107910f3e31083ce877318846a741c383860ee21e2c1c30789025e04b83b8846f08dc572445192c2117216bc2d708a118463088ae286eb25e41ba443f8ce62b721fac88907e9095612a8ade8863299421f407180e210c2280c78f15b10cb6509832c83a7074c28047bb92ae22a2225c7db08951e8e43b87a28f270c84281478d8fc60bbe44482ee8c3f1f7430f45bd95b61d742de4669893619a238ec83f0e3919a6334871c8f17025c1e245fb87c217ea1c6cadf1ab6042c1c647438e8635f23b6cadf1ab20fcc1c640ed8de203b23a1cd5b1acd111e2238ada8c2b11f412942c795c20a3c1634387870e18520e6c01303991cd61618af1141e215232fc09508de078c32f461592aa1852119c30504651c1e11f88170b6d1bfe06084d080c7018c17f461194d21f4a0fcca6903f1079e3088ae481fb25dc24980fd03cd10b6216884a818b13bc06244d795be1a243bb84d68ddb176456e46cb8ac204320c1c013001a08640c143bb87762b8a341c76900321a14341459d95c60eec417452794f61d0a23aca050b3911762a988e087cb1f84187823f08ea092418b86cb07ca1bb43f0830f047e11d422e86cb0dca0d6457281e511810f961f2852713da05f409584fb15b1149e3e08854888f149c22346ed86922b92365c7e1061e08fc12486cb09f62b62365c12b0d9608fc56e87e1061e11d43d4876d140e229c57246cb8fc20c1411f8997132a06e223ac9bf1372215222ec9b3135a21521bac9dd06e90a8623a82a10756117235fc30508251abe57085810d5d180e30185c48d4318b427f469d940a1ce2346cadb00e601bc50284e711850c6653e831884b71bfc12d8ade8cd73c2c57281d71e6a08e4431461187c21e4a004ca110ef62a640044427884e23321ddc3bb0d45076e3088ae08103076c04046698baa20fa2c1c94b0b050cb61ea832d054d08de26382368bf31ebc480406180c22b7227bcadb02e613dc17b4135826a006a2f6c0911429140e3e0866a87d30fa428144a7875a2282252c4a5094e1a9c71743279afa0c9c6b34495886a27fa1d9c1c307650ce64be83388243154c4af85ec8047217442d8121004612522e9ca7d01fd05d649c87dd02ea174c2db45df8fc2156a2dbc23f0e0e16da14dc6b9095238bc18d829a8b931ea44ed862289d71b2c42f84eb13c515b643a868c898b345441c4421907e077c6c243f995ca0cf41af42f99426101a07ac0e301ea0b3215dc35505f10aae15582bb15dd07e64bb81f887eb254c3dd88de871b359c6be43339c460f744204309869e16a213dc07904f509be70786b904dd0a4e29e85c884f701ec3e1410f9a1a2b7456d8cf9021d09e61aa830884df3b6c71183dd1c5e12a413741cf900221520dbc43505fa1cf20d8c97b14260fd44e9412392f605141fc89cc81bf13444b34063824617e4419406182aa06dc4fb405f8dc606c202bc9db13ba1f12016c4fb12e5000656e80df15be1cd413d80010ada0e3411b400195ca1cd456c8add0b52039c02b8001067a08b4571813115ca00b430c40018e6a2b742d480570fc219143e0827b15b2257c000845b17360a9c27d8333010a21842a68ae280af037c56f873504f62b742d480e7000209e402b87c115ca2b644af8a13049a1e3442a84fb05260c6422d8ae3045a0d2c3d1822b0d7e177a02bc3cb080e103c1c686a1087a0564262805f00c606c40c0806100ae073c210429395b2257c53e833307de0a4c081433395b2257c095854905621534571419790ea065c57143098ebe12220cbc88f0aa9037e1998a7b15b21ddc0cb8ae3050e00042c880df061225e431f86508667164439a847701ca09e4199878b15b917463d481b882e705cc56d442d814e215215acad90eee154c15a4309800221fa0aec42d02b9082e1878338820b154c4ab8104832f09ec39a854c82bb0c3c20340df95b2154c571847701be257c27e86ed11de08a4473415b95be1ddc2a985d08003057456f82790b222b6423b83d509fa082c34e86ad00021acc0ad863d032d082e56f85530eee29ec2e8419795be27740cb8a7b09b60c24093415f92f219a20aec15f02ba0d6456e89dd041519a64a987c11152136c3bc878c84171f0439a827b15ca283421e833d15c6039c2d4838d045a2b643228131005a274c30c886482bf057439a8ad9116a082c26d84fd11ee257c3e08add0b520a9a0aec73504f609e456e856d02be10bc371840f140e039425f815d029619a40c083d795b613bc222420b91ee1cd40738ae50f82277413d89d3041629f41eb48f78e6a191410586a0916b082c57287c10e6a09ec073822d15b2116c36d854f14fa1b842a68ae29153) (q (ReplayFast.packedGroup 6 0x6ec707801b0d1a385c25682ae84c31c1453e82e2823b2b8c08e897b1cc23c2c0bb80cd02220f5456f83fd0e5a36146428d0d0f16345445a871d0f82026c394872b1cea19cc50f8e9d05be06b413081110e52026c3958a1f07da0fac19e87c1019a0c141d488a10dbe2b642e787cd0c32073c179426194363a2474580030036241403d81bb04c10abe7408e2b0c4909863d9867e835b3c2c50982630faa06ec00d8a1a823b2b8c19e8adf08de118a088c111034a2b8a088c17707aa04441398adf0eee2b62088c1110eee2b62088c0cd15ca3cd42ec8e751a1a002c642878b1a2a22d4339849b02ee1d7c1ea8adf0fc60ff41308f0b055e3a7416f8111060a101470781ad0922128c0dd81bf003619dc67c88bf105620841378e6101fa130456c4111819a2b9413082af05be3a741ea897b067a2b7c3e08f351cea0bdc1de872f023a044456c43bd82ee2b7c572833d0f821d7c22b83bd072d04462e7811108fe0b8a1decae5067a075c17188dd08fa11e438289bb0f650bde785817707aa2b7c1fe8c850f16343468a88b50fc6176400586730936284c416883b04c6145c3ea87610376062c70781b9003633e425187ad117e3984415882104dd0b7e4bd817707aa212421f8271061e051456c873b0ef6173c08842af819a2b943e08adf067a09844a989390fba25ec16f82f302ee0bdc3ee83d5142620b42488749055d0bde21682f71242205c53e82e285ef2b9406681770ebe115c08f83bc85e725ec3af8305083a145c216885510b2201440387fd0c46277426885370b262b6216fc7dd019a05dc1ea8831036e10d43a48491055f19740bf8ad884c32b7c572833d08de118a107c30f137104464eb89d9067a0fac1f684a70b82114c41440cd819a069457140cd819a2b9207dc8350fa503363af80cd0e522872066c75f15b6281431a894b1db60b7c395809b0cb2287c74e872d1b0a3cd4785833d04c2388c6868c8507ba39d43c58d15116a05dc1ea86fb1cc2033456d8a0509de0abc53e8a7b05c62b7a066c31302220b7c395809b15b6196450f833d07aa0c141078ad90b9e0bdc01f80cf069e0be406680fa8223383c088877715b10b7e3af8a1c855f2b6c31782d9055e111437182f3035a284c4e5426195ca210c4248adb09de05dc3af83d5061e036c21a8ae304e20cf41308adb04e21d7c50e872b0136196450f42619366281431a84070a1211144a582df0f5625ec1f5867d0cfe0984253827915b11d2649c809113c61d2241bc7ad12e902e61158535017216d21b0c62306b20d82379c51b110d115e2c8800108ad1a3641688491431189641a8e951229187647d861c8ba7385c34645638d520ee2260c4fd09810446686800b0ce6126c0ce84a9063612b41bc8adf0fc609cc41f8eeb0ea202ec0884165905627ba08bc82b101503361a583050796263c2198429022e1d7c56d863512960d2c3e0817707aa14f4534887b10ee263407f86c90a0e1ec44bc8787028a2b7c0d98479019a059441b86df075e125a08bcae315b21ddc56f846f08c503ee1e98adb0c6a0c143af8409131e252c07d897912ee193431285630a9e2b6207dc7c10c6a0c1407d83a9067a1b7c2e940fb8c6a2b8c29e8a690e1e1ce417586c913ae1bcc11580fb018224f44a388e3022e09924c6c1f910f61892438c63f1155189656d85070c4904064d38100902f030c43846ff9a9a205a066c6ff0199028605089fe8ba7174c4c6823515be030c06f45d3934227742e981009297028c04f8444903f10d440f468d8f86252a17bcadb0c6a2de43b9877b0ebe2874502868d05ee1f343968949127e106426d82ff0f42267a510c2f10675287650e8ada92a3385c36087c312a10f4e1f083d2943f1a6430f4a1d8c6a05ca24ac9b309290a4e050809f0525044625c88bb022119de31a867694373cd40f0883f04dd286671c8e231179285e4bd864a817325ec05c4a158c661b924ffc09f0b8d1ec64bc82688f2f361c0008d848cff0f843d8464795be356c08586468c3b22ec30e879682233a0433f811093df358c4f4c10b0ded27066a288e48967025425949bf87223a723e6c75f0f9926f63b68d450ba926e621a840693670c3c49742938ebe0a4a3dfcae5105e1c0a32ec1270d321efc32e49ad8b220e5a4d2c00f098e050a4d1c95f0bc10cee062833a8c3f24e430f4999925600d24cbc1770eee09f2450c305076222824cac23f1035261656c89570b1e25ce3bb86e892df036c1888ada86af2b642b983568d7f107435f495592ba240425545ff819e17fa4a8ce951d02252e45d879712031a9c71548f78ae612da3cac30f086a104a0b9cadb140a05ca0a6c4bf066901160948045008605320e1c1c30f2a34341d948ef8aa61a6a2fbcad901ee15cc2fb850091cf0d641af40cd94fa11fc06688e08dff1bfc23fca7d08fe274a12ac32115be0adc12a48e590161bdc3c788cd82161b62460cad9190a19041db48b59072185c04b42bf875a252c15f48a98a8e185c1e748958a922252448c55109b51abe3578ae08b7b2b6c50285bc87b7224418a831712f622d456e8891060a1eb457283db1152136c4b788e4916b272457148a98a9e2b62448cae5066a2b72221c44315b51f8e31081e087b72b644df89bd12f61f8c1ed8ae315b226fc4de895f0dc11f8e5708ae503be15344af87e28d37) (ReplayFast.packedGroup 6 0x2b7c344800b12860a4c060825f14f6159c11f8860835b2b94005894305261f0456c84fd16d2055c3d68a69034a03f426d84c10a6a1a8411584d103ae23744c4413992f21a8208ec3d5028a06ba089c4ef08e900a649c858280172b94014857901821a4c3e08531025e39d4730811315be356412f83f30af629ec2a88d0d1d3a159c79a861b001608fc24e8ad9190a1e445b484fb0f16276c0bc88ff0626345445a86210eda047456d8cf90bb222fc4158d6304c607d409c897b069e0c5c1fe41399e16083c481826e823b3cd47858ae3067a398450282bf0b9211bc1b4897b136e10f424a8855084224b40fa831d04dd044e57180290af2030434987c10a6204bc3af83d515b205fc5b484fb0a5e153c2ab843b09a217cc089811d09a20cf43e0863308de118c4bd834f0dca19b418b84cf14ca298442782c313f6283c09c80e30cfd047607c823f02f2233c08e897b069e06c42e483170ec10476571833d08de118a089cad9067a1d7c56d8a050c6a0f5c237846312f60fac1a783ed0dca19b42e48317094e2994530884f0cf603e2043cd15116900a65728ae302260764014897b0a9900a6014857315b100a673080871d3a2b8c19e811300521f040608ad901f213f42e489db10b205e43a689fb140219b447e844b0c02234428040299e6a1a2456f81d91e161f041ee863313ba1b944f288e707d629f423f81b11092073c5028adb0faa00a2089c11309b613f456c41138a8604740d680c115be29ec2b3823f037628044fd87c115b203e449387fb0aa605e450881130b6506b60d6857315b106b60dd8a0113f604743e080c10ebe06b456c80f913b621640bc866d11fa180428088d111ae112c1f78651024621ac34f82b7081906b60dd8a0701822b8c08e81ad067a263c4f6892d062a0c5c26483188377047406085c901f106b621a830f0ec2172407c411d823a15cc56c411d93ba34340058e61010e3a74571833d03fa030431986e5046a0fac12f81cf140a33e4329816b0c42126c56d811d1076221430c411d86b23cd478587c107ba1d7c08e802912ce274c39d847f035a0d7c74581eb119e1034225886a805334340058cf90ca605ac310849b15b601ec1ea8a13005206fc0dd86ef026a06b208ec7d51426047212fcadf14f6121a0e7c9dd0c461e842208d0d001601ec79a85b91e161f041ee83d5039e284c01481bf03761bbc09a8d5b093a097c3ea81ac84bf1d7c24841cf93ba18cc44289d30e76049c0e7812d098d08d619e84f9046a121a0fec9dd00f61f04060875f07aa21241388435061e07f439d825f0ec2103431187a110d5097e03f87c70cfd07f621a830f080d0446042827881bb038c4334087810e1a4401c82ef0e9a13f456c4087927203043e087dd12a60a5c22081fd15c62b9419e808712f611bc231408795c6037418a8317010e10144e440878182037457281ef070a0c5c18a8ae3052e11043e0833d07aa00944e4860b15b213f432e862d022203e400288590f52276c22f84c3133a23fc043835906c907f656f8a7b0ace121c11f818b0faa13ac3a484d109b629ec139865c8317284c21a88548223277431d837504c20b3206ec0c112a61f743e080dd0222284c42a885915b203e427e88850cb9044649c87dd07aa16044a980c10f820a5c2208ae50ebe037408884eb1c1e388c76d8d0d001617641ee8f0b1e6a39d4730840b004a062c0dd818519f205ac09a84570ca618846c284590936067449084a9055e097c18d883f095a1d4445d8e811d2a072c43181fd1d2239f473488351c56385c0b288bf1909037614b84410fba030442480dd086a19743b088850b9203e214bc889089509ce31f82cc835b388c7078d0d0bb22b7c05d8edb1cea3bac67c816b0ca61f8c14d84a31b0a09bc0f58001052e09cc0d644918a0e19da0dfc3d5037e0092235c07b00fe147a22bc1eb05bd062e1ea818b004905966ad816515bd114e31e86ea848f09941a28246887f0ee430b882a8287051c0a1429b8fc61c7441f829a87fb29ec43782cd142618f43b080f90212188a1dec1b108150c6656c810701f106f623581bd08f20d7a17bc00107110bce04b8c8485bf0adc000828884bf0abc12f8742855f1f0453d88df01861b743cf427398e20eca131c1ad07e625a2130ca7d11cd073e53e89b111ce26820d9c01d0bb6000a0d6c82b104103061ea817701821a2456f827301821a4434981ad0c321e8c2608ad8835b05dc3af80c10e421a2456f8ae515c628741ea83fd1e16398434986910c323214686878b1a2a22d43938d850e3a1f8c41f8f3503b219cc73a87c1035a030439286910e46287c27e8ad8835b3a740d68ae505be083a0d6c1ad023a09bc001801b13ba06ec0d981450e0a273c4bd8318823b1f0419e830507521b7c0e7811185e6240a06ec831036e1d2206bcd6313d1030657283d5018205dc1398adf0eee2b62066ca0701fa20da060c0c10eee2b62060c7c10222026c394875f15be033429e8943052603744bd81a50f5a29a429a822b119608a406b86a10d92075c26880c111ba26bc37040dd834a0cf42378462819b04443968d85190a1e2c6868d15116a1f8c41f8177019a0f5456f83fd0e3a356c3e085d907ba39d45718e61067a3cd408e865901ba33e445f882b1ac627a4252831b04c23b6c78583d51426212413187d51c46))))) (q (q (q (ReplayFast.packedGroup 6 0x14b419d85070c7a03bc05b84828a5b2b6c2778a2086470c3c19141d59a8a33dc0e18d4d15b6050c0ea852c8a5f1f044f9452d8dee190c6a288e50dee14663c481c484cb02fc132450f82d209ba27cce0f12a113760ef870289b30f0c1d183a087330f0c1cc44d788d60d52264cc711181131e3e7812a898b0de436083619dd60d82261c969119a1c7a15fc2bf1cd112ee299858889672b84073828089631eb450287e4893b16b438482ae816702cc2e3432781760c9a24dc5ef0f010e26182838883c319cc0f042ff9cd21b0473e82fe893321d421f449192b615d43e2448b882a1ef223ac9570dd111ae4ab88750a1d10fe53d843e87730ee40e142679112099a22fc7750efe2bc201cc03903b5117630485a3088910a64af858d09fa11c21b0c77d01760d82209c429082510fe3e089531415108e1ee86d4840308d409b8200882302b422f43fd909621ac38240b18162122a1b0c4b906c108064238200879300c40e243bf8f82268a1dcc6170989016604b861700b10dde53e8460846f12b42d68379046d0d8611a82019e0604ec10081ee86333b7c18c43339c460f7425441f783ee12ea193c67509750c6633a8ef486073a0c74b43019d0212c217fce811d2d0aa622e849c8543126424e426f88ba126a121c499093508d679a83be83df3cd418140338a2e183c01941ed86d607b20f4c97b0cfd06f603c84c2835b003418041019352040203bc07709b106a600985fe82fb025c2b1416789662b8a037c06f0b7905762be83fc82af18c418c4143819a0f22090c41b054101c62cb8070822b187415740cd83860ee2045c95f0561020e3bb85730241018e326832680b306a441c4053863612ba025ce0f066500e65728143009625ec02987ad14d20c3c21a8761133618b44b78ad902ae0fac1f6822d0a3600e406d81b715b500e602c803903590166443858303d21c2c17f405395ca012c0a1815d07d60fb41f0851b0016014c0a1897b07c2012c53487ad0a6a002c56c887508461242029c05312f629a43d685350f822b644af87e103de212c1248a1110be216c11f822b0a76152430884111282018c1bb40538dfa1d3a025cae5022a10d41878ae3075a050c4bd8ad902ba03341f583ed067a146c2f483a10a5a0f0c1e3804b06220aa41a784c7037a020c0b38321082210940bb89f700a6090c00288e70ec211ac1aa404b95b22b8c1d68115061e0cf4296814307d60fb428d85e90de6033421a897b02ba2b6c3ae863504de1e34502807102fa1d3404580590066012c22288c3004a1b8c446854106c1022e56d8ad9069e022c097877b15321462045cadb0c6a1d741f58ae312f62b641a784c7025e022c0b3850703da0c8435589d713b208d21b0c475025508d62f28410822b04540668ae4822b2b9456c82350f82138450981430ec22b8c1d6897b07d60fb419e852d094e09bc1fd81150c461ebc259423595c6050c0ae81ef019a2b920f7cad912be1f042708a1115ca1f84124885b15b200b418a831712f60fb40f7834f0a36059c1908411080613742f7843e822b2b644af89dd022a0c2a0a1cad902ba135c27c820f0f8203f44af87ad02ae29a45728143019a138448189ed0c8a16d446a8317062a0d8411684c9046914b62c789ac89f32b94571815d067a11bc23144e192be0a9a26bcad909ae055c07e844089af2b9457183ad15b618d4502815d09f20cf437a87af096510164af885286c31f7c13a823f080907a6479853b03d2184443e858282bb2b7c2968adf15c6135c1878ad90eee0d8426b815c86c3002c572836109c1135e5718adf0d1229ec57280cd135e2b641b8847709ae056c2c885df0df914b61d38ad889c30eb419e86fd073e16440b8425f95be29ec12f89ea89bb2984532873487cb2b7c53d825f0ace0f920aecae507c20572261c085110513061ea837080c305dc0304495927216da248c9530fba156a243c85f1296214a23acadb09da15ba232c2d908e90d864ab837083db0d844d0414383da050a1b8cad90b1e05ba08acad9022a0dc42a4841088bf02d4222412189f617c4090443f89a2285411f440f909a2e74428440d940e103a202c4e110290ff632d868682f31edc42c817887cf0fb44d243bd9c1e388c1ee88bc870b1d844cf43339c2e0cca1bbc7f90ffe188a137ca9304dd0aa620d82a885ff1eb45348761052e16d41f3429b85fe188a06bc3c51a2a0a6c1db843f01ad0c9e09385070d0d0c6631e8678838b176c34281c4822315cc03f811085df1b5448087d2855f388c47d82ae857f3864715865484b735c412d8d6e855f0f7445d429b930e070a14bc4070ec225ec2e441c584b20712149c82b0d4a077c6c242799c1e22bc1e687d284e72b8c0f1820d0b3909be49b843084c715142968438814f18841938420813f029c04f880e84c31da424042378d823cd42cc42358a921a6a0fec2fd103d07ae4b98ad8839f0ef420441bf88f211920ddca7b0aa221020d7ca07114d06b653487ad0ac224c443a855d0ad213720d2c2d90255033600581af034a15f42bc80cd114d06960d780c100160f4c4a18293037606bc0d681a483772b7c3448a7b04be159c19a88a70fc2281c1bb41af835e030456f868914f6159c12f800b066a0f945b48ad8835f2b8c0d6c00b067a10bc1f08407062a0c5c11b400b801615cc56c400b835a) (ReplayFast.packedGroup 6 0x25844ab8394830309c400587a682f70cdc2a641538a620b420a4c3ff15b5043e43c830281e339d418040c5829205ea015c02b018a2b741f483e1065e0c5c116842f081a1f843818ae30f5a250c0d1810f07b603c2087cae311e60d9a046c28f08ad00ae0628e0f18e20f146a2850f02d23c2c56c8641005602347118add07ba12c42ec8cf9038635342ea84a30952043c56f8d5b1042042c6b1875112ba39d41f884ad1a1a3b6c1d985470e12012c21185ad03960d844848e7d1cd612041da8c84821f00ac1d38ad8811b00ac1f88e751c1e31c41e28d450a1e05a40878add01b633e40e185d50946353404688210d72356c6b18adf0216031410783eb136623246c286f71c2e1f0c4aa84ad1db6176456c86411e1632143aa8d0d038e191c0b086551cd609e40c0408d80560e9c56c402b95b23c2c08780c51c1e31c41e28d450a1e05a45718e6102a625ec1f683eb1db6063c0158e2315ba0f742ec88c91b0a0674254831b05c239d468683b91a9a175441f83bd060213244e0804b1cd239f40468d0d09920f747118c71078a35142878e0f033a12a418d8e7502d22b741dc85d5107e0ef41808d4d12be29f42b989390fba00b41008d5b048a09040b7869f019502361818e9d098900ae0c7815315c6398456c864115ba31c41e28d450a1e383c1f583ed018a23246c2819d061e10d4205896d0bb211bc19e8e7505c211f476d812102d2343404683b906de0e8c1e18d4d0baa0e8441f8c8509921ae44e0831b1c2e174c25685ad039619ac4848e7d1cd2226444b864719f208c40c8802a830339f42d689090ac5023621a846f04a6087c04681810d7a0d3a0c0c1850302088a0c7c15312f62b8c0878ad90ae62b7c3bb88dd0aa61f044af88e104b603bc49387fb08ee17d407c823f1422283c2f9883b0f5223f40c78af084b727743cd42019a8a151c4e0804b1cd239f418181cb06c2242447c8313091e096c130418f940206e20a3c5ad028d054e571854c828f072c457814681971f0438287a5102e18fc2a5869911c217b406580c70b89051e734815306c104fe3e182fe821f31c41e28d450a1e383c6c3819d018a2b840b4873115b23214320818f19f2070c2ea883f0d72043c70b87c312aa0bd45718e5f0f5a250c2e9833701ca051c163825b0f3227743b488af1cd2080474e89bf072610f40d1898f08121e141ba838309b604fc15c42c7818a2b8419b873101ca051c6c38c71078a35140b4818f19f2070c2ea883f1c1e321456c8641021e0bd472f85d315c6143c0ce86b91c2e1f0c4aa828f058e031419b820f15b90b1e56e804b0f9239a456f8201058e0b7474e4147828e2b72100c3f104010bd606283370a990b763ee8393131e125216ccad912ae155a0c7c18f018a0cdc2a6418f89622b8a0a3c3e9029900ae015849f028e063c3a5428187d60fb43598322818b03143818ae309622b6a062cadb09620312064c97b05d5031614080c50ae62b62062c28115c615344bd82e114fa0b740628e9d1cc2388c7078c71078a3514287816919ee070c2ea84a307ba12a418d8d0d07662b7476d80bb1dd62b6c3b18f0b1a9a2b646428641034a050c4a4893f01922b7c6ad8821021622a41de87510e1239d411b8e171d123a2c01882ff120a07141da40df8c861462064cad912be1f0456d8763140a13bc07781eb02de117c06f82cd10761192062cadb0ec6281427789390b021a043ee80c509d616dc06484d10c620b6407a844c85bb0a04571827119ee31c419e854d1a1a0b8453e897b1db6398405d8eeb15b61d8c7858e0f078a351428781690386175425183cd1d3a2b64642864102860bd408589691cea1ae418d81a500521e5c2968e170ba61f0c17f823703660e1a0d2cadb140a13bc062896505ba13443d481a505990bd6571854d061e2b641408271067a25ec56f877705ea1d5c4b08171109221ba17acae30a9a2b641408adf0eee09c44bd8adb140a13bc23b82f5124d0f361408ae304e215341708a7d12f62b6c3b18a051272031456c896509a21f741c58832840302ec7758f0b113e0f34100428195b60a042588ae286cf14e41b343cd9cea39f2100c6c1095e07fc25c82008503383c63883c51a8a143c0b48cf7038617542518d87107e1ae45708f0b15b60f347118add07ba1d444ae87030a9a0b8476d897b07d60fb453e8ad9190a1acc48386410a5a0a041648adf1c2e05dc2ae8ad915b6281427789390fba15d44ad833b0f6a015c16c8b971399157674e855d1cea0bfa1e6cae10a9a0fac1f686b3079a178c56e43cd95b2190476d87031c1e31c41e28d450a1e05a467b81c30baa128c6c3883f0d723c2c6a68d591ac615843c78e170f8625541e68adb140a2b6456f8575067a15341f68ae107d61acc014897b0e0613bc4cb89570bce0bd446343cd9d3a321473a82ff1a1a156a17fc0bb1dd6383c1e6865504f20c0411b837907e20bfc1b0456383960d8217fce6105fd02de56f89390fba02da2b0ccf71a8a0f3c642455d9a1a156e6a28cf71ab20f3c56f8adb0d06225a22fc9d713b2117c02b455189e6200a2a2cc71190a1324454454195c21acc38c453b8ae61d8c3f745338fae2b82259cae1056e12ca10cc21907520e82296cc7103aa1aa2163c869058e05dc4ac40ef8ae603ba241c5f1108903be3bb8436816f2b6c3b184ef0b7e)) (q (ReplayFast.packedGroup 6 0xcf4319897b13ba1b9436984ff1cc204643af8e9d1db6023c03f8435061e0af43b08ad91e1605c4205847d08f239d402f80611b0a1e5c3a2845700521b3427b40f5859a1f0433680f50c76274c5078ad90ebe18040d285310c321014161877304b9017e56e82450482017c37741198ae62b6203bc78d12721d7c29b87010e9a1a6429586b0803f00ac3a780e9003e0cf411c807702321f043af8ad912be051c56e800b080a0a9c0c287e1023725ec322411981d215cc56c407781d200ac3a7833d00e2007c11c8e75061e2b7421a8407061e1d7c56e84350ec22b6408885431db625ec2e4818106aa04ac39987770f02053c6c2853d1cc23c2c09f401f803e2b7c074802b00ee2b74005847680ef2b7c01580e915ba06bc4f38178803f05f4074802b15be1a24038872f0af215f43a08077005603a456f868900e21cbc0d5833d07c219842b3857715ba06bc19789e70b6e007c1f2407789b60f043e0825f15ba193430c807700161e842e682490372046c507894f11b604642d941ab8e9e00aa0bec0e9005606ac19e827104162b640b8cadf14f60c3c344875f0eee2b74005843502e20a5c3ab817c83571d3c015417d92ca215a0bdc537093503a60be817b15b62b840158add059603a407380e515c60d3c2a6417d82f62b6c0158ad902fa15d434789390ed62b7c2a9895709de054c038814915ba2b8453d878d10da265c2e7892501ce03941c9819103360d3c17c417d82f62b6c0d5802b1e1633dc6388d0d1db6361c70783c503861884137819d0eda20fc35c8d5915be3a7456c8c850a0a05f473086a50636385c2e987c31cea1c0c77582ff017620340d98236835712c4571419181ce0394184413581e204d20bdc02b02f61d3a0c2c7c10ebe2b64088895f028e13841248a130fc206f414b812a82f31d7c56c887f0ae617440a3c859047e0d5424440b98b021d1a038c02b0e9e02e43af87c1028e06ac3ef87db0e9a0b842a6897b00e218cc4ee81850cda1b9423f8a6114ca1b1c50781a515b101c6015874f0a9a25ec03880b915ba06ac5cd87e1028e002c0c88179037b01f456c80f90ae615643b9877b12921fcc49f87ed053505e63e0812b037a05e414b88d313a106f6268812b03620a5a0d5c02b15ba02e4038814700161f043af874f0a9a23744bd8191035618cc4ee86e50cda274c5308a650d8e283c0d28ad883571f0411f840515b106962b9884e8323044456c418595be29ec0a0889104b504e63af8943118a29a43d1828709d6049c09c862d037a13420a3c7030e9d02e66c38ae101722b6c2588add15c60cf40a382cb01ca039c1a78554828f01c456d84b11cc2388c1ee8e0f18e20f1467b81c30c4209bc0ce84a906363214015817d07be20fc1de80f115b205243b58edb15be1a940258e69021e072c785814706c21b0474e895f14f6154c3e089390fba15d438d878d111a069443683fd12f6265c1c98644828f12c43818ae2817302e40bd8ae2817302e40d58adc81733c2c0388e2307ba361c7078c71078a12c467c81c30c4209bc0ce84a91db600ac56f8d59137a20fc3a8895d07e202e456e8d0d0bb20ecc4068ad9105612043528e17009609e473584af113e072c1b086c11d3a15d43a340b98e061d3a038c0710172051c56d80db15b9051e03887ad005629a40a380b90ebe250c29e874f04e202a40c2802b00e214f44a180b90ebe09c40548431118a21ec43b8229047a1d34350845911021dec56c41858d8a08ac29a897b0a99051e03887ad005629a405c80010ebe06144a1853d0e9e0cf418783f704e2059421380a9028e21d4362822b0a6a25ec2a640b9817201c4015811d8df62b6a05cc071128600ac29e8ad9023a21d42ba814f14d21eb405c86c4823b00ac0c28ae10e9e0cf418781650f06109c08e418580e2253209ac3791cd20d8408786c0823b0fdc187833d057a051c08e8aef069a0dfc09a4147857a0e5c1d5814682cb119c23c835e828f0aac1468aee823b0c3c19e82bd05020fdc187833d023a0d342948aef075604d614c8716823b119c0df407195b22b8c08e833d15ba10d4187802b031e26cc03883f70a46102c3b0897b07d6241c359811105be00a42ac851f09a2239c31184790f42059426c86cc80e32b74785811d031e383c63883c51a1a0ee4310826f030a1f8c2518d5b0c822b8c76d833d047210d41878e6100562b846c28111001620fc35c8297063639d409f814f0f1a192464284c90dda358c03886f715b633e470b85d304ee17640c680f1026a051a0b2cadb088214c4169407192722b843af84ef00e2054c20c413f9d3a018668684c9190a383c63883c515ba0ee4310826f0fc6128c41f86b90636356c32080bb1dd604fc56e8e0f04ee17640b285d3046e04d400d895f00c209ea09fcadb19ee035c44e818d1c2e04fa0c7c5770ae6178a0c2c11d15c60cf456e8435061e00ac41e852313660a5c1f589070d6609c434481110eee00a42ac812b14f6154c0fd8452823b2b8c187802b030a2b8c08e802a830b2b6c31a8a0515ba10d44d98407052e2b6456f8a7b07d62b6c277876b061e0cf441e85530d6600a44cb82e50c3614dc31e82bb02560a044b0845c823b137c187833d15ba10d410789b308160a5c1f58ad915ba10d456f8a7b061e20f42a986b3132e186c31e818104fe061408e85e70f4e) (q (ReplayFast.packedGroup 6 0x12f40a6813b03de224c0a941ff822a1a9c45d41cb839607fa0fbc5d30bba16b441286c11cfa04dc0fb425d839639f40ffc4b91212097a0fbc1ff108e07dc12e426186f21b0425c825f8efa09760a6815303de04ea11ec7f10e0908de53d823595b2163c15a416582ca2b9201cc03915b908c62a786b0845316b40ba422383de02ec0a9421f9db605d2105ca0504ea08fc100c4ed103505d677580bb02e901be03786b083f70fc444f416f806a114201cc03915c902be005816e80bf1dac4a987c109d202ac20884450cb2214c057805f0ef107ce7118185104e043c0bc81748143254c3e0842d014214c43bc40e995b2252c07441f18f8215d427d8605081d07960c881fd059504fe71188fb027d016649a8058838f0ab413e41bf822a06a437d8d44837b006420e851683731d9c12d812a836725ec2aa40c9819200620d3c2b7034e000438a40c985fa28140648522835713a40d541af8a2a180a0d6c019060a105420941ab8be2171a0d4c11702fb27a436c878e81af01e44e140b38b0214c44468438815b356c06b8ade8143028442680ad016501662bf8058827f0f7409f41399c46209c0be40cd878a012c31081390c2e03320d2c3070d9d061671182be83031dac3f7417d87ba03ea0bac6c103fe12e40a68175027505e673a814682eb1df40a981ee82c30b5c1c38e1902c105c603e808f08d5055600681a8810f2b743c5808682a73c0c1ad414f9c321f0a0a6cf0b0469051e255830082870c6c180413f92ba12b2066c0cd07bd04e641583de826b17c426b411d89222b6208dc47515b104664548adc81df003c0d6407381de2b62037c07300dd044600b83e68183012c68683b70dda030456e40f583ea0cca079c669066503064058617028502e60548204816f131c57140a781822b72031c77900c5020e17d83a5073101de072818280c3351456e8c71078a34341dc8d4d190a132405c405989c61492025c05915b9007e27482ba803b1dac277893902a5006600f801903ae2b9200dca7b04b5006656f80f307ba383c04183f318e20f146ac82a915ba34341dc8621137a128c00f8ae5014e1ae4711875112ba03d476d80bb1e160464775804b003200742ec801b15b6018437d8e9d1cc20ef473a82368097046478580771dd602ec76d80f307ba383c0418adf07e631c41e28d5905522b7468683b90c4226f4251801f15ca029c35c8e230ea225743ee8e9d00962b7463883c51a1a0ee45728083003e0a4c264404b9c2e012c17780b707e239d411b407781ea020c56e800b1db62b7c63883c51a1a0ee400f8ae50272144456f8a7b00ee096c31e897b05f222aa03bc0f30f82046c079801f18e20f14572808315be0fcc0538e61077a29ec1ee8e0f1ab20aa431089bd09461ae4711875112ba03d404281110de2152c1ce8c870d160edc149804b016e3a742c08076823708fc2028ad88233007c5728add0a220cd207acae1003e077c57240f381e6020c08e8ae501ea007c4be81d70672053a07acae501e62b8456e8435003e07cc0f8830d12860644184840b0bd618a2030cadb09de020c3af893900c2054c22040f381e62b845718ae504e2137c19e8083003e2b640eb817081e72b940ef801e81e331c456c8c850c820f3a065cd0d15ba2b643208544817327042ec81d4816f398409a408381ea020c08c801f15ca075c56f8a7b0b02254c49c87dd09d6144409f80b7140e263c28b897b019502de1ee8e0f18e20f146a2850f02d22b7468683b90baa128c00f808301ea046457284210d72075c0ef8511027e388c3a8895d0f1a2b7c53d80b71db6176449c87dd09d635346ac8d631b0a3c2c0ba86f70096108c05c892115262a6407887dd14f6160449c84ef0ec61a0419d80f304b618f408d89f881e333e41d980f10fba29ec1438819087e1eb411f838309b6096a078ce6101e239d410040b99c1e31c41e28d4502d22b7468683b90baa007c04180f502322b9421081d703be144409f8e230ea236146a68d591ac61bdc025842307ba143c25186b912ba16043c68adf14f602dc76d85d912721f742758f0b0c3e02e44468e610d5e03c467c83b31cea080209fcadd0b02051a05bc58115b6281405b411995ba2b9400f81e503c60532041cf0b003e2b940eb8adf02aa29ec7078add18e20f1468683b91a8a05a42ea8421027e388c3a8850f023236140ce86b907ba25746ac8d4d1ac63a7407a81d915b2321407784c90c82020c0ad88a9047e1e3c430804b1cc2108c73480f1021e1b040ff8edb06c1055656e801f15ca14441f0832e827f2b9400f851103ae03d409f814f95ba09c40a3cadf14f6007c0ec8ad901de11dc041815b025621241f7897b137104fe26f8ae48233007c0ef8ae481eb007c57081df15c903a62f88612818b16b41e4818c80e305540624061940a1e841c0405f8a62171a015c57515b1007e00f8ae48053120c56c401f80561d3c00f833d08de10f200fc02b003e18cc4bd80e900e200a41f089dd0dca298456e800b15322a4c492891b00be01c4015801f0c6625ec01483e113ba1b943a7833d0da629f44928add127210d4187876115b20b343e0838b0c76204c27287bb0d61017e12482c3080500a6015874f0a9a2b74015874f067a007c31980e912f60f8400589dd0dca299453086d314fa03d4015807101d2007c56e83e10e9e) (ReplayFast.packedGroup 6 0x940568d5b067a0f14025862104de03d473082af00b333dc56d801d1d3a00946388e7502860de433586c10b5a043c0188185038a063200ec01d0e9d009e26d801a803b009c5728add003a254c02c828f03be02a4434863702ee11c456c8adf0aa613f453d861b0c7a18fc08e8699020901664a9801d15c201bc56f857b15ba018c56e8019083a229c02f8058815300740468adf017101be00e8add15c2075c0f3800b12a61f743e08019049a1f5202fc7e10c32145c438405980321f0412687d4803b0074013c57515b100765728add15b61dac02f853d126a02a400e8a6900b2006453d857b0932136c1e981b8803b2b7c00e802715ba017c49a853d15b61dac054898b00de21d43e088f3017e0b3a037cadb0f92085431a84d103be01ba050c73b08fe13c202fc01d08de077c0138add016602ac0598019003a2b741e9802718e233dc68681c30f920854050801908de077c2f187c9042a084c088805f00fe02141ce807906260f4c7308edb1b0e31c41e2862104de009471187e3107e39d407a819902ea32142d680ad022902ae56f854b14f6254c3e080190156030c3b28215111e24141b140b3803a2b740598019003a2b741e980271a1a1f2410a80a1003211bc0ef85e30f920854109811100be398400c83d31b0e39d463883c519ee070c310826f0fc6009441f80f51ab63bac05d8edb15b6388c56c8c850c8202b415788fb028607cc062817481672b7c2bd801907a600944a987c1016a00a405940b5832e178456c40b389a229ec4a9897b00360b34095863f15b204143bc86990aa613f4081824881572b7c2bd8a7b12a60a1456c81770852154c1df826710da0f0434c40a194f611bc4a987c100322b640148553077e1d9444781b306c6006c01a405f937e0ea41738906804f2b9400e8add15b6009c00e81df00022b744a9801915b60f4c00584710512085431a80ab0032007456d802507a6002c31a876b12a61f04274805f141202cc3f08517081e028405a865908e502ce56d84e900fa01ec12480b508e61cb407c40ab89a201ba013c0ed00320f4c005876b12a6009c0558875131623cc13240ab88de03b403c807f03be00044a9801907a6002c2388289041208543e080ab0fce1fa405987790e9a136c53e826901860514447825106c60c8448287648157006401283d30016254c3e0884b02ba02ac26d81011356112434c40b38fd21f9c3a6824f0496051419087b10166049a037c7c10a9a23740d8806e8157077c000895300320f4c00584710512085431a87c1049a01be00c83cb12f60c1419e83a90ec207b200ec01d15c1018e00c83d30015009e53d87870a960fd4031402580322b740db8add00322b94012857700560e240378ae2804b2b74037801915ca00945708add15c6009c56d876b15b205ec56c895715ba10d4572802500322b6c50286350ed60bf4291892f081625ec1f580ab0d8e147426880e9120e2b7a055cadd00320bf4291897b15b2255c56d8a050ed606ac268862301560064572802515ba0bf4497852307d6241a055c01905fa2b7421a840b0a4625ec2c386b715be29ec2a9814102561ee408488e0804f06441c4402595ca02ac00c8add03fa2b8c17e82f7004e2b6441e84350faa2b7c28683c315b618d43af876108160f5c19581d705c200940e4898282772b644ab85c281572b74572801905fa02ac284800a81db223413140ab81561604076890b01ad03b605585810ebe148456c40ab815600640db8adc81a322ec412817881572b6c0558ae301b62b7200ecadb0292196400e40ab81a22b941f0897b00320ea419e8adb0c6a2b7400580ed013202ac50281ec81db0a0c56d40d195ba006417e852281572b644ab84030b0227744ed84d10f4e0d54274877b035d029e0bb811b15bd009e0138019036e2b72013c02715c62b74037cadb0ed62b9400c82fd086a07f4205876115c20f2c31a81f90322079456c897b03be09f456f870f02ee29ec076855309a2186c274818101a20db2013c02715ca00641c4806f004e0064572850d12c20e242bb80ab01ae029c44540ab95ca00640138ad90a1a25841c4857715b618d43b582fd02921cac284807515ba25ec0058a0505aa02ac2a784d10a0e1e84311406f95c2064456e401d95b60074037402795b2009c5708adb02921cdc32c817f00dd02e656c895700320f4c05740ab80f601f4055872b0f4d007e03e801e804f2b6c3b5813b0056281405c8ae500320bf456e852307d62b6c502802b125e18d43b58ad912ae009c05580e90e8a241c56f402795ba2b6c3b5801905fa2b9421a840b15b2255c1e98a0503be00ac09d814d15ca077c46e8adb0ed62b6401580270a9214844868502804f2b7415b8adb00320bf4572892f086a102c29183eb15b20f4c50281df005604ec26885870c46299453080270256241c56c8adb0e8a1ccc54c8443001626042af414d95be02bc0a689130a4102e6571853d14d224d443a87390171053656f857b14f6154c4ab802b09a2161c31186b70d8e1b0c0a0868b08f604ac14287b90f3a04240938527121a0a52013c0050f7204240918765004e0c842a987528277006417e897b0a462b7206bc07f01ad04de76d8e23055e16b436085dd104a39f409b8319064e0534111813a83df1da42d6818504b905e60bc810f04c1054e0fd86c10efa)))) (q (q (ReplayFast.packedGroup 6 0x277431d89cc80ef2b6409d855105750086571801905d2069401080770916016a03bc365012604a41df82550a0501b608389db14260e12034cae308de077c1fc8019060a0cf41d483a1027a0da4245805a80cf00642bb802b071100de50286f50c0e18c43ad4007800e2b72018c97b133d001e0338031069601dc571800300321f8456c806912d6039c0108041059225ec0ef87c112be0e9c44a8adf056e063c16587ef09a219b4036803703d203ac39c824713fa280c1b98773000d01b63f08a13103a1d842c2406b8a161f2a020c0e715b60a3c0778041023e06841ae40698016351463883c502d22b643208c85009617540338031068e01dc72f8ae30006077c3e083a715be356c15b857100d2002c08589691cea0fc463883c51a8a05a41378019011a067c67b80f501e2066438482af0b5a3b6c0ba87dd1d3901a631b854109a605641088203141a0944190869a80cf1f8419a8adc80630064054807900620f8421583ca806302a403c806d00d601a40338ad900ee2b8c00181df00321f8456e82ad138a26441e587610e7a25ec1f58adb0d661ce43e8827d0a7623dc43087c1004e207401840a980321f842458adc80f301e456e40a185161aec03fc3af038101e603c8ad900ee2b8c00181df00321f8403f807715c6000c0ef83e107d60fb435980a10fc2000c1f583ed0d6601e400c828b075e1f741cb40a18a1609fc0138ade80ff278407f843d00fe29f43e086db0c8a020400083a705622b7c19082b70c6e08e4103823c81031f04571800300321f4404082a3051e0a2c56d83af072e0e9c0af8059003e00c2040c50b11de2b7a018c03115bd01fe3f0819f0f2a14cc1a983af07861f741cf407995b201dc5718079074e2b7a03cc00303be11a423c835e80b301e402c40778032000c03b83eb07da1acc1c48911067a247c56e89190366077c46e8ad90f8200641c483e103be1f841df850301861eec56f83210ef2142c165808d056e07341518adb069e007c01084d102460b344c9863b04b101de00181df0a99016e032805100b60ab43ec401f80f6007a039cadf0216356c6a2878b02d20e3403940758072002a039c0970dfd01be571893100dd01c66a2896901be130a037c7ad0d95018e148800d0102022419085f680bf2b8c1d68166800700640018add060a0cd202ccae310ea24d403f8085016d000e0018adc80af2b8c11588730409014e0e9822c806f2b7c0eb84d10256095c050403185d6134423f8512805306140a9400380062b840148e5f004e3bac1f88c71078a002c6a2816904862b643208c85009617546c2883f00322b840fe80f515be042c6ad85710dee388c08a80530062032c3b440319db60fc405d818503f6072c73a8e7c80532b84001801903fa009c1828edb067a009474e800b18e20f146a2816904862b643208c85009617546c2883f01ea388c1f88adf1ab6042c2b88e750dee04fc47d83790cd61b042d6813901961da2013cad912be15cc53d8287005211dc03984fd09b6096c3d2882d10c1009656c895f0f8215cc43a802515be0a1c4c284770a4e08ac27e8026804b21d449a846f003207f44af87c105c6118c44a8a7d068a25ec45b88b31172009456d81bd03e2205a012c53b12fd000e5708ae3004a3b6c0014025803215dc2c083888007000c00c830515c22b643bb80250e7a285c5098926804b31c41e2800b1a8a05a46c28c8515b2190402586690baa20fc0ea84a515c2000c56d87870eee29ec571833d00320ea47308eeb060a02ec36f847700e6015c68683d509fa00943e08a7b15c611bc1718463048209140d8816c804b156c0a780310d323a7401b897b12ee25c431e8075004900de53d8e611dd602ec493825b10920092018c7c10aa629ec46f40258c72388c41380d0800731c41e2800b1a8a05a41c682431b0a20fc0fa8ae3067a2b7c1718a7d1cea042c6ad8e611dd6006418280bb15b23214320804b0ae21bdc2528025083a06dc15787c10286073c4ee89df00e2032c00181ee804b2b8c56f82e314fa00641d48eeb060a1b7c0188d0d0f8239846c28adf15b22b8c56d82e314fa2b840128e9d0f76222449080590a0e00dc56d87630b2a03640b9405995c20a0c56d40318f822b6457088df0a9e0072012cc71078a002c6a28169071a090c41f81f515be042c6ad8c8515b2190402585710dee129473a8cf701e21da40a781ff02862b6c05d801906f219ac360810f0b5a06147448e8b00620cc448281c502c2034200ecadb0ec62814225859509de226c093400b8e9e2b940058577003a0e2400c400b8f82002c0128add15b22b9402c895f06822b7a02ccae103be1f2425982cb0426085c0728111045a1b42012c00b15ca2b8400e8ae308de077c19e8019060a01dc1c480e70da1002e572874f15ba006418285091a1a009400c830515b21f040058059037a138202ccc710032007456c8641190a0e240008d85060a0cf41d486df015e02b46ad8adf0016035c02f801d03ae00641c4800115b22b6c2a6897b18e20f1464286410096188413784c9019a00946c2883f01ea0cf476d80591cc214ec53488a312fd016601282af00b1017e00c8305067a0ea436f80af15be075c46e8adb0016035c3e0805f00c622b4474406389de199a02fc01d00323b6c56f8389000236146388ad90c82321426480cd107e) (q (ReplayFast.packedGroup 6 0x23cc00c801d099e1f74498832d11b2102a00cc01f15b200643ee8931005a2364268822b0a2e26d4372400b8fba083c322898f120610b4425893b00de0f54048800b09b6133c2d3402395c61eb443a814b0f82254c37a8a070ec2263c28b843512f626744ee85a504561f742164009803a01d43e08953053e0d6410e8671003e0264571812d099e0c4443a87ad14be298c1ea8ad90b1e00243ee8931065a0fec0168329080e1d8442d830b058608ac4bd899f0ee6189c34b854f11e9006657283590b1e255c21a801d06220c3c2378ae310ea1eb406d8021032a04443b08931003208b4205840712f60d3c3c280cf12661344190809f02c6107a010c435061e052c3b086f4803f01d414f8ae5003e1b441a78052803f2b940448349019e24cc110822f06bd007657280038002000a00cc35908de13d406385a4802f2b8c10683ba802b077c572400780220054572834f0c962b940088015069e101c509800715c624c400b8ae5002200541a789b915b9005e3ee87ad123a002c1f18adc80171eb4008801515ca0d3c00b822d01fe29f43ee895310ea101c50987c10e0a1024503800b0c7a038456f88090de9002e53e85a1045615ac475400780220054572834f002e133437381d9167a001c4dc8adc800f2b7c53e8011002a2b941a7800715c2101c5098a991526254c3ee8add085e22ac3e0863d10aa2174011823f0a9613543b882db0ec9001e0008ae4800b284c4554001800a2b6427d807d00f6257c000829101aa2b6425084cb06ad001656e800515c6000414880d500d62b62002c00115b203541488add0996074456f81db0ae60cf4005843700321ebc00380010072074456f8ad903b615cc06a8291099610dc4af83150fc2011c0ef88b1075a193c237833d0cbe12fc4998063064200bc02180450a02109413680050b6204ac2fc863d104620b40f482c4800f2b6c0038a05025606cc495401980020eb419e81671299002e000803915b203541488add0996074456f81db0ae60cf43068961009e1bf4327814b001625ec1f084d1118e284c3b0836b133e1ebc02f400b83be1532003c085011e1f84182811280032b740ef8019060a2b6400080e50692001c0c18ae3003e00040728019060a001c0c18ae307e2397c74e8c71190a002c6a28ad90c8200740608edb0f16012c310826f0baa39d41d38adf1ab6042c06589690e1203d4033401f84721f2a003c00106920394009800d03be0064182801f03be00ac00e80010692039400a801300320c140038ad9011a024c1f0802115b2257c53d899704b612640b885fc80432b7c0d3890715b60094013401f95c611bc1d4813d07f2086432b848b00b500760ef800101ca0054009800d00320c1456c801d0056255c00f81dd0e6209f456f8adb02ee154c502843b0042015c09a402183be0074015800101ca007c13e817705b21cc456d8a050026003400a81dd15be046c53d834900320c1456c8ae300d211bc1d481b304321ebc32b892b02561ee40b7401f83be00041a480e50026003400c830503fa2b8c23783a9027a0fe410c86570916016a00ec00101ca0064182818315c607f400080e500320c140c18ae306920f444b080150026003456c81dd15be1f041a0400183be00641828ad90042007400f8001086a01e406d853300820084000843500f2036c00f801d00322b6407384b307a214bc56f4041869e1b440d681a308da11a4020857700b2006418282c100fe0ab202cc285054602843f786b506860322020c083038d00066388c8515b2190468683b700163514060801d003e016472f81df1db63a7401083f10f16012c310826f0baa006418283350916000400c8305066a31c46428ad90c8234341db800b1a8a030400e801f00b2397c76d8e9d00420fc43c5804b0c4209bc2ea804100e239d41d380f515be356c0cc810b023212740ba4001869e1b4425a83cb131e1914386846914fa10cc56d808100e2000407a8d8700c239d4033c13f055e08a202cc1df003211bc1d481a50da1007e00e8e9d00420fc4642878b15b21904638804b0c4209bc0058d450baa0064182833d0696397c73a801f077e34340608adf1ab60edc085811912d21c2407a82af027e16b419a821e803f10d400c8347060a0644497840b064a049200ec021003e0e4443a8ad912ae00ac003856d077e2b7c16587150e7e12ec00e401f804221d449a8ad912ae077c0158019060a001c053843500f2007c4bd85a8803f01640ef802110ea24d456c8957003211bc46e81b30da2039c02082c9003e2814033405980b2077c015802115b2036c502873900da039c1a781a305d61fbc1518076814f1f04046809307c20fac1f6834f0d66010416484b70fde134401388dd03621d8403340578e7225ec291402780562b6416487ef10ea24d44ab869d00da015c0138ade81270064182808d0f8221d449a89570a9a116c0d1864500b229f40cd842d07aa081426889d513a610bc3e3408d92f6116c3228a7d02bd01e600c8adb00820d3c35f40778df2029c142406d90ea24d416482cb0fde2b7c0b880b680cf1ce42eb402183be0064182800715b22b8c19e846f075204f446e81b300ce13742a683f90da20fac1f6812d01ce01040d283a1059201a43d78021121e1a6400f862b00da049450284f31256267c3b782ba80db2b643e0806d00ee) (ReplayFast.packedGroup 6 0xc5c005801b002612c4571401b861e388c2888317062a02ec76d83dd000236140018d45045a146c25f812f1266049c26d83210f0e18ac56f8d5b021608e41508eeb15b232140ce84a91a1a021c0f08571107e1bdc3a885dd00361eb404581b506bd006e73080d08017144418b83150fc228143e080030f42112c4bb84930b36006c4958ae3075a02542378013004a26bc1b286d10a3600d445289328013033c49940078006001400e83050762002c0118ad9072e034c1a78007033e00240eb83a715bd008e001800515b2002c00e833d00362b8c1df8adf03ae008c06d819f15b60c441a7402995b200742ca816b0002361403a8d45003a165467c865302d2175441f8669025a2b6c01387df0b1613f400180051d3a39d423b87c112be2b7c6ad824d0216075c00f85710dee3b6c23784a515c6397c1f8819906f21f5427c866a804f006c4b5822d077e074c56f401380260cf423781e30da1009646e8ae4804700240014015802a000a00ec1db0005006e1a58ae48033121405880a48013388c57280011b0a2b746868075000a351474e8189003a2b6c67b802306960cf45718e5f1cea281400c83f10f8200244bd83e10e723b6c77582f315b2321407983bf112a22fc039819915be356c11f886106f215c434289e90c8e06fc014400995ca008c3e08019003a2b6c1828add140a0cf4571834b00022b8432282a707aa00fc116813100120c1419a8adc80131eb400d87f70fd61fd430c80090e222b7c088814b0dea111c1ac80a308c2218426880e30e25006e3d687c115b62b940008ae110aa201c4008009003618c437a844706b20ddc06e4023803a2b6c56e8ae5000a002c18283b1072e0e7c069834f000e1b4422d8359140a1eb453e8ae500022b8456c859512c2181c3e080fd0cc900765728add060a107428b8005001600643e082a707aa00fc1a789028033257c56c4017800605541a78408802b033c0e64011801e004418b84a68017000c0068013019e08ca003cae515c609cc2a640058fba002c57281db000e001456d89530f821e3400b801901b624c400e81d715be0acc47880148033005c57281db000a2b6c50287dd00162b8c02f83ad08de02543d7836500322b9423783170726144436888dd0f2624ca00cc0230d460c7418f840913e225ec28d892b0032075c56f82368033237400c850310be0c84019833f0da1008e56d8a050f1a1f044a987dd15ca08ec00c81d715be06ec3c382b30d62141c01a84e7032616ec178401d8f5a28143e0800900361ce44ee863112f6219200dca05047e0804430401995ca153446e897b13320d4200bcae5000a2b6c3ee800b121e21d402f87af002e0c1429f401780162b9443a805f15c611bc04a83ad06ca01343d781db000a2b6c490890f140a1f740008007002e25ec1f583ed1256146c306805100321e3444685070ec6100200ccadf03ae0b8c0b2801908fa01d40eb8ae3012a11bc152848b0539006604e823b030e08fc01a82ed02660df41bd40178f5e2b9443a8ae308de28142048463063a2b7c0c987870d31002e5728005067a006c572838f03b60cf457180070e8e1f0454c87dd000a2b6c50289310016036c4a9888f091a005456f81d70012005c53e801d0f5a2b6c5c180190dea121c1ac84d108c225ec1b5401d803a076c19e8ae301b625ec4b58739007e0f54105401d880e062c42d885d100e08fc33782f0802f2b940028adb000e076c447833d15c6036c3a3848d0f822a6454987dd140a254c281835111da1cd43ac826b002e196432d823115b1006e57187dd092e2b6a00cc6310cc6265200bcadb0dae00ea00ac7c10e8e2a6454987dd12a606ec53d87870566141c093850311da05442b281570e69002e57287e7067a2b8c44782268013030c46e80bd15c5001e57281db0b1e2b62002c01d000a2b842e58014800b2b74572800915be007400589211226246c4928019000e00141828017003616ac4fa401b928a229c24c87070c7a006c455897b08a9005e53d8ae30e0615344bd801b046900160048adf15ca002c48d8019000a001c49289291226248400e833515b227d44c283710eee16ac1ea80170bde00742d58ae5066a29ec3d68135128a008c31e840b12f6284c34a401795c6017c012807515c6197c1d68095053e012401f80170a36258a012c54d0f5e20444bd8761142621ba011cae5066a29ec481854d0346263c203810d14261f0431e8704800b0e3c116896b066a113c2038145000900660048adf003a0c5c26084ce800f1444003882e80172b94000800915be007400589171246222456c89f506e21ddc2d7840108b2026c356400b8b02187a004c00903ae2b92004c075003a07446c2810b1a8a176400487e1060a0c5c1c7830f1c1e39d471183dd15ca08e400f8eeb1db60d6423780bb15c6397c43a83f10f5a24c401b8cf90ca605a4137819d09520664686816b0baa20fc1de85ad039639f441285dd03521bdc45f8571190e0efc6ad400995ca0cd4004800b00ea048400e83ad012a25b414f8ae5067a22c423782e3003e185401e80d301ee0154306400b82961f044a9801d15c61eb4011835914c6007c267831107aa2b642c7832d07f6101c3b0885b061600c2004c01d00ea2b9410d8009003a2b9408887c112a62b8c43a800b003a2b8c3d6887500121f044a9897b0b4a))) (q (ReplayFast.packedGroup 4 0x62000c0011b0a35143298169012e175441f830f1cbe0ef45718edb1c1e090c0ce86b91cea050c1bc83a707e22b7c2d686c10cd5002656c800b001a001c70780011b0a01d46a28cf90ca605a4121819d190a025c2ea883f0d72000c1ee8005017600242fd8eeb0816005c21a8ae31c460e9c007400980162b6c20b841b00ea000c0028ad9001a009c1ec8961053e176467c8007066a3bac00d89b313720f0c1e383eb069e1bcc417808900122b8c19087ad074e0ac456f851304a60084112401b81763b6c70780011b0a351432981690486067464280970baa20fc35c8ad907ba3a747118751001e343445f811702fa17741d38e6101a1003e3a88e9d000236146a28adf1ab6042c0eb85710dee006c73a85dd15c6397c07d814707e207da006c0071c1e00046c280751a8a002c67c865302d2090c0ce8c85012e175441f86b915b22b6c00180051d3a0034007831101a6271c5718e5f1db60f746a28e75074e0fc40cc8adf1ab60de408585710dee04da005c7c10006001400e800b004a07640eb8b3915be29ec0118ae3075a025419e859f073e1b7c1b2859115b207ac0ad816e804b002c0038003000a006c2588ae280470e9c56c401b8006055400840098012000a008c003067a11bc00886d08017001c70780290006001474e8075003a) (q (ReplayFast.packedGroup 1 0x2b6c67c80070006001474e807515b232140048315062e14440138001000601d414f83ad08de004c3df8011002a22c4266801f005e146c02e839b00ca) (ReplayFast.packedGroup 0 0x5728add0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404a00080a000000040002000000004000810084000000020040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404a00080a000000040002000000004000810084000000020040040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404a00080a000000040002000000004000810084000000020040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 53, 86, 91, 100, 107, 122, 157, 174, 205, 207, 215, 229, 231, 234, 242] 0x404a00080a000000040002000000004000810084000000020040040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
    exact (j16.mp hpred)
