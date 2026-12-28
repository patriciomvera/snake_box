import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1762ac4d83b)) (.fork (leaf 0xba1542681d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x17627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x1021f43a86d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca35462845)) (.fork (leaf 0xfa1b43584d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xee1bc33827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x13623c45883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc56831) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63cc69873)) (.fork (leaf 0x15229c52889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba15426845)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842f851) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0x20220430841) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3384f) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2cc53897) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x19631461883)) (.fork (leaf 0x1d21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc39837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762b45588b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b634c6585b)) (.fork (leaf 0x1b22e44c889) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ba2844e89b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2022043f841) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e2c45782f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc35867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0x13625449883) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722dc59897) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17e2844f897) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e635469893)) (.fork (leaf 0x19a2744688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a23344684d)) (.fork (leaf 0xf21d42a835) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d22c454889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63746d89b)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b899) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe61ac31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17a2844e81d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c48851)) (.fork (leaf 0x15224444809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61dc39863) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2d44c895) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x720dc1a833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa334628c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23a472869)) (.fork (leaf 0x1822844f89d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3646a895)) (.fork (leaf 0x19e27c4788b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc59833) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de37c688cf)) (.fork (leaf 0x106a0b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622b45288d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b62744d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1742681d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x112a23)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844e891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2d44a835) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d2394718c5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x7)) (.fork (leaf 0x1822c457891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba344668c5)) (.fork (leaf 0xf21d439835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622a452889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744a81d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c234467891)) (.fork (leaf 0x14624c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2fc5782f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e334658c3)) (.fork (leaf 0x108a0f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c632c61883)) (.fork (leaf 0xde1b43582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62d459893) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1dc33837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e2ac4582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x2022043c861) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x104147) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4778d1)) (.fork (leaf 0x16629c51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1a625c49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21c434867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x73066)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1722644a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d454839) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc5789f)) (.fork (leaf 0xd219c31827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846e8a1)) (.fork (leaf 0x17a2744a81d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234466891)) (.fork (leaf 0x1922a444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023f470881)) (.fork (leaf 0x1622bc568a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1121cb)) (.fork (leaf 0x1e61cc29833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23646b899)) (.fork (leaf 0x16e2644b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239464869)) (.fork (leaf 0x1c22844f899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021e434859) (leaf 0x12781e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1762744d81b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x17a2d4568a5)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021f43683d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1111c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x120810))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422744c821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1541a815)) (.fork (leaf 0x17a2e45a835) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xee19c23827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e639471863)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae35469893)) (.fork (leaf 0x19626c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3346584d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e638c698b3)) (.fork (leaf 0x1722a453889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2844e895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344678c9)) (.fork (leaf 0x14622c41803) (leaf 0x129822))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d236464889)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2cc53837) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19631c61883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e634c49853)) (.fork (leaf 0x15e2444788b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1762d459833) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de344678cb)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12681c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13e2744d893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62f45d89b) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17a2744d895) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2022043e861) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c45782f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c629451883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee35c63897)) (.fork (leaf 0x1a625449883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722dc59837) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21a433849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17e2844f81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x6a054)) (.fork (leaf 0x1e22c456891) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba3344684d)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xee1a433863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13a2544681d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e2344668c9)) (.fork (leaf 0x15226444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61cc31853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x107607262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1cc1a833)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4e821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1aa3144a855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1322240c809)) (.fork (leaf 0x1e62dc59893) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e43a869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2c45688d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1b62744d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x10615d) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17e2c45788f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x10316d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da394718c5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b635469893)) (.fork (leaf 0x19a2444688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4f01e)) (.fork (leaf 0x1622bc48831) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1cc2a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d22a452889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619c31843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be35c6785f)) (.fork (leaf 0x1422744681d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e234467891)) (.fork (leaf 0x18628c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c436869) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235c6a859)) (.fork (leaf 0x16a2744c895) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1622b41882d)) (.fork (leaf 0x16e29c4b837) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19a324628c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4e899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3646a855)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c6388f)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1da2b45588d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13e2744d81b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c237c6789f)) (.fork (leaf 0x13a26c4681d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344678cd)) (.fork (leaf 0x20220438861) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c4688b1)) (.fork (leaf 0x1662ac51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a626c49883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2dc59897) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c69893)) (.fork (leaf 0x15a2744680d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x79072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e2b45582b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1722844c889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d44c839) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1a433847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ba2744681d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233448851)) (.fork (leaf 0x13623445883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc56891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da334658c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21b43584d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844f891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16224447889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2d459835) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x102a03) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x17627c4d893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x17e2dc578a7)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021f43685d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde19c23827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e6394718a3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19623c45883) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x20238460881)) (.fork (leaf 0x1822c4578a9) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3346584d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622a453889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b235464859)) (.fork (leaf 0x16e27c4b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc5a899) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744a88d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c2344678c9)) (.fork (leaf 0x12622c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d234464889)) (.fork (leaf 0xde19c2782f) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16a2644a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c69893)) (.fork (leaf 0x13e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1cc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762bc558a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f636c6985b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2022043e871) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622bc4782f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3584f) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16629451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae34c63897)) (.fork (leaf 0x16625449883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b635c698c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6604c)) (.fork (leaf 0x1822c456891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d42a835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22e454889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63746d85b)) (.fork (leaf 0x1722644b889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc4c839) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c2344668c9)) (.fork (leaf 0x19224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2d44e895) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca334628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3646a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b869) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2c45682d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1762744d88b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021fc3785f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622bc5382f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da3945686d)) (.fork (leaf 0x14227448821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be3646b897)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2944a835) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d2394718a5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15a2444688b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x87)) (.fork (leaf 0x1e22c457891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1d439835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722a452889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x133836))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b899) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1c61ac33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c234467851)) (.fork (leaf 0x18624c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021c437851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44a893) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac3182b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3646a895)) (.fork (leaf 0x19e27c4888f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de344678c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344678cd)) (.fork (leaf 0x2022043c841) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c629c51883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16626c49883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc53837) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x202304588a1)) (.fork (leaf 0xf21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7506a)) (.fork (leaf 0x16e2d459893) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6585b)) (.fork (leaf 0x1b22644a889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xee1bc34867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234466891)) (.fork (leaf 0x11e23445883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023e470881)) (.fork (leaf 0x1822c4578ad) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2644b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1722d41c835)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x14227c4c821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x14224447889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12789e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1da394568a5)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1c23746689d)) (.fork (leaf 0x17627c4d81b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc5388f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e324638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c69897)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722d452835) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0x1962ac45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x85)) (.fork (leaf 0x1622bc54831) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e638c59873)) (.fork (leaf 0x1d22a453889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b23544c859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a839) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2844e895) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c64851)) (.fork (leaf 0x18622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10416f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c631c61883)) (.fork (leaf 0x104169) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19e2444788b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc5582b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f636c6585b)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2022043e841) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023c4778e9)) (.fork (leaf 0x15629c51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16625c49883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x101153) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21a433829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x72064)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108175) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6985b)) (.fork (leaf 0x1422644a889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219c31847) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ba2f44e895) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233464851)) (.fork (leaf 0x19226444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0x1e61cc31833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x13e2644b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23a472869)) (.fork (leaf 0x1822844f899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x15222414809)) (.fork (leaf 0x1e62dc59833) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de33c658c7)) (.fork (leaf 0x1021e43a859) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762cc5583b) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1422744d895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128820))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1de2fc588af) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae31c61847)) (.fork (leaf 0x10616d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844e821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c63897)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722dc598a7) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea394718a5)) (.fork (leaf 0x14227c4d897) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e6354698c3)) (.fork (leaf 0x15a2744688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x1822c4568a9) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3446684d)) (.fork (leaf 0x1ea1d439835) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722c454889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13225c4a889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc54839) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe619c31823) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e234467851)) (.fork (leaf 0x13224444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc53837) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4e891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235462895)) (.fork (leaf 0x15e27c4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6384f)) (.fork (leaf 0x104177) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1762744d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17a2744d81d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0x20220438841) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c62cc51883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x15a29416825)) (.fork (leaf 0x17e2dc59837) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2744680d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1b22844c889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1bc33847) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19623445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c470881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e2bc53827) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae27c4c897) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x20230440841)) (.fork (leaf 0x1822e45b8b5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b43582d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a224447889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2cc52895) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be33c6384f)) (.fork (leaf 0x104a07) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x102145) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1622bc568ab)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9e4fe85f70c850c960d483091116244a191c5590e7a1c02190c99702d6267218fc1b90ece1a9c350431d82ca111a18dcb5d0ece2b9456543198e9e1d4c17d4317854e07c414b431583c60a6a189c82510562da2188cb5d15a230845664309923e24640d44307884a0c1627184ba85f7269c17d430393ea27bc5b4430187e60f6417fc38f0722068a17ec2d912fa0bee4d581a885f31cbc5ac8425093611e217bcb4f09c60bd604f824e85cf046c08e81a685cb2eec3c642e395ea2b9426042e1928225140d242df969e09645d1825485b7027c5a742d996aa25e40b8897c85af08f416ac3870706068a166cb4f09c62d62165c36906de069a15fcfe71fed086610c8e448573086472142b584323902147c2191c7d0a3610c8e3c83b7076c6ae428983b6356a143c1db1ab10a0e0ed8d568503076c6aa4205840a353a13ec2051a9909ee1028d4a84f308146a44275840a351a103c2071a6109c61038d2e84df081c696426d840e34aa133c2071a51096e0058d20841f083c665424d841e3322125c20f198d09261078cc481ab0354654420984123262123c209192d082e1058c8a83c3082c64441dd98f607740f08c6c848b0774634424191022d5a11fcae50b661e3211ec3eb07b108ee39a8be30e65089e39c86ad0dfd088633e867f16d101be03781a2843f06dc2d5894d0b3d086e0888b4c843338e40008e3a835f06bc380402d96a60d2c016835284231bfc5ec86fc841b328465180978b6a025c5aa42079a4a06e469342059a8635140b3cb4f02ce2d620ffcd33173e34d20efcd5f0dba35820edcd510386354a0eacd111a1e2e64672400b999e002c101820f1a16075465d8ccb19ba002c10780d51a1607546868cf119e6339466c8cc9042232e20eaccfb19f232c45c48cb28017086410d820f199a080c65f820d195e082464f820703b6077c0ff820503aa002c7fa8ff3185d002e0058c3c83ab07546254205840a31520ffc1ff18c5077e0ef8c7283b7076c6414207840e324210dcce1199d0866107820301aa33d467b8ce5199e33746658cbd042332a46508b83194507760ee8c57035a31620eec1dd18b5083e66081c11985080e06a820d195903561078211040607840ee8c7d18fe31dc6358c6d18ce316c06a8c588423082c646420f8412326a106c20d0416081c647420d84123272105cc850006321a104cc93036e3252103c1db040632020edc1df03b631c20efc1ff03be31820ffc20503fe314a102c205040e3fcc7f88c2c840f002c61d420583aa3122101c1db03c231ba0edc1df03b6317a0efc1ff03be31420ffc1ff04063fc47f78c2a8407002c61c41ff83aa311a0f0c1db03ba31720edc1df03b6313a0efc1df03c23fbc7f68c2883c3002c61b41df83aa31120eec1db189a07740ef8feb1fd230920efc00b186507760ea8c4083b7076c0ee8fed1fd6309a0eec00b1869076e62181d5969230fa005cb45186100260048bd70015074e0048bd5001507460048bd30015071e0048bd1001507160048bcb0015001e0048bbf001500160028b79000d070e0028b77000d07060028b75000d000e0028b73000d00060008b71000506e60008b6f000506de0008b6d000506b60008b6b000506a65a58b4716c9069e5a48b4516c506965a38b4b16c1068e5a28b4916bd0686595800a833f2c3c005419d9616002a0cdca9b0015065651e800a82ff28e4005417b946e002a0bcc8a5000d05de451800682eb22840034173913e001a0b8c89d000d05be44d800682db2264003416b912e001a0b4c895000d057e449800682b721a4001415590c6000a0a9c85b0015054642a800a829f1b4400341478d9a001a0a1c6c9000d05063638006827f1b14003413d8d86001a09dc6c1000d04e634f8002826f1a7400141358d36000a099c699000504c63488002825f1784003412d8bbe001a091c5dd000d04662ed8006821f176400341098bae001a083c5d5000d04162e980068203174400340fd8b9e001a07dc597000503e62ca800281ef163c00140f38b16001a077c589000d03b62c3800681c3161400340df8b06001a06ec581000d036e2bf800681b315ec00340d78a7e000a06ac53b0005034e00385390009034600385370009033e00385350009033600385330009032e003853100090326003852f0009031e001852d00010316001852b0001030e0018529000103060018527000102fe0018525000102f60018523000102ee004851f001502e6004851b001502de0048517001502d60048511001502c627c8008815f13dc00440ad89ea0022055c421001102a620f8008814f0c9c00240a5864a0012051c32300090266190800481230c74002408f86360012041c2e7000101f6172800080f70b8c000407985c2000203bc2db001101d60bc800480e705c4002407182d60012037c143000101b6058800480d702bc0024069815a0012033c0a900090196053800480c70294002406181460012029c07d0001012e03c8000809301c4002404380da0012016c06b000900ae03480048053019c002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x7940f381a2812302440d344e188fa12045b3414d84be053411a44d785ce069c02080ea89ab07e40cb82c30521130e2688263046112fe0f3807e896f10cc21881a2896724dc49e81a8895b2d5443e89f3129612ae56f84a489532d544be8c1312fd04065a686630202197a253c2cb069912964bc8b54891f298c5ab448d9342110c4cb448b84be095a038c24f04aa01c421ec261034d0f0e4e189c70351054e0a9819516d10dae2388b5a86c31a343478b68867316a43214329915e069207fc9bd136e06a207cc5af16a900a60148b4e806f0c2446d4035944e0f0a019cd971b5900c66f082651bc500a60188037004a00a407c80ff021600d45a98361004e00cc216836b000606b419c835b06522d54195843d0d5e2d5a08bca2513d904564d08bed1335042e08a8b4c81ff03e40198035006200a401b8003004e00940d6810b169e2d4c5ae83990686045c07f832916aa0e145ac81fd060e2d6a244cb5b084a11de24b83ac88cf26045aa443d96a622ac2f588db0c8a19b41844155911a05544cf410b82162d3a1fec6df0d521a821e1c84f08790eb62378b5a86bb03f4084866482e33e840e38fa28217009c019842d01f200d40148037004a06b40b88b530006045c0858b5306721b641ad81430df61cec39f8b530aea28c441f85e908ce06a444583c315260ff45038a13064e0d5c5b4895f08ed042e19c835b02161abc5ab410b946215d408583fd0c2e189c21b82c3058e198a0b8c02702e20eb441783fb06b90eb6012802901f2045c019803516a600dc00181ad06720d6c24482c3058e0eb42df85c516ae1abc35481a90612069443c88a911b912260138171086d10b640f882f06ba0fea085ca3101fa10b4085843688ef26d44d043c38aea28c441f85e908ce06a444583c3067603dc20a83d488cf03f4084866a87f72edc14943c383520c24445891711522d5c35481a4822f2d34161811682e300cc01a8b53006200dc001881f0db2119c51883c302e220fc2f48a071416284c3258b550ce219b41c4833902861bec0d4873f11160d5c4d089b516d2002458f83fa88cf00a401280f9169a045c1614443820e0cf220fc1171699090e0d48877130103e65a780f9004e00d45a98033035a000c01880370486107c5438b5686530fdc5a985af0b520ca443b84430352069439c86d70df9110e1fb8b530b5e110a088cb4d170e0442229cacd181a2b4a20fc41f014210dc5c38b4d0aea28ac16383ca888716a41948877034a1a8c0d4441f96a60d8440f86d90886050c5aa841f06570f6c5e383d6848700940138031006e00a401a8b5301f20cac1b0845304862d3a050c0a10b962d321c5cecd1dc5090e5c38243169a0e2c14944659e6e071479c44419f86110222bc87d16ad114e0128027006200dc014803516a603e4195836107862d345c38b4e888b2f242604443903e0fdc5a9832910ee16bc2d481a503521b7c0a143df87be3f32220c3df1f9510fe2f58644887b2c7459a443b89862ed425d44218842199221bc29517660a42217c81f0bd21912216c3d5075a21445a781e3052110865ef866687fb0fdc5a981a910f22d5a199c87f16ad050e37d81430df103e607c81030b9628c4013833310a215d41e543ad946a15d41e543339462040c2e583d5052a2ecc148432d8bca167a193ca1513fa0f620b8c327078628541ec40ff86860f0c1d6836a81f300cc01a8037004e000c0d68b4d014203fc19683fd16ba2d4c1a180f903e20a4207ccb530732207c36c835b0df6050c51683f702e203e41998b56883f17dc455864511b6042418440f98b4203e40d4841d9116267a20bc4cd097d0ff61968b4d01fe00dc01a803116a62d740198343004e0e640d683fd103e190c1ad85ef06662d5a1fec1f105210cb60198027006e2d3405080ff006a06b41968b5300060ce420b841d05222ecc14a432d969a028407f8027083e28b4019803516a600c401b8003035a003440f8327065a1b6420c833906b61bec1fe833316ad107e1488bb3052910765a98a2d06720fdc001881f0db20d6c37d814302e20cfc44581a90b420ccc5ab4171823205c220bca2d16a618dc20c841705222ecc14a441793fa1b641fe86fa881b1cec39f8b6888172a542374405922a2f8c48943fd8e7e1cec5038a0b142a284c5aa83d906ae0e241e8899d13722da458f884107f72a4c59a43f796a6236460b88d687c326e45b443df9f8e07447e443cb87962d321eec49716b10f565a6857507910f4e3bd877903490ede4ae83b687a31cfc39c8357064206a21e7cb53123a2a0446d43cb8cbe2fc433043c9969a20fc2f4865e8787207c2f486428777287c4cf438d83fa0a421a1c9fd06850cae1b0838d103e0caa1dbc95b03490eb641781f105250e665438b56872f1cac5ff872c872b246c48e8b6886530ca45a9438d852a086c1c5c82f06d7190c5f8864086c328544fe83da86bb20bc18a435b8df22ffc37b435795ee2bf45b44345911a242a1a1ca0b142a2d541c283d882e305c40d4433f933e307c4cc433d82f206a219dc90d182e242a193c81f064d0ce65438b56866f21f456f8a62866b2fec19942fd85fa2d52199cb530d520694454887311b10cc60e884fa865f1ad45ab40a181422d3a14dc2c905350cb64ae85ef0ef6167a195c32704360f6c2f48a150c850ca6454887111b1) (ReplayFast.packedGroup 6 0x77c6b742679a2a08320efc52503be0a0413a8d371a26099a0efc1df1ac5149667e82bf99a6339a0f0cc6703c1093663281e0841f0afc107824d1fb9083e1078fe4857f0afc292824d1fb514961078fe282e305c47cf85251f2905c60b88fa88a5714ac7ce85251f2514ae0b88fa68a3f147c7cd85251f21147e0b88fa485730ae420d8f34857311947a042b5856a106c79942b588ca3cfa147c28f08363cba147c4651e750a1e143828f0a42398a147c5271ce10a1e7398e7c85070a0c14385211cc10a1e2938e6e850739cc73d427b84f60a0c2908e5e8507149c736427b9ce639e213cc27904f6148472e427b8a4e39aa13cce731ced086610c82790a8638a213cc5291c6d09b615c826d0a86389a136c5291c69092615a82490a863892124c5291c65091e14782470a86388a123c5291c6109161228287041634ec13d424583be359a106c20d050609e41368d38841b077c6b241e18492147c106824703c20914295442b88562d621a9cf9709363e62174ca430d561d9c16e409180022d4c1a9802d01220ba2239c4e316b101c60388b4e80df2d6c2398479033201ba25fc1b7013e12fa1e0c1870781158e1f78b5515be158a2cfc1b70b4a167a307c1b7010e01fa288c73d0a2114260db809f00fd14160db8504891707e4161819705390ce60d6850882b32d3c0ac848a806b17bc19c4009801200d218ac2a7062918265ae8ae114822b2a183c30716b911be2378b5a8a1f182c3b0821e893b127400484130a1d181e3228be70c9517ee1498ba9052d141e1f881d30902141a260c84f00122a4c5198b34822313045ae410b8222042a1aec35d169902ce0e080b28bf313045ae44bb89762d72223c44716b10ebe1d78b548bdb000443545e7838e2a7a2f2ca6516ad178e0e985068bc307042f145df92fe2d522eec97b16a9176e00082e88bb325f45aa458d800616322ebc1c5147d17564708b528ba7237c5a94145837205121d8c3b116a90ece1d98b548847071421143b5876a2d522e8c1b700fd0d2e1a58b528b9f06b4017444988922d62228c45116b1113e2278b58889b11345ac447188e22d6a23ac47516b517362398b5a85bb06e4350425384a62d3a12ac255169d09461288b4e800f001c16e425784ae2d3a2e5c35316a50d461a88b52869b0d345a945c988f22d6a2e3ca6716ad170e5348b568b83235c5a945bd94d62d5a2dcc8d916a516d60e98b288b3b23745a9459b959a2d722cccad116b9165e5648b5c8b2b29845ab459395a62d722c8cacf16b9163e5658b5c821b04345a644bd897a2d722c5c665169916260db859e8b0f19a45a645858cbe2d322b0c6671699133e3308b4c88b7198c5a644558012143a137c45508b62d9a125cb57150e133c2474047808e15845a9420b84de092c68c81d51a1e344468d867519f633fc674820b199d092e12585850496333c1058ceb19a6092428f820d048e0784295824518ca2df4633458599ca33a4667820a8b07078c2c0c2c3053903fe77d80ff1df915fe1fc89f307b510be2ad842e8afb36443a08d92866f0cdc5ab411382262d322a4c1ad115a15cc2a4457b937e27145b4452b8a5631e2291c5231f7915e62918fba8497092c682420d841a329228fc51f1969159e5aa887d141a25e22b2c8db16a507be0f7851a8ac72d541f983f916a621f44c0455f9d520dc4755451b836e0e1c28d454b9df626b477e40a396a60d2c051834c8a8f20fc2b487348a8b00140d345439c3e0b1c70e45419be237546e6453f9d522484755434f869e2d4a24dc49b16b114f60b2844e8a772d4c1a98b7b069d14e617f84c48a6f2d6c2148535893211ba299c163169d14c64d489a516d114be4a18947060b0c145ae452d969e097412b444b830e0a9414c443b893e060423d42c7858e2d3a1e0c2ab0525096e21d8b5c840f061c149420596a6037407788d684070f044d68b5483ff112c5ac41db835a152206ac94d12920692005c1ff0a5a076c10282091a82081c0058ccf01aa336412d81d519d9002e12d81d5040633c4684800b1a4514b60ef8d6a83ff35f46bd852d03fe35b2296c2091a7a09f4144827183be35a2104c2710a5a092c6848209040633ca296cd1f0496340c67c8cfb1a3a34445cd8d0e849708246778ccf0417077466a420983ba035466d41dd849614b42978209041614ac0ee452f841a329a296c51f196d14ae63a857718ed14a671580071c59149e73280051ccd106e2938b4d1e56106c79645279e5628c4796452596ae3e345458f8e8a472d5c7dc84cf1f6d09367eb81d31fb1083e7ef80091fc1080e06a8cdf041e147c1018cba81ab0934291820d01a9148e28f8cb88a43395c4488e58849f093c5a7451f99620284659451d9a1e344434586850351146e045807e8a33153c321451796a6156c4fe83f68a2b06a40e081a68a2721ec4c045118aaa1c02286c5ad0f1903e61fa83eb01f2191a285cb5702ee05bc53245098bce153c2a4450592a216a42cf450382ce028412745018bca179c0d2437f86fe24845a944ff9ee211647b940f38e5e04f407981a889fb2d5c5338c1314d113ee5a68107025a198227cc97716a904f6395813d0e5d13de1c08377034d13d65a7815d0915096612c8b4e89e72d6c24b847889e32d5c267cae3099e2d72277cb4d0cc60404276c66f0351139e20a83da89cb))) (q (q (ReplayFast.packedGroup 6 0x21cc24747c78bfe180c0d247c580b61f0a0b4c17502d226823e1c0390b9d162e2c580d90b091f06338867316d11efe5aa82410f7b16cc25247bb97ce119a3dcc17502de17723dbcb4d035215ac277404f8052013c2e742c983220b2421b47b595122d5a3d9ca870d660d6a3d8c30f0bb5100e3d88a1508062d4a3d8ca1116a919de33c867716d11dfe0ee877e8f532d4c18481a910f217523c4c16704750b3624d890e81c32d6c3c483d9169e1dbc16683f316a6101c1f78b5516ae2a1c43e80e10f511ebe27184c48f5b027c03f47ab8e721ab41138bdd0e01020604d80808f530fbc5aa83f316a62d5c2b18a8715be21f417d87390d5e16540a082a70f511dbe160876e8f5308ec36e82928f4f041409184ce8f4b1ce40d447a38e761cba106c0a1049d077608480fd099d07560ee81d504191e867448e9c8f3f3dc453d8f72839f36440e78d928f3b209429841ff96b207fc5e1844e8f3726ac2df899c8f333d4c7b247978b561a621e1cefb07863bf23cac10701fa1762087c12f021e176208cc467023212923c9c8710bd907e60fc81fb03451e4604e80b28f1f243c60a89108f13078c5a747879da63b6a3a3cd910e8e364a3c2ce47066639223c1c4eb16b11a8e4d08107132d0b7635182dc8f0315d45a6477f89f61762396c7390e6a1cb436e840a8eef0b740d247759de63c1a040c0810ba11dce20a8b4c8ee3391c1798e488edf0644148476d892e17221c6c2c307191dae18481a9111624523b2c3ef07b11d7637c80df0dfd0b365ae825b05991d6e5fc86fa8eb33d5c3abcf691ef11d5620a83d68407080c0d347538d12147c1ef863704e2110414447518dae1b6c0d2474f9b7e37523a6c5ab0b111d2e5ad84990e2511ce2398b4e8e9316c44c1474585f606a444589a08e87169c2c44737891e051c2de472985222e9414b45b98b0e2fb422d40e18b7203842ea424396aa0bf417d85b104851c9e17d81a910ee177a392cb4d0cda16fc2c5472396ba07c4390c4cd09791c765aa887d15e61292388c71116b51c6e5a9855b150e16e238cc5c50b111c5e505855b0e2b16cc41486428e272d6c0c883ac8e23064424f83ac8e1b2d5c43e86b304951c1e15182b7052d1b9e40f86e68deb24bc4958b688b5b19b42d686468de72d5c3598a8b0b851bc65aa8af30acd03e61f9866d01f10bce12082f316a91bbe5a98485008a0d2a376c25317420952374c8190dcf1b64409419d833a2da236ac49b092e242a369c77b0d861b041e946d18aa2076a367c6e50dc60692366c18303451b2e43788870bd91b26548873f0e5d1b1e160829c8d8b242c487816901e51b0e37086df03491b062a981da8d7f0b1c050858482c305840a246bd951600b235dc5af0cda191a0b9c5c302e6123a35cc2a703c60a7235ac5b70b3d1ac6215842516ae1a86570858e8d3f0bbc2ed41cd83fa2d3a0e5c1cb039a069a34ec03b0326173a34dc5fd0b11101e2038a0d16a91a665208a4303491a5e5208695911a17b2349c69313f2100c5aa469393fe2d4a348cb5513e612921b8c37116a51a3e7a88f668d1b3d447b1428f9e8e3c8c147468b9dfe3c4231fced71de1189e76b8eea8c4b3abc7624621848e3a6230fce851d3114a67428e9e8a4f14a4293461d9bce37f230ccde71c050e061c08dd08c2f36ec6e846159b76375a140c2811b59077e0ef8d888c2735c46c4461183be360a2d2cd711b05150e29286271e01149629086251dd9148629086211db11486146861f1d8d0a3613c861d1d6109e612385431d35091e290824704f20a3472745218a423a1a123c523048e186470a45238a2a185c6ff451587fa18546f443fd8702184c6e94381870218446de43d18e761cf41e84381850216946d7428184ea0a046cc427583be09d46c241df84ce077c6b9402f835a016c017407f836e02240fd807e86ef0e04493893106ee1452196c95d0b4e06dc3b485c506590afe0dc8a430ef20ff20e9c82b03a628245468af1165107760ee863e841b077467f820d0a4a345a133c1dd04ce0afc680417182e2148a317c62f0a4518e60b886388d1318bc31c46879eda3dfa341cf6f1ef91a067b68f7c8cff3d347ae467d9e9a3d6a33dcf1b057119a677b8f0c8ccf3be478546659dee3c2a331cecd1dc919867528eba8cbf3a9c75d465b9d4e3af232cc2871d21086670482188caf382c10c46559bba37ca329cddf1be919466da8dc68017002c6d2464f8016368a31fccff04cd077631f81dd19ad18fe6698cea841f3f4410742899f9e083a13ecfd11fa909c67e78fd4841308246c642458412362a005c2090016363a105c2451ae9082631f8271051209f410582091a7d18fe1228d788c7709146bb420f9fa6083a1efcfc507bd148e7da85228c733ecc29145799f6215e231bcfaf0af105c67c581708c5f3e240b8452b9f0e14aa28fcf850a5511967c1851e85733ca415c42b59e4e0ad220dcf2508ca106c798446588ca3cf2313cee90c4b3b54310cec30c3f3ab430ece970a87148474142879caa0a1a141ce53050509ee728827a8a4f393413c4521851a150c2938e4b0a42396a293c5271cd1150e7398e748433386c10c426d9c3209b2124ce17049114a67098246851b186414685291c22150c71045298a5238ba30ccdfb0c2f379430acdcf0c2736e4308cdab0b4b3654140cd8104eb) (ReplayFast.packedGroup 6 0x66c0ce467b8cf619fa15cc2b90cfd09ee15c867c8493092413d4245848a367a428c2091b4119fe428867e883721447ac428788363bfc78a428385061dc41438e9292af0a0c747485385063a3220dc41b10a50ad678c82b4835f15740d744eb89d62d3a468c0c311a120364068b5692a70a9c0c886c68e3324fc2d58718924b282c49248b790ea2d5a434c4e310d12186242886090972d743b186088db72d3c3c1884a8c071b6c3014837819620da3fcc7f916b520d62f488350ce2116a34bc95b0d2d210e3b085ab0d3511e624d84788a7b2d64271853c867315bc19c47f792ae1c623ebc92709ee24c43eb45498aa615223ddcf711ee613fc45b4161885205823dcc84316a905be0b78b5502ea1eec3dc41f383e61b743fb82908c2718ec3094905920a2d3a4a6c2c3169d25265728590927b17342498b669277109c49cc429034524de3b1858e926b0b7c5ac493396ba2b943b38310924b16cc49245d38aae174a496cadf16b9249643e8af31305248e21387b092433c5c15a491d8aea1caa48bc05d0b9d2456154829f16cd243e2b986c49213156c2ae834a920f250c5ae490585860b7a16ec6b705b9240e0fe87ae920310541f148ff8cf619f247ece811d1123ee1bd837f16cd0f1e1e3854b16a9107e5a6811316fe107a030c06100ca08c247ccf030ddb214c789841a80db008400c8b4f087a0274376406b94e23dca034c06900da08c2033c06700d608c2479c02100322d3c161807091e3191c5ec864891db1cf43d248e789322d620a7c14f03510b9e010801f003210f417343c79df60f1c77e41259a22343c092881516992026404851e91cb2bb42da437f9d520dfc755437b9d563aa41bd88e18a7e2d4a46fcea9178a3aaa345c68b051d0ca6458832891bb289446dc575121d23665a68a250b09235e51289f713d92346170874c919f156c41786f8919b37546f547598a3e21443ac47bd80c6072a3c8c7bd16a90b9e1738790887b097c21e48c9870a13342624099888e026422748c796ae1abc247411196ba138c0f48110918b254c4ab81a4917b0664006803b1179230e0f184c2884310845a648bd8346173a45dc5730db622e62a781da916f117c5b345498db61522349c69313fa0d4219cc6db06711f666f087d91bc5229e5a9834f17820d32452c8511ead03a604984ac81cf03a4073822c91472f041d948a18b5e06a244fcb590932111a44ec46116b1226e306860b034922660b4840482c306340b04897865e1652199c5a910ea0692179c2f306662d4a44ac1c516d1223e4478b5680ab0154085459f96aa1e542cf48938f9e000c0d3488f8bca2fec2de48878082129e2538b52910b2d3c12b8b8704a5220e0a582af045922065a984010ddd21fe5a9837d080221c6020834c8f932d5c0d286990f91018e10d8063021921b674a8eb31d6a14fc740861e90d70fbc1c483d88e3317fc38c486996ba1e0c4aa85908f4720e43d148678f6a1732276c66d09d901ce1168073046121965a982f10b95218e2ba845a82af047c0908b66829305240ab814490c32d5c3598a8b0df1217e41f86e890bb2a2c2e6485b85aa1d9242cc6010dc215c43604857899a0eba3ebc1c303511efe5aa8ae50f7d1e16548891d0f1d1d4e5aa87bb0bb9093612687528c5f0934317467b8fae19ea147c7850fae0a3a232c24d08c9106e3eb841a8c770d4c31d45278ee2149a123c3530ee207841238e9e84f71dc413d451586a6078428a8e0285071dc414146598ee21962122c3530489082e1a9820a83bf07841a981de84130d4c104452183c21dc41a985211dd509e61a9877103c209e2310c1e106a61dc4310438186a607841c043fd86a607841fe452583c21dc41a98524851b07841a98771051a3b12308c1e106a61842291c35303c2148a42ac1e106a614546fe428186a60784140427586a6078413a426786a6078413341d586a607840ea465180161942344c24d0d1105c612681708c73093431c452b849a14aa28fc24d0a3d19fe3c2867e8cfb1e1433e42b58fae0ad215cc7d71e3a0ae2429c7851e9121463c28f4a909b17bc2f981a485a713a424a841905a611520c7c1630289062e0c5818f0345212e5ac884982ca095a423c1970332068a422c0311bdd20de5a680cd0ad213ba3eec5110aaa1cf441b47d98fba1f640d448438bba303c2ec483d929e25440d2483b8e0220de5fd86fa90633aa41bb8eaa904b2d6c24f819307591ef64fb87bc903b2d4c1b7804106a1205668886751a1d204619786b30469203e41f8734901b1a643ea81a490170644160829890133dec7b08f64900f153c41486f890033dc43e78f728fff0b0c14b47fd83c20d4c13a857d00651fe624281870feb11c45e685cc8fdf22d41d5ca1f13d9090612083ab012e129204ac093012a12923f6cb5b090a060423a47e58abe3a7473f8e888fc722a445681a48bf70a9c2fd47df88c62d623eacb5715be21d4247464f945a287c195400b86a6193c3ef8d7f039e1f5400547df848a002a0e7c1cf1ad91e165ad8f4308563d121a9cd33065e34d2126c35316b507860f0855d04991dc63b8878516a51f5e79084031e3d1f5610582088e4f1c9c5aa4185830a1f123e9c187092e11ea301c6030ade1b023e8c1850f85014602880290b9d1f3e53d8a7903511f36301856f03b51f2e1f783e28f93)) (q (ReplayFast.packedGroup 6 0x2c9e2af8e7e964b187c312415f82d6057c2334b21820206a258dc9ab0f712c565a983f3069524de5ae8ae5126d2c4e1ed832b12f109ae6f0826b1bc501de1488077052525360f5894d05212c4604e81a6961f0b0c1484b0d8aaa19bc3034b0b865e1bfa3cdca2b0f352c264768732960f249c4864b058e721ab43804b0389da181a580c73d0aaa1bea573cd7f15cd2bfe0b3824e81bb03743234afb88220f9c1ed4af9880627dc1ec4ae78c222b9a57ac2fb0b5e12a2578c56d159d2ade2f485f7156d2bbe2b981da95d7100c4fb83da95d30adc14e469590ea1a5238ec5b30e391a6e2d485c50d352b9e2be803295c71c940d44add819a1eda569c87d09492b4643d84ec959f25ac4504acd8296063a552c8750d2d2a263c184e30b2529f65a6883f154909ce6f082731bc5214627688370ad21dc65f685868e43052c0a2463790ea1d7a06cc0d901da1cba026cb5d070a1c82014c0290099188631086248a873b747774389924e06a21a9c3f108220f8a147c637088107861c48ccf14fa2144147877103c20d4c2a18f108ffb29f466787fc849b2a24126462587121892123ca7d199e21441234515999e29f428a46638712198a1c5c3890715077e66781de8a430e246678a7d10a21482310cccf14fa18821c0cccf14fa0e021fecccf14fa0ff2292c38914fa333c42885248c23333c3084523999e29f42914855999e29f442a4281999e29f41404275999e09d20eacccf03a900ce53e80328ca329f4328400b94fa002c6da8dc887bf2a241ef444195121102565c3891d912b2653e8db2958b29f46d84ac187123b2a38eca0b0e39013602685ce957717a4276864c956f2d3420a83d6955710541eb4aa5969a17a451587250f6d0a365a983f30ddd09e653e8389199e09e43128a8d05192a8e0188dca953f22740e087ce8d7f2d3c0ae8b4f04be13d435f8252953b0bcc29d4a9b95be024c5aa4a99913a112254bc6ab12c91b162ba81010d89186630c82488d77164461186ba952b2d34512886280eb01d40d34a0982022822547cb5d12962522546c8df1d292a265ac8fbf09d63f021c4cebf07123afc4a38ec087132d541c48ec08a83376c2a047738d9e20fc409464b8c8e2f6c32542778bd21dcc195426b84d62d3a139c27704e6069a540cb55127e27dc2ec4a7d9b4e07ac6d44845969e37346ec884483d707ac5a74a7b87e60f6253ac043034d29ce4f089cf08cd1d66783875894d722947b44a69916622d40d24a678606119a532c2c3052d1b360c486cc94c727dc4c14a618c3e297e30e85268beb17d445a88ba94bb189c34542699bc209a46f1472985861ca252dc2c3030e0aac14e4a57882a0f6a527c4870b9929160d288c50bd928fe6678b4d19f2205413a4259887a0962133c267199d276e6e08dd513b528f64298ea094772d5450585b309f11d6649087588ebf1d7c3b081a484cf099c0ea881519f5180e4588602947312142e64a3783221b1a51ac097012617722c5c2fb131226442c5433396aa1d4c19984a886ef0ddc202403d807a157441d4a15942a2d3a519c32f091d28c60c6819305fd0fa620783e907b528be0c4818305fd28a65ae8425022104a6094837908450fc61f383f089ef3aa427b8eaa944f09246f58e0094433aa43eb8eaa943328642cb4a1b96aa16cc50d424990a20922293c8510a4d09b6428826c8caf214432b421990a2086213cc85104f118864288620851b21441464a1b96aa2b942524a19980e164a46bc5eb11ad285e2f589fd13d90b3624b82cc942b0b041484a1180b2173a504ca250d89280e15286c693ff282c2ad864293f72d7457289430b35227644e87df034d10ae2158b5a93f3121c27e49e596b612140c38470921f22d448749df8aea20fc09e49319d5224c475549db806237aa449c7df1125053e3ae814f0dfd276626585e28f6b22d42b9890a890f121c3da8b5293af005c00882fe93a32d6c3b68ba70911272e06680d10e4d27261ab87448f371e6c3a24821902e20845b449c58ada1cf439748a191422d524e1cb230ec6217a449c89d112527063ff8b4c937f17142c248a191420bf2173c08d05cd25ae5aa89a712d50dae5ad8485030e0daa4dcc7390df923ce04e88f29363098c12e8b66934b027420f421f8ed2087a4d1cb4f04be05744424999814224124cbc7670ed2069235dcb5d12be165a324c64917b21aea428ce0f105e3832104c8510412264c6c342098412367a4c9cd911b262ebc6bf49878be61b424c2c6990eed26061c2876483cb0a940c38582831f0794214818e845708b45d8822a8bab2d4c2ce8bdb0ba9176e163829d03c62d3a185c30b0bb51f16448830f12150c765ac84e306391db6212876c816706243e240698bfa18040d240678b521622030c06700d20184059497f83220a724becd7f0b4925ee155829487f70b1c16187810e5d0a561fd829492f317643dc897787ea2d4a363c1e30d8d25d62f4881292e70a9c14943e193620f824b8c7390d5e1bfa4b7ca23145a0f6a4b6c093045925ae43d875287e30fc45b34969854e0a4a38dcb5310e61c6a324c5af0cda1922119c233170a08d24b3c4d30bc5194e3298dd91b9925965ab8ae1091d256e4f9894b13d9042632281090c8519fe15381f1053919f62788adf02210676591829283372d745ab87670d562b84188848f0bca) (ReplayFast.packedGroup 6 0x217415481d700862edc5b383f1074e029a03dcb4d059e1c44215807b0b26163c54481eb011e1b6c127843d013e24e45da8028814f103c211408f814e023a17ac949085e2d3c0c68b5d181a250c5ab8adf16b20594388842b0852166c3c1834103ce0bd4006818d16ba2d5c56f89431646207c179849f0bd22c3416b8bb710ba064217ac2f516990d0603d849f12722ed402e85cd0682173a17ac2cf05e925265a78952927301ec49c445988be11645b3408f811e1122433cb5d0ec62522217cb53178e156c5058b4f031a0bcc24f8bcb00f610bc5a6805f059e1054086886707ed2f2e5a98a0b0ab60bcc24f8bc307ed2f26505894316ae0cdc56f86af172606a2217c42b16a6282c5ae842f02ef2d4c2ad8a0b16ae2b7c543888f118e17040bb84ec978f2d3c4a942ad96ce26c41568230893b0e7c3b242d189d20b4424e4749927e1d225e2c74103912f0e24385c88bbf090c17d85de976b064c5da460f9f02147a076c5550c0e03b441d406b80d63dc20fbc1f70c1d2f0620983da80c302340304a39830228e2424cb4f09c621225dfc1e9169d23366df88cd165d10ee242843a881312042044bbd8c2615f45a349a594fe0c0a08dcb4d023626925ddca8b0b91209624f8825176a0eb20c6c711084a2d62086cb4d032606340d1810c977310541eb4bb78ea6231c17d4bb5831a068a5d9ca850b692ec620784e08d3b017434e4baf9bd609b2098c131091d0d1e1a383d8971b214c5c64bab8cea03aa5d0c26717412a3e5ae8b23151d126e24d8b5a9477306c51d4ba99d6e198a5d2c53f1d012e863098b46972321f44714b859d2a14fc5924b7187e60f622a8cb53141615441fb478197223c1a19ec33d114116f616a8b84867b21dc3a9427d8f0223620a3c699091e16f40a3833c841f09f4107499b933a30544cd4127824e001a46ecb4d107e22ac5a68605144a23742ba8b70973f07a446442499b9a0922371c57502011b3e41f86e30d9e01a44df49878ae6261a5cec6cd08e12c6e2d88b1a89f713ec0ee87b88a2b032c28a41178c0a045a5cdcf03056928265a6883f144a28225ccc18712f51e3e4ab8ea08ed73c1415a474993561d222b6c3090ed615b43c74777830e22f2390c6cf0eed060e0c18720972f22bc1e94b9583ca33e21b0cd1106c2343a5c9c5af1356260a566c18315990a262788adf097909c6138828897232e2c77944178b52129206cc0d9035101360268bcf082d2e3e0ea85a4971b3a845c5ceb715892e267738626970f0e145c2c3eb07b12e0e17f830496fb027c2e84417870a105a0b8cf551eca3dec28f817104e22df41444b81899a024c1184b7f94be14a2296c2b70a5924c65a285791262187c3ec8a5e96fb2ce42328f771e9e1a32551ce7f15452dee01481a296ef3bd47834aa38a5214fc5a244419eea1102088cb4f09c607a4088821d1109267e305815687fb36dc1fe8a5f154621522b3c3ef0acd08061008b768bbf2fa42ef43799356267a1b9c9b106f20dca5bcc4f10ea501c6010809d00e12dde5a782cf05ed2dd6442825301420f525b9c0cf01922282449cf7111263dca5b5c5690e5d2b0629883328f630e3c3d848bd83e225a232bc011001e22f2141c6570505086610c82828cb3195c32c43df8432196213ec3df04f909c61ef82708cc72b043314ac995823b82562cac11dbd09161228ac884130824564426d9c0e09b252acd9d15890be624382f8929b29545ae47958f2a2d524a0c7631299046608c8b548d2b250434a42778bee09da52dc1fd14b51aee35d8b5c9397034c4e5476d8eda2d6a22bc48516a6121c22b83f6938718144e148d1817a23421fdc2c107f5254e0f189528e3b1c745aa42dd8dae0b720d7c32f035d21664568858906b20d45a649db96d62d3a30ec9db169d149e30e85268eb33bcc3ac46f187de1bc25b8c1010611055e4f983aa82272d340ab811280ab2d3408e80548a13021c28446258c3e189476e44bf9e0e3b9c779410d813e0432045c08b097d239650788e490ab21542934b6f842e095a032c24f00ca095a5b6cdeb0c312dae6e689da86e70dcc21e48519dce3bba28acb4d019a2142124c51504912d960fe82c305392d8e1f782d507b11dc60f187288c2b2d34276877109dd00ce019861496c3287c3da43f587ea1004254461d870200c430e4a55932e27ea529ca5314a92b2e2e284208af33ad4565412b9a2204ac687444182e211941ef857904fa1104107406780ce0692321c6430a4d2d7e167810c91bf106c7b442a185420a72321cb3b0c390e267548eab12620e2206ec0dd0c8521b656588df10d92d4674e8b4485772d3c15d852c969738141364b499ee222747b946bf93461afa5a3cd9b158921961b48864968b3acc565437386e626c25a1c5a5006507d60fa81f703452d0676d8eee84a32ec41284b3f8066370259ec83f12392cee0198616967315e42204a6194c2189259bc61f1442189259ace8b1d392b4e7598acb1db51e5656f8ad28b0f2d3433687950b0d2cce77788f896632b7c56a4b2f9c020922596c0331b8237523abcce5169a33e440a83808a47148c293424d8d0222943ab824c94ab29542334b2b8aae159208cc87d15be046254fcf71153e3dca4ecc7390d5e1bf22b8c0590d39076e2b881da805f00ec0174409856610244ec4b29854e160a421c5c51085)))) (q (q (q (ReplayFast.packedGroup 6 0x2d5404983af076601cc05280608d4b20bc40f829688a31adc352872081e72d341e585bf01e511365ac8451174611325dcc91f0b192ede2718b9e84073bf41e38202970b29d40a74b5f91160cec48689270b952d0e5a684ed035216fc2b04b0385de0eba185c1f90b010bb65aa83ef01120eba0ecc2ed0615072e0d381cb03b2084215dcb4f03d20aea0a6c1eb0ec605345a74af59022092a55bc81f0db21f72545c6d912e129d65ab86b315c205ca12cc259169d299e34c8b5c948f1d8c570859a918f2b7c46346bd950e1af20c5c6b315c2170a02ec1a3031601740e444b382d605d448643718192032c259837094732a2c5ab4a3196b6121c23849bb9afe35b42be8b4292db0a9c26681f112d926ce4d989bb16d114864148b0483c3148434581e1141b152c76942eb85d60c2a1a2ca1f068927fe78286ec86fb0f14270437594fe1bda120c9f704810dce12f826106e60dd41be81a692cb1acc4b249db95c21a6456a46ab8ec6069434c86ab0e4125de41988410a6125d62988a66922f059c39047ed89321fb2451c1a30316245a1d8cb5511460ec2360c1a50f8e1b0249cca0d12ed2396133863b1b0e2d1c4ed48c9890a121c19b8b52918f2d74591894b0b1d22c636c87aa915f156c543870290ab0fbc48048258ec216222e6ca0b172511fe23f85cc8fff1f8c34a45d3923e174a3e9cb29169d1ec66e688548eab2d3404f8b5e8e2328440d1470b9cfe2e12375c5bb0b111b8636c840d12e91a765a781a309ca058c12b469b854e078c3ff46419b6e2d3c6e680310a41181e459889a89fb12143e94449945a1054392442f908e2ca20e3c559107506ae505855b0c81018e5ae8adf00c5055e455815682b316a44ff414390b20692047c83f0dcd018e34c858e80970bfc5dc404396ae06ac0a18043169a105402f8b5d15be012c24f894316b22d3c0b282cf0e2210ac213858f151207ac036815900c60b2c186836680872d3c160869d16ae050c5ae8adf00961c44215869b0b1e07ac2c98b4f0f062d640b282bb05a22bf457b85e9103e05dc0d58043093e1b6c0ac826104c60b2c3708607011e207c2f48b0d16ae181c33687c10f9e29fc44784fd10f61abc217408f8f8211240e38a7f061a0fc43758b0d16ae2b7c2ad887d0c0e223c0478bc88dd710f42e5835100ae11ac01581c88dc315742ad834f06a20f9c270469d969e254a283c4d30a0d1a6e0a1894316b9173e5268a510df10fe67b98a4707f10b6e16d824e8877137412b43558716199218eca1f14d227b20bbca8511c9050e0a18176861f100c5674177969e2d3416781e9093e2d642128165063a0bdc187882482872d5c0d58177169e07a4021849f16b2109436c82d10a5e138c33e8bbb08760c74464896b06aa050c2ae855b069e0d44240847d07ce26c416088488ae30cbc11744db8b5223c2219c47d06da14ea0facb4f03d2136c2e7417782ee2d340d58571086607d22e7c26304a910ce0098017086507d61f982ff120105de0bb842516b105de24f81ab07e6010c0bb881d0d3a2d643d881f516b22d3c18e830d087a2124160447b861a0da41b3417782ee10945ac41778356173c5ac847b009627cc3028a2302ee22c44f6447b80862d643d8847b002620922e7c1ab07e60e4c49f83d8886710cc41241ab96ae2d4c543887d1416156c1fb41938302072c0e4417780861ec424f893f13e6012c3028a2313da0eb441288af177e28c40db81a5031a0c145a740f990321acc37f40838f3e2bd4400404b96b21b8449c8b5d01f2257c6068b1f16322c8c5ab8adf0e2210ac2cd84eb01062d5c56f881f12be127c57b8b4f02ca06ac5a781650852020c2158b57103e257c24f85e90d3605dc51c804b10ba1bac16a81ad00ba064c16081c907ae173a375cb57093e217440f85e9161a10ac56f896b176e21d436181430a9e069415f86a90e1608420d5cb4d00be10541678aeb065604340e4896b10ba173436c81ab16e62c044b881a887af1d0401e41938bd22d5c56f881f0dbe0f5c361404b969e064c5da84e50582012c12746e1969e254a1fccf73153e292c3ae42058e7a1bf207cc7110856081455b881f12722d746068b1f16322c8c24f8bb9169a05dc51c8bb9169a2d7440f8ab7085605dc5868b5715be127c4a1869b0b362bdc07c86dd0dc21b7c361885d07ad03e64a18bb9169a2d5c56f842b156e207c24f80f910ba06421ebc80d10ea1abc375888f085e023c30340f996ae0f6457c823d01f225ac45086af029e13f20bbcb5716a621f40bb420592722d745918c0d0e2210ac1eb8a2d0eaa2d345ae894316ae2b7c2cd83d907e60fe42b18b5313222a1c43e88c705f6156410285c101b60d02536c13b0df925fe572824292eb20843804949940a103249cc711084a2d6223dc69d0601050e2f4881f028610be40f8b0288472a1c359833682ef2d4c0bb855b0c0d018621e8061034d0d062b08bf5099d0bd6505855b07ed086e40f8974831b2d5c54386a914860cda053ca6911ad023e53687c080c72d34167805f093e1054086821b00c629d40e4407b832211ea021c2f5169e06345ae8943093e2d5c56f8b5902ca01ec5a7818d05ea2d5c5ac816516ba2b7c4a4881f085e250c179849f0bd22c3416082d10e2210ac2c78a8903d60aec0ac825704c2098c165808f087a015c0c8897f0392) (ReplayFast.packedGroup 6 0x1d54104820b188e35b23aac7550cb230545ca8dc4988f1fe45ac4c4583aa18ea5cacb4f172a2d6a621cdc51b821502620c1d5011e33ea5cac9531852310431d8d6d172a075260acb4f1b9a00c460a4c41841630a23aacdcd169e002c01886548e57002c6e286528e17126c24c872a8ba31c2c5a944e9814213ac4cd408b870e022a04dcb4d082a026a0fdc3f307b5026e5a6805f0ea90216042809b070e07ec2e8445589d2115238cc9970e3130fe179887d05191be602380450df111162228b5c987b2d342b7883f0b7130ee455856c987310ac23741098ab60422436c86d168930de4af8b5c986b004c00682d504792aee40d85b3157515862b08b5a9867133430fc425098915e65a28579151a187a480c3f3120130c65ad819909112fae0d486b315c21a640b947bf98122d622f1cb5512861efa1f6cbeb0df90ac626982b107da178a5bec6f5072a229a565cacb1699086e3bc883f0435130e04984c28d0b20bc40c8296824b344468781250d0a2882132c265169d179621585e490cf07e45be44bd96ba250c43344938726250c25e4445884a111223fc49308fd00fe049811d007e03aa617c5690b1919ae2ba866a85b713ac16d429b87e6295a0bec17d053512ae2558b56985b2d4c022848507e6028a615c187052930a66bf857d184d19e64228b4a8bc319e42f04c1b969e078c1328256821f0b6408788ec97df28e42794bcb88060f625afcb550726306c5e58af909f1258e248849516cd16264b1858896570f4c0474ae795ce185a258c42b09d612c42294a9787460e841164a4f949e2d6a4d9ca9716ad080e5af820292fb153c41d465f93663bea32dc65b0cbe2a34750486390c62d322d2c2670b4919ae515866a8f532d4c1848b2b0f51174e2e9891f0aae2fba3dec1d512f906ee0dd87bc984f361c5a344db93ee17c426d4aab92862a22228c0bf0186031c3bc84508c17257c4aa8aaa8c0f182c306860717c930961ac834c98432d9c198845916b1307e0828123084103a604b80e8983b07945a74a458936126436c872e887f13b421f4931856e0b145b342bd83c60a9c14b4113857a044a48ec49b1239119e5aa893f08cd2226294893090df22244378a44982f1cf42c64c159bb237ba427c839109e2da25f6c6a706b52d4674a853f16a124c65f689309827084439e8b42912f225c5ab4c11885611c2607ca2116892b766db80310a45259e064896690e321c421e496781962b721ffc3ff12cd225e19788971846171a5dbc2f306a11c8e49f872316a925662cb8bb715a91c8e4aa89590e4523ce4798b4e98171a8c0d44c0996b6125c1d6414b865e052c37c46238c56188c2544c0790de06a237bc55b0ded1e1e2a58786888b2d74271844497072e0c5ae4c059df60ef477e4c038d5e22ba1b4c62b10750bc61b482f098032d5404984cd1605027604e89049413127c42e492796ba2c8c4aa89268c330e0401886188b7316e45a649b393663bf2322c575141100ae0158350869f172c201834f0aba14ec3224bff8b4e1fda5fec55b0df12fee2d7897497f32a1c2ca4bf790321eca06cc9df01b12fd65a6883f0c0a09f25f9c1a50fc6261a5f8c6dd07592fbe608856481df040422d80ef0351208e359882297db2a345a249278d622d62135ce9d168a249c755426984d609a2178c2f106a12fae60086f697d322cc1a24717969a1814512810081b706a447680db0e610bd617a8b5283571c5c41485b317e206aa3ecc55b0f6509a63ec8b4f000609a40d34be785aa0fac480486b928621ac5aa45fb83e217ea5f2c1a5111a29125f0c0ff0006080a5efca251156285a5eec48b10b52f6e5a785e903ca2d3209ac13516b9253e5ae894f00c52f5e5ae894300c504d634c8ae10b3104c609a813097ab2a1c4b24bd396ba252c0314bd1945610125dbc4f115be1ebc1c28b54975b0b1c12b42538142094a3c9c7e30f250946128824e92cb25945ab4927968a24c44938ea895db1bb45c48f049507282c2ad8a871721208e36186f88b6b282c5768a83104616d25b9c04316b51b065ad8429075916de27186c08b13168c2db858889d713ac5ac46d1915a1b424bcc97905e60d2a4bacb550192033c17d89430bb919362f485af141619b42ad881f0c990d065a685eb14461082096c42516b1041e0968107068109161228d910412082c6b68bad1b251c864ba8b548d831c845ae432986521b0219ecb5514160cf22efc5df16a904460888b5c933f25144cf48e5884a2eda140c28111c91c465da87108107020c5aa46cf8d9e2d320c5c18b16ad1fb63f68b5a8ba7174c5a9408f8bd2023a0abc93f02ad261e3728986809b01345ae4b1b96362d5225dc0d116e511165ae8445097516665ae8599183e163a229c45316b90d061a08b4c82ef20b40bb450983ce1422421c9451085080e1018efa837f059c0df87308dd7258c3a145a18b421baa5e7cb5b075a2e9c2e44bcb83d613c455784bc95472a8c5a945078552141a255c2f305de12ac5aa42b5856a3c0c782854b1da6189a5e4c81f15150ece5428adb076511de5ad858f16b210ac23b4b0396062d521bec3bd06f92f1e2718b58977f19b44784b5f838603fa434c6af042102960528b548f0723b411d47218f0621a461185968ac3211c1d643b3905a16d21d7cb5f11d903f65a6866d01fa1582052c4cd03d2)) (q (ReplayFast.packedGroup 6 0x1d8c09a4c83969a288c4df4201969e05941004475947211d2640cc73040523462f788d098ff33ec1328108970b2e14379491182da10122cec90d183224422a6c54d0b39235e4a588d6824b2d14092886c94ef01ac470822114ed2e3673f8b531d2a14fc5c64c499892297a5a8ce8916a122e60d286c3117131064ab8c41139531f603588e116d131ee67d8522824b33ec0924c799d2a1e3c2dd4125824a148a63bce8b1d3a21b2310cba50c4109966f182651bc131d6011802109ed31ce06480cb071131c606880d3071131be00c801b09ed20965aa82fb128916ee5c58ba518bd168e2dd85a3104929de7b88f7300d6200453b8676849b24847d6824c98db0bec43d8752928b16ac4a287b898d73dc47b9879f0fbe2f82444ca5f11123b6a62dc5791db52f966c38be483a307443e040499b9a316c5a7402b809200aa634cb3f1575319e5ae84251705026e04d81a298cb3b4c5c5491b968a272a2b2ca0712361592631c5f718c525fe5aa894312fd318e5918c5c966f0f1c59b4269906209a23f2c78f0fc9318677d83c51df9317e7448c4698872d3c7408a3d188631647444c5b967e316a019cb3f006514a62948578988f26ec6214b399376311a29acb5b084a14d2232cb391f02119236dcb4f087a1b6a038cb4f003201c2439c8a910e5260e28285a91322260a62ec95518a12986740857d04f1146641f8862817f02fc06085188b0f0b642c381a894ab35fc553861114a928664a18ad48a8f1cf42a3426984d22982321cb4f1b9a00c432146ed8dda3d4a3f2cb8b0fca2862466c0311199316e6ea8c598062289a62bcdb71875315649f824289bf137c26c8b66838f2a1c4b888ed038e06a242bc09310ad25fe4bf8b54933f3a244cf43ed91da06a42ac83ec97f32fe45ab4c53945e1fd2458c819116104262d28b3b14be3a54592812504f100de5a98109006d31464fe83aa91cf3a2c29442f185e22d4a350c42b08de239c5ad44a38d422d7223dc4a300be105423d487390e61a5a588cb4f1622096206ccb4d0aea03644314c4f969a17a427748e19ee229dc7b944f789ee2382626cba91882198a625c57d171e2cea624c57d1675311e7838ef318872e2c50c8c41951a3a7202acb4d082a01524a8c9c31699105e5aa8951082d127e1e68f0e80f7127c03d4bfd858e20fc14840518332014252ac57d167d264e5438bfc81ab2d5406a84a884cf099c5a38a551326169261dc033144e261c619c031165d1bb63768be11e0505f61058c450c7635b467c8ce5055e05f2615cb4d19f220543084be5968e073c0ea4bd59676073c30b444d96b2125c22643798b7e0de25decb5515e6177233cca870cf11466426881f0a3115ee2bd88ec9743219c4224b9d89c607a461947d990521f625cac5a5167519e62a9867896bf287c61d438d871e211c1c64b2f9b962cea564cb5b090a2e72562cb530ab627f42b24abb969e37340188dd5175d1ffe3ff81a48c8b2d34302864483ab07545a38a5513262e3a553cc4518511c7638e8b54947735b42be8ba08e3b21f45798a3b0e391876328861c948f1ff44338653108a311a0efcc4503bd286675c8ac493973ae456446639d72198a4abceb71591196e4ab865a9377255c751485390a6196a4cfc8531d4509b66f6826c930f37b45974245848a370a437c2451b89002e122800a841308246e14867841237123fec2090015185e3fe86168c271ff46e0426784ce184a31dc2670c7507560ea86128dbf121c24d85c88c3321bc0d242818502186210dc6df043506f60068866837706f40dd494f94d22f923c9c0c70f2509261408248923b22ac4cf48d58db220cc40b881288ff11fc5ad45898bfe1622469c4991239231e4638b5c90cb21945a9486b92aa21aa462c0c5129d21de5238b5c90bf28645ae47e9833200a2228ca4308a110ce2198b528c9b22b44c341cd8c9a07343f487551d021f645ab48238ad216e206cc10101b119363fc8b588c8b19145a64399944623144f6434397ee156446a88d30bbd0c5633a80ea839b1d54740839910ee217c5a687551d02156c5ad831516ba206c5ac86d9039a2d3c2228b5506861934069882290ef0c545ae8b5b084a2d6242fcb4f0eaa3a045ad881b062a2d7452d87d916ad0eae45583aa86872d542d9855b068617a442f8abb10ee2d7c4e5482391da1ab438147d38bd233ea395c42b0e962d6233cc81910450c5618a8b4e8c3b194c33c44718706211a18ac47119f207545ad8b59062a1d54740861d0ff22d5c5ea88d317ed0c565cc83148c3b11c467c81d50c76082421589e51ada2ef43958b590e9626ec621828304da18746e64745855630aa18acdf90c7608246b68bbd0e5608645a58c4313760b040c88314845308a426b4471972a10ac3aa8e8108e20fcc5ad83db14f628b44af8c41154e2ac44f287d30dba06640cb819105aa2d5458d8c49103222c43f98745138a1564430847898831f4c5ca842b16b627946b6820b04120644614872b1b8a31243b18dcd108a0a0c136861d188226ea238cb9508e210ac5ad819108de12645ac447198962d6c2428187172a10ac2384c4b9afe09146b6820b18521cac62489c319f607544dd8c43050609b430e8dcc98931a6c5a74b95972a1a6c5a74c47969608625cac7551d022d5c5ca8bf711a62f525cac7f916b119e633c82188eab) (ReplayFast.packedGroup 6 0x205467c8e951afe35b42be8add049231dc63c8edb0531054e07f8774809b01340f18b4e809b01340f28b4e809b00dc5ab8b55169e022c16182d3009a08f4283838315f6211c2c187f5053e11f427089b109a2137434e88f313461fa40d383bf04de0cc2026c6d9103e2adc5a9864d10e62a1c2ad899307a62a2c41d86a90e761cfc1db81a5109a16840d48309111621e42e0864f1426281c19383d106ae1aec07b89a1163e192c4da8152806f00dc5aa8b5d03e201345ac45d38036007c5a440378ba600dc5ac87f8878b248415c88f911be1a1c3448f4f04e21bb434641098afa35b46bf8ce50a56042428e8e810d5e1ce454386f6877b3bec77e83bd078a258a2e9ced31d2a36dc6728cbf1b7e37e46bf8d6d0b4a15f461d85d3169a205467c87b118ee3b6c5ab8b5b16aa18ec1048845169631e430e8ca307163b9c3348eef169e37343fe80310a56189c3b582b916b223947a786219f022d647b08a6b193207847b88f730f3e1a24231827117c20a3c1438cba8ba700dc5aa8b5716b6141c1f58f811da6339431d8db7041232fc4228df9169636fc6bf8d6d0b4a15f461d8c790c3a328c1c58e951dce19a45a781e305862c3c04584d5052e1a9436e8199108e0a7c3ee82d505de0f8c20c84110c8631dc76d8eef0ffa2d6447285d11e9e2e6c13d85248ba303fc10186bd12e114ae74a862104f111c63628b4c8897078c587808b08e20f6214ccf811e9e331201bc03716b507867b08686806f3d3c672863b1b6e082465f88451bf22d2c7698b8d16a61874651838b16ae36fc6bf81e113fa22ac2e98b4f0062078c01b8b4d19f215d440a85eb144a184414c844b058e2a54080867110023e046e68dd5144e2d4476d8b53144a17ac2ba88ab1da62d546db8c5d14da0c943c28b17163a1d1c7b0865f0c86199c5bb85d104f614aa14ccb53006e2d340f085eb169e078c45589fd16ae0cd4543855b0e3603f441787a913b21b743a88299058e171413e452b8c7e2e6c64c4037969e07945a781e303c22d5c2fa8b530ab62a1c16188ab13fa2c3c14b86a50dba233c4b88036866b17d45a9855b150e22ac4fe835b0d5e00de19a85f1006d14965ac8f610f7632620f0cb4f03c6081c6bf8ce50e5233e45a688150c222d3c0188f0f1e9e2d4c29f8ed30c7636dc1048cbf108a37e45a58b8d1cfe1874651838b16ae2d5474a8dbf1ada15f43d88c3b0ba23a2c5518edb0c7e1ff44908dcd0a4a27fc7a98c93006214fc74a8db71afe3b9c0f086ed0cd22d647b0868f0d0623fc47286870a551ca65a781e31e1e3d3c7698ce50c7636dc1048cbf108a37e45a58b8d16a61874651838b16ae2d546df8d7f0e520b0c5878d6d052e1a9436e8199032e15f454385a5053e0aa4580897105aa30ec07f83d906562d645a883e508322e747b08edb0f763e046544cc79ec205c207ecb4d0aea17ac51280fc977f10441ed4207854a081a536cb5911ca2d3a07ecb4d01fa2efa398c73914da1cc2662cf0f1ec23302661c6691da6330464d8edb0eea2d14637820299833b9c3348eef0ffa326a65fc63b1851106e49082b90836237c3448f790d1a09c2304cb5d12c2182264fcb591ec21eec64f486f90de211265ecf65041e3dec3464cbb9ea6147c7b28f7a88ab104c22a4cb98f1e32c2295c6390a5632de1478270843f171410f4cb5814201fa655c0a1133532967778b7719172e6c13d8c988bff1a24655420d89d608320b8c68702e1087e2ff821e888329ac7bc851f0cce23e447f8f5308363d942204221844206a20e2c1c50625077e64581de8a7b3b9c3f2877512420ae476d8ca486fb3bec1be8efc883b064429a4099934e107203acb5902ca138c29e809900e932ce63c877491fb255c47e8c4099632ea462688fd8a7e23f2652cf4f1dce3d8477787fd124229ac34386ed194932be5f082868ddb3d845ac8f791ef63dc47b9879f1eca118c37648b7916e253a656cb5d15ee12f2650c66716ee09ec6504c9f8d02327a655c68d041d32a63338b771935329e334862704f61dac64c4ca5991a32920efcc3904e1073e0ea81cf03bd0936332877511fe0932652cca504e1325e3438c96992b1a2464a4ca58a3e30e23acc759051d32467a98c9099473a543308ba510a532863408921193f1a24535820f1ef21a3264ec775193723fc4908c998d0229ac64bc6891ef23256138868d8a3e0a3a143cf03050d1a0e3468f768837106c3414c9388363daa452c8a50d0532464528f6a8ffb3bd478446699de619a232acef31e11194632886548ca71ff4329400b8016194a647c6510ca51a267d586888c733eac31c428f9f560a3a646cfad0d11322e7d6863898733eb41474c0f96462d7254cc4eb15312346009885a8ec31d84468405380a62d3a2b2c56516a5174e2e98b52928b25145aa45198a322d32375c5f10dd5215e42b8b548cf302f433c4793818a1e4a34fc3830d3d09461288b4e8feb1fd45ad4b478dba30e2158c483056116263b48588918b030446247e58fca31e2309c2670c251eb61c387ac83b30e0c0ec48b9909a22e20efc1df168d1f7e1c5866688c3303c76d426988c229e43ef8268991331cc5a24b5196a639fc5a845b792aa2c8c2db4c8794560cea029c09f00a60b7a3d9c55b0f6515365a988ad064a0c242a647a993fa1ea244ac06b11c222543dd4c8596ba))) (q (q (ReplayFast.packedGroup 6 0x31e456f861d19460e2c74a8b4f0c86078c16184d5161e31dc1e882970d4a1b7476d829f05521f741be8b5707662d3c0f182c30d4a2c3c36e87dd0056250c56f829913ee2c5c58e89eb13ce17d4084864912d62a9456788ed12e229fc1998a43169e078c58786dd12860b740998ab3047620e432e8531133504267c0802b13ee2d5c5a781e305861a9458786dd0fba0a5c154829f05323b4474a80911b6e339465f8dbf1afe35b42d28df90afa30ec3218c771db60f4426a80311b9a250c31d8209108a2d2c63c8adf0c3a328c1c58cfb0a9625ac0418acf0cce2ddc08489710c7e2e6c15c8b5906a63d84266437d9e1e2bec773854b0cd23bbc3ba88f917360ae45ac82d30f76134434586271ec20df40f189711f020d4c20d437d959e0cf45758e8106f913467aa8c931f02331a199c9f7066606944d487c109b5133664b88df17120a1a264c5a90fed13164a580a6877f065c36043b396b60ecc5a781e3040d0ece5ad82991da23a540158b5701222d3c0188df91b6e339465f8dbf1b9a37545138d7f1ada16942be864318ee3b6c31d82090c3a21145a58ca3071631e45ac83b3077e2d3440a8cf90a5618fc787854b11f21ff44908f6111be199c15c8ee70c4e1a2c7c08cc68897000c5a143d1833210da1dfcf0f169e078c16182d315f60a5c14f82a90f76152c7738b771dde24847b08f4f1f0211021d9c02b16ae0a647688e95169e00c46fc8db719ca32fc6df8dcd1baa289c6bf8d6d0b4a15f43218c771db62d6431d8209108a2d2c63c8adf0c3a328c1c5894b13ee3e041d98f8113ee252c0488b4f03c62b7c16184d5161e0a5c35286dd03320a7c15487dd1ec2152c4b580831142199c5bb897106a63d3c13d8c9917363b9c77743b3969a33e407e8575102a235c2f58bdf076622cc31f87fd1ec2152c4b58667173623b415c8f4f077e0b1c30a827d0b8a029c3a883d0877f25ac4768b4f03c60a5c14886a50dba06640cb8b0d1002228464c8971084a138c17f84c50dbe08541df43d18d6e08ea1dfc1bf04ad0d4e169842505fe1ebc5dd84c909220d4c4b1433d85f60cf214cc29916b50ede7a98c9303c21a241388809051d0ece6bf8a6085eb26644cd429996b22d3c4728ee70056152c74a8ce50c7636dc1048cbf108a37e45a582f5169e00c46df8dcd1baa33e46bf8b4d102a184414c8b6d0f1e297c7458e9d10da23f43ba861d194632c433283b3077e27dc3fc8d6d0afa03f42958edd1ec23bbc5cd82b916ae0edc7c088ab1506247c4008f4f19310ede7408f4f1f022d5c7b08df90c4232641db8640877f00ac77382f5169a2d3c6fc8ce51b6e33e46e68d7f102a184414c803114be152c74a863b041232fc4228b4b1b7e37545b6878f0c3a328c65886651d163a7443688fd0eea0ecc787892105722d5c3fc8d6d0afa14ac76e8eef11f23e047a78152876f31cc40043b381222d5a17acb5905ea23945a742f585ea00ac4a1854b1dce339431d8db7041232fc6fc861d108a2d2c6518e951b7e35fc28383eb169e373401881e30586079416984d5161e112c6ea8a27052e35b436e81990f1e32c4417829f0afa169416a86650c860f8c63b841111fa1dd45ab8adf1f020da47408f4f04f60df476e8eef173614921becdb70b4a190c6e68b4f1d2a31fc59281031d520dcc16f436991562a1c43e8a8312e2173418442f580562d5c048cb5310fa2a1c17a402b96b600ac5aa8b5916ba13345148b4e805700ac5ad404d8bd220fc198402b80562d6201bcb230bee17d41e986e680570edc01b804d0bee2d5c1b48db719ca32fc6df863b0412211455d8e95009a02444558e81147a3b4c5a781e316ae22d401b88b307a616dc47989a309ee2e2c329828319460e2c7738669076e2d541f58dcd00550da65a68bf50aea20fc54a87170b8a2554591881f0db217d410d86990ff229a430c811711da0da2093ca7f151500ae59185f70dce210446a86d9103e15f427b8e811f020b0c6db8ce5197e36fc6ea80311afe07944728507139e0b4c0458d6d156e0ecc2d28f6116762db47448e9d168a00aa048cb4f0586078c7698ce50c7636dc1048cbf108a194c6df8abb0506328c1c58dcd1baa00c41db8037009a2c8c2fb8b5716aa3a546bf8c63143e255474089ed07d60794472850705a6022c5008d6d156e3b9c2be881f0db2169459d8f8116da31e474486691d3a02445a78b230bee07942fa86d9103e2adc4aa8a1f13da27c450081e30ef60f4c34c8001111a1b2c34b884705e61fd42438bc903521a8c2758af715fa268c20683770df615743494091811e1b9c46a85b7024a210447989a31ec200ae76d8eef0ffa0df40cc819704fe211c16a893b05d60bbc1f181a701221744208802b08fa2e6c4d88f4f0572049c64f437d9f02078c2c087f5053e3d3c1be889519150ede01b804d18c62d4a026c04d16b10cc62df866d0cd50c9e40a8278853315f459d426f91f23d3c0a9cf53192607843768c94809b2d5402688e5169d01367738f0f006e2d5c7698db719ca32fc6df863b041221143298f81009a2d342ba85e9107e28ac55d87250a2a0f2c1418ca3100217141c5826f0ff22d4c5c688730cd22fcc7b08f4f08a2054c64d426f809a00dc5a6883f14563b4c672863b1b6e082465f88450ca636fc55d828319460e2c2f4872516ae14544008dcd169e) (ReplayFast.packedGroup 6 0x3aa47558c7518de17a441f83310fae10f404e416f81da00d40158c0d0ef61de44a180711e1e152c5a78b5b16b20b4c74a8db719ca32fc6df863b0412211455d8dcd006208bc3c786530506328c65888fd0cce09bc768808b07d63b9c3ba89210572141c5df83d90706211c2c1829f02dd09be74a8db719ca32fc6df863b0412211455d802b01da2d6c6e68b4f006200d4117878f0ca60a0c6518cb10a9623f43338b57181a1dec3bc894300e23c3c7c08edb16ee248415c826f1dce3bba17ac28716a50a665ad8b4f03c90a1e3bc877b10e62fca137cf610a9623e446f8f4f0d0e1bb42ff422f997e36fc6ea8d7f16da30740b8cd6d0afa2e52095cbf3111a1e4a038c5f713ee0c7201acb4f005603b4038842b006a2ab45ab8a4314822f1c5cf812b19ca18ec6db8209197e21143298dbf15760a0c651803516b600ac0768b4f00e210ac5568abf12862d5c5e38b9f1da20e2c4b581e916b2268c7b0854b1b9a37540188e951afe1b642be881f011e07944798d6d156e046427b85a51e9e3a0459d8a3d16da2e2c7448e9d024a3b9c143812713ee17d445086991516293420b412b96a6282c43e841717e5049e3ba8f811e1e2e1c4908ed11682110201ac07119ca18ec6db8209197e21143298dbf15760a0c6518dcd1baa2d3c0188f8116b600ac0768e951afe05c46b6857d0b4a2cec5b6878f19622d5c56f8a4314822adc5ac8f61109a152c7a7812712862d3c169809115be207c5918c6313ee17d42c881e317ae16a428284db006a02844c8855d120a188c53183eb0a0e0bcc13741279e1e0a64076883f19f620cc42082c7005601c40b88b5715be250c7a7854b1ec22d6455b8e951b6e339465f8dbf0c7608244228abb169e00c46e68dd51afe35b42d2857d16762db43c786530506328c6588f811e1e3b9c33281e30fe605dc2c884eb15ee23cc27a822f103e04ac2a28126845f2b7411742998dce2ac47738665053202445ac8b5b15f62d3c0f1894305a62adc215808b0a0e08f41c18847182228c423e8bc913620bec17a42999da231e43ba8c9b050f3dcc4008a4917f509be1b98350845f31dc47e877519363dcc4008c7d149228145c941f59e1e16f464d8ed1196505c65a78b5b03c9057e25f8c9a80e3339431d8db7041232fc42286531b7e2aec1418ca31b9a37545a780311f022d6c01580ed1d2a35fc038822f128607a45ab8adf0a9609bc6b68ab70afa207c36c809102be16947878b8716762bec768896b16da3b9c5ac838b18f219943ba82d3084a138c4d1892105720b0c47984f71ec204647408e891d3a2d1476d8eef11f2237c0b8868b0c4e2c940fa881f0afa35b46e68b4f1afe339440285e912b205dc67d8af715fa049c56e41f58dce2ad40848af913ae0e442b0884709222d945188915179207d417d8caa82132d3c271842512d61b6440f8ab703d212ec45088ed151608ec51881670332065c084853909960d4a08cca0b0232071a137cb5b169e0792117c02b16ae02440158b5715be250c2cd8af709d63d842cc80ed16b601c44638f0f169e2d64169822f16b62d3c0f2422f95f63b9c137808b047a0e0c1ce83a30742078c28388470b061fd414f847d136208bc610832f13f109be74a8db719ca32fc6df863b0412211455d8b4f006237346ea8d7f1ada16942be8b3b16da1e3c3298283194632c4015854b0cca03b440f8b19163e250c56f8f811da225ac63c81270eea248415c826f1dde3b6c63b8add19f6078c47988050662224c7a78c9a82bf17dc59186e680e303b43f9802b01da2d5c0af854b1dce339431d8db7041232fc42286531b7e2aec1418ca3169e2d6c0f48b5911ca3b441c5866509c6268c163807109ee2b7c4a1896b084a20fc67d8833108237346ea80311f023a546bf8a1915ee3d8414c8b531d02279451e87f10fc235b455b8b8b0afa05dc2d2877516762db47448e9d024a3b6c7778b9b0572049c56e8b250c4e0a1c46f81710d163c3c4fb87ef159e2a2c2288a7f1581049e28e812706c10a6657b8adf0c9a282c43e85b5072a1d4c20b8531131226343ff8a91121a1144578415f80562d5c56f80ed0b321fca0a3cc771db504265a781e30a5903b65ad802b01da04245ac81870ff22d4c505855708ae1fd2084c02b05322d5c076818715be250c5ac87f90fea2d4c2438a0b10fa046420b8551028e1d4a076c2991da2339431d8db7041232fc4228df9169636fc6bf8d6d0b4a15f461d8c791d2a00ac0848b4d102a33e43d88c771db637345a780310a5618fc3fe80ed1e1e248430e8ca307163e047a7854b0cce23e415c8f531926331c3458ee70c4d03b65a781e3021200ac5ab83b313d627740af8967058e03b20afc29900562d5c56f894b13ee0ecc4f389dd02be042407e88ed0bea2c7458b8ed119ca18ec6db8209197e21146fc8b4b1b7e35fc6b685a50afa30ec63c8e95169a205467c87b118ee3b6c6e68b4f006214ac31f87fd0c3a328c1c581a910021abc5ac8f610a962a943338b9b05720df436e86d70ea21fd419985a914de1fdc55e89f886fb279c552854b0d5e3e042fa8b1d162e252c56f8ed1042229fc1998a4305ba2b0c266416f9f023d3c29240ed85221a9436e80ec82bf057c0b78404821300ac5ab809112860a647688ce50c7636dc1048cbf108a37e45a58dbf1afe35b42d2857d1876)) (q (ReplayFast.packedGroup 6 0x6a45ac847f18121fd421581b3090606c453a82328c432d4c2ad8153067e2d74543881f06b61aa41e44615969a1b6440f85250aea013453e8a2b07920c24445890d057e1aa438488ae8b6b2d544a18adf06790f265a685e90aea21cc51583c90b8a16d2119c9b1046510b6154842c8acb3bbc5cd8a0d194d0f3e4178293079e1a92268c149162110d66118590879f1b7416389d90a2a2b8a19ac3831245054e5ad843509a22d5c5a98615150e054c4558ac511de156c4fe83cf0aca287c19f8b5d12aa0cd44178827105a0d5c35187a913b21b7414944d180562d3c3b7415382a610d45a78b5b00561dba0a9c33f086a2d5c5a780311bf236dc67286151ada099c6df8dcd1baa289c31d8209108a2d2c73f8e8913760df41ef8853189a02445aa8ed318be15145ad8f0f06d22d3440a84d11db6154449082b91dce1dbc6bf857d042a3e040a945ff9dde15142a888ff124229ac34386ed0bfd0dc63378371182d18565ad82068c2320a43d58a1f11560c245af840517c6223419281a50d4e14422f8c6131ba91736672863b10ce15040ef8b3e853328f47698e8918be0a6221acb5316ae1f645ad820680cb3dc45a4843500c9054e7a78b571dba1544777892102a623e4506855685333a7414c45bb8bea06922dac6c30da206922c1c763103617a4196877289b30ce40d244c7898e136430f45818fb22d5a2bbc55112410a8649882a116cd155e31f8aec8aa321443fe45459dce19a229ec5770b7114b61528a368a5713e4249c4f10925149639c86af0db222ba28fc739180514765a68a230e490cfe5ab851d067e2d6a28ec09116a9077e67281df147e136e1648d7e867f2d3c4728b58861f139c1b4830e841b0cfc106811489a32d3c0188dcd1b6e339467c8a3f0c2e2dfc1f2cdb707ca21b2266c2c107a10c6618c85308997078c5a744c985aa0fac1f144418bd6317221dcdb719ca35b41338dbf0afa30ea216c9b10876245220dc56b17710d86208836087cb15f432143b39b6e35b41338dbf04ea36dc2be8c3a872f31bc6404299853232246614395898a1dec264420f9e1e157c4ab866711fe1a04107438d8cde1cf4617437d8412194a107c689041e3b9c3ac43738db21b7421b4369882a0caa1b0c3e507c50d4e0f1808b108e2c3a199cb230c06288c50b8b97011d0c9e476831d8b7e108217ac84708590a666208669193633043c38774850f103c1ed426f87220e3c2b0426d87220e32025c1970332012a0acc5f102b105c66bf8170842b33945a68cf9064d077e67285a5006a1dc46b6416f969e0b0c0f1801f004223cc5d18b10806b3394615402b825600d40b78b4d169e00ac2f58b5b16b22d740f884e3084a17e41838b4d0aea0e441c7884708160a545fe821504fa09b41cb402b9d2a339431d8db7041232fc422812b1bf22d2c6df816f1b9a37545a78031144e1e3c30e8ca3196200ac2a58cf9169a20545738a5f1d163a7443688fd0cce2d5c01a8b5d03e23c3c5ad8b59088a3b447738f4f1db61dd447f8eef124223e47a98c9303c21bb40ef8f810a3d09b60b38252849b2d741838b0f07220e3c423416f825600d45ad8b4f05862d740f883d109aa319c5ac412b80562d5c048812b0db2207c5ab8ab700562d6401a8b5d169e07a45ad84250a5e111427185f909e225ac265830702de27dc50f83cd06d212ec56788ed151620ec2438a8514fe2eec2ae8909092a0d3417983730ea62dd44bb878882df339431d8db7041232fc42286531b7e2aec1418ca316b200d40158b5d16b62d3c0f484451da20e2c2a58dcd1baa00c4095857d1afe35b42d28b3b16da31e433384e31e9e3b9c7c08b57156e109429785f909e225ac74a8f0f1ec214f41268c770f3e200428e804d18f504ae5ac803516ba2d3c0f48b5b060e049e2428c52824b268c0b741099d2a2d2c51e85bb144e0992076cbaf186609b204ec96b035100d65ad809d0056250c0768035169a20fc2f48b4f16ae2b7c5158b59084a239436c896b14fa036424d86df179e2f2204ec0ed006a2d3441f85e90aea00ac04e8b530c9a250c2dc8a2b0ce219cc1ea85c516ae2b7c14380630d322c642cd8357132a2a44643409d9d2a36dc6728cbf1b7e18ec104884515762d3c0188dcd1baa00d45a6881519f22b9c5b6878f0ca60a0c6518cb101da20fc2f48575005635fc4a185b90a2a28ac338867307aa171404e8b590ff102766b6857d103e1b643648add18ee23f404e8b1f16321f041ab8ad908a62d5c34c897d0e721e6a04ec6d9103e17a441f83311286152c7c08e950436023c0388f0f16ae2b7c4008177050e3d841ab8e8108a61a644be8f4f0e7232841c48624806b00ac07680350ef61de404e8943158e09bc01a809d158e00ac4a18ce51b6e03b45ad8dcd169e00c411787790ef607ac74a812b1d023a2474e8b5909c6268c0848b4502dd04265ab80ed024a2d6c015809d16b22d3c1698ce51b6e37340188035045e32fc6df863b0412211455d8c0d0ef61de44a18071170e3b4463c854b155e3a543c786530506328c6588ee70fd6042457c8afb13ae0e447b0884716ca0a7c1548f4f0f76049a137c12b16a505be47984f6824b2d3c5ad81e4813b03b401a8b5705ea2d5c6728db701da2d6c6e68b4f006200d411781eb1d2a35fc5ac82871d023a2474e82991ada15f40b78b45024a) (ReplayFast.packedGroup 6 0x31c5ab8adf19ca18ec6db82091286152c6fc8f6116b204ac5ad8f810ff2125c6b68f4f077e099c6df88450c3a2d2c1648d7f0afa01dc2d28c57082a196c5758b4f0c86078c1618e8b07a20dcc35289bb189a13243ee8ed112d6020c62381191d0214a476d829880ef2d6409587f9018e0b246bf8b5b1e9e3e045a78031078a37e40638b5902561fe46b68ce5147e33e421d8b4d102a06c45ae8b5715be0b246bf857d07fa3a2c31d8db7041221145a589bb16b6187432d8c4d169e00c46e6824707ca31040f18497077e3d3c7c089430a9606fc2838ee700ee0ecc19f8593027210ac6048847036e029a03bcb5907d63d8416b832b1782083c0cc840f00ee1eea1e2cdf91ada339451f8cf908762d3440a857d07fa3a2c6db8dcd048e0f947688edb16ba06c44a18b5715be25ac31d8209108a2d2c4dd8c410c3a196c6268b59092e152c7b08a2b0aea0f142158a4114862d1c5f785010872290c5a68adf13ee03f405388ed082e294410844399e1e32a47b9879f1496304a1e2cdf91ada339451f8cf908762d3440a857d07fa3a2c31d8db7041221145a589bb1b9a091c1f28c410362152c7688edb16ee187432d8c4d0cce2d5c7b083c516ba2d5c56f89430b262d346b68ce5147e33e421d88150afa0ff4745863b1b6e08244228b4b1376373412383e51882187432d8c4d1dce0eca1e2cf0f078a3b9c77743b39b9a2d744a1854b1ec22bf45a685750afa2d5c0bb8db716ba27dc5ef80fd11ae3a0447482151dba054c53b843f10022f6460b42c996b606442658a14818f031c5ab421792f21772063c1b10a9637e47b08b590256339431d8b4f018e3c3c1648d6d04ce078c5d08a471696085c74a8ca316b63e043498d7f0fb215f42d28e81009218947448e9d07660b0c26a82d3161e2bec14b819905ae3b9c768866518be1dd41e28eef1db62d141bf8125174610b21d9cf4f059204ac5ac81b1042e1a4c3ec8e811ada33946bf85a504ce37e42be80490c762e845a58e951b9a1d5c5238ca30c4a3e040638f0f0a963d84773826a87333c3c76e8b77078a3b9c777426b9d1228f46fc826b1882199c3ba81b3078a09a42a142179bf22d740d8894319ca18ec1648d6d04ce2e845a58a470b662d3c41481e3018e3c3c572854b1ec2085c20a8f810d260cac7a785811afe2c3c5898ee70afa3b4474085a50dba26ac0248c5f10a61f743ba838b1002199464d4217859206c45ac8b5d169a0cb45ad8497042e10ac521864a842f06c42a5812b0abe37e4672863b16ba250c1648d6d04ce291c5d08b4b169a06ac7408853169e373440a8cf90c26375462c8e8913762ea45ac832d0d2615f46bf85270a5231043338b5b092e0efc7a78f8103c6031c7878ae51ec20c6c544864b041e3dc47b984ff0872117c10b82b7058a0fc41ed8ee7081e1dd427083c50fea3bbc0cc8edb05ae3b4210bc297042e095a1bacaa504450b265ac87f90255031e5ae81b1169e2d642fa837516ba250c19680a7018e0b221bacb4d05860b7c1b8c8b315490b7e5ae8ae110521acc4cb813503c60b7c375435394f2112a164cb5d132e0cb409a4223865a13620d8cb5b03622d540958b59044604ac0d8820d169d088e164802b037e0d4c5a7420d85862d541f5835303c60e0c14b8223044a2c0a0f9c56906e106fe17783348363339431d8cf9169a20540e788670ca63b4c6fc8f6116b22d740958ee71f021fe46b686130a822d2c14181b119ca18ec67c8b4d102a073c4338b5902561fe46b686130a82194c6fc8b4b050628fc76986931afe15f43208b4f1b9a196c293838b1d16311c5ab8b5d169a0cb45ac812b0ff23b9c76987d91d0214a476d83b31e1e17d434c85f5169a17ac5ae89550d662b842ba8829065a28ac2cc81eb0ece29a41cc885f132e27c45008afd15ee223420681bf0c560dd43e041bf86822a544c882c710722ff410681f306ae2a440df43b39f023d847a785fe836336dc5ab83b30cb60e2c0d88b5b032210dc1608b4e836335fc015857d0abe2d3c6e683fd1e9e00c47458247188e2d142a28edb0aa23bbc2ff827b1e1e110474082150c4e329c3b58f711ee61e7c0d88463195d1a364af868c8d272d6c5ae872b16ae2b842cc81eb0d1f1dbc5a7468d92aa08f2335c54f0e2915ee39d873f0af509a67b88f730f3e09a20e7c1cf197d19763ba83b7193623e47b88f730afa3bbc53c87571111192e3598bf11776201c406463f8c7e00aa21fcf711ee61e7c4008a79087d19062be80488c7f2d6c16446259d2a32e2310c7f9025510fe2aa843e8c2f1f0450e85d68c2b2d745918608876f248415c83b68b6b2d74570869906210ede7a783b689b7099c59f84db0b49165e6728b4d19f2205430b443596ba282c4a18adf10fa2f5c19f85ef1305104e2158c08825704ac0f18b4e867f2d7421a859685333b9c0a9412b82562d6a0a9c665194904ae0a9812b067e2d746318b52825704ac5ab41b38cd20a6464d854b0ee906c67a98c9303c21a247b08cbc82572d3c0d981b102550b7e2d3823381420b9416f412b81222d540a98b5303ca0b0c36c881f0ab62fdc41d812b0e822d64045819102ca12640e4805912761d2a0d9c1b301222d520d9c36903630cfc5ae815316a618545a78b53067e2d740a9881f0a4a2d342f4883f0a2a16d4543832b0c42104c2078449030e))))) (q (q (q (ReplayFast.packedGroup 6 0x2d3c30a85f505bd03f64c4898d121501265ab8b4d16ba00d45ac804900ef2b845a6881b0ec61acc03b812b0ff21acc5ad8b4d065a17a440d823d186a0cac1c18a2d108e1fd4243883f0a2a1b645458725100e2faa03bcb55128608fc035896b0db201342ba8a7d11da04fc407406b969e078c5ad874b02ca0b0451b84b116dd012601a8b5d0ec62c8c30a8582806b01ac01a863f006a339431d80fd1ada099c433865300d63a545ae80771bf23d845ac812b16ae3d3c5a782c30afa1f6474083df16b63e042e682d309aa136c5a58ca3009207ac4a082971b9a06646ea8c590c4a05bc0918f0f15f616f47688ee7188606cc7b88f7309fe117c48a416f969e00d45ad820d0255048e4f385f5154a265a024cdf919ca18ec07e8d6d04ce219c3298b570fb23a041ef806b0afa2d7403b8b4f16b617345a58ca3006a13545ac82d302563e041618f4f10523d840b7854b03c60dcc0ef83d1052e1f74154829f02462bec2de87bb1da23b9c1c58665009207d20b7cb4f16b600d4106812a82471acc4148ae10b660b9411f894313a6279c4ee89eb0bea2a9447889050246028404c86eb035204fc4c240fd96b21fe4095403596ae3d3c6fc8b4f006200d46e68ce5169a205467c8b590c4235b43098dd5144e03f46bf857d039e18ec5d08b4b00d60e045238ca30c4a01ac0158b5916ba01dc31087d91d020cb42a581e31d2a3d84095818b0bea1a642d986b310522d74196857515be274c58b89e713d617d4323869506ea19c43398751129a265c0b7831e83173e047878ee704d505be1ab84eb05ca059c5d686c881fb2d3c5ad81e30edd00d65ab8f4f169a205467c8ce502de29540e7806b1afe21bc55d8df90c76291c65180350afa01243128ed318f215146e6802b1f022d3c74a8f6116b204ac3fc8d6d0fb20e042938e8118ee3b6c2a8818b169a205467c8ce502de29540e7806b1afe21bc55d8df90c76291c65180350afa01243128ed318f215140958e95169e37345ac87f91ada149c63b8edb0aa209ec01587d91d0220a47c080771ec2274c07e843f19323b9c0a98b370ac9062e7878cc1076e09a42ab416f96b62d3c0f1876e80d701ac5ab415996aa16cc1138b0105f904e600c816e80d737e4672863b02562d745ac8b5b0ff235b41338ba11696291c5a7806b0afa0b0c24b81e3052206446bf85a50092196c0cc86dd0c160efc7a78f811ec2105414b86a509921f745aa8ed10a962b7c575838b12d62b3c25d808311da04640e1897110763a0451c8bef0aba317c213893b0cce027c77389050eea084c1308c9b037a127c253406b96b22d745a7812b16b601ac0ac81391da2152c3fc8f4f1f02062c6db8df919ca18ec6b6826717422d2c5238b4d102a33e451f86410cb60e2c2be8dcd169e078c3b78d7f0a4e3a2c623866700623c3c7b087d91d023b9c32e418b82b2152c5ae8b59169e2d3403581391da237e4672863b02562d6c3fc8d6d04ce2e845a58a47102a33e451f86410cb60e2c2be8dcd03c600c43b78d7f0a4e3a2c623866712862b7c4b58f0f1e9e3e042af8f61048e2d1476d8399195209e43cf8e81067a13b42ad873d083504e60958b5b092e0fac61a81bf108e293c60480c7047a2f0421583a1073a0e8c5ad87f5090211f414a81e302720a7c4d884dd1842062c2b889f882b301ac7878ce502562d645ad87f91ada099c51f8df9092e0efc7a78b551da60fac61a81bf1dce211c0d180c7178215f43208df919ca18ec0958b590ff235b41338ba11696291c32d838b16b61fd42408b4f052a2d3440a8cf91f0237347b08139099a0a7c6308d7f0f7619942938c9b1d162ce2035cb5d025601dc5ac8b5b0ff22d344e98b4f13ce0ce4143815901ba36dc6fc8ce50c7635b41338ba11696291c40a8cf9147e190432d8ed1071615f458e8b171e9e3e046e6855f03c600c43b78d7f0a4e3a2c6238247168a3b6c773854b169a17ac7b0806b02a5037656f85eb12aa16cc50d8829065a2a0406e88750d32069417d819b932e0b720accb5916ba01dc0958b5b037e3b9c143854b1bf2339431d87f91ada099c5d08b4b148e2d3440a8cf9147e2d3c320865b13ce0ce42be85eb14462c7458b89d31e9e3e046e6855f1ec2078c01881b10ede35fc2938e8b137631340ac83390bd62d742d9832d11e21a6433886730d2a066c1ba41599b6e091c5a289cb02a63b7413c8e81150e06342ad88731506069448c83cf02b1066e4cb82dd15a2066a143cb5916ba01dc0958b5b16aa06fc7738df919ca18ec3fc8d6d04ce2e845a58a47169a205467c8a3f169e190432d8ed3071615f42f58a23163a2c5c4e98f4f1f0237342af8f6103c600c4283876f1afe149c7458c47050e2d6c095850716b201dc24b83bf1dce0fac5a785eb13a61fe47a78f811ec21f6435988291d0216b4294843f1db6054c77d8efd180a31844db88ed02721b740cc86ff0e02132451c855d18490a1e6db8247168a3b6c2a88eef0362054c6538efb1dfa30146308279136e26f409c8e810dba2a1c2ad83cf038d06c65a68a77068202842df81ef05ea10fa09ccb5b0fea10dc23e8930818f0f9c143406b969a15d45158f711ee61e7c1a98b4d0aea28ac7b88f7311c201ac3cf8a9f14f213bc41c853118fa28144948616814f0f5c4514077818e01dc0158b5b09961a3a03bc1b116ba) (q (ReplayFast.packedGroup 6 0x218c41a88ed12e220ec53f85310c45009601a812b16b22d7400e8b2300ba2d6c1f583d9070e0e0c36c881f00922d5c5a78025006a2d7400e8b2300ba0da2012c02b02ca0b3c24c8bb5004a1b042de405d96ba2d544a1804916ae2b7c01a801d02562d6c6068b59169e207c36c805d1da20124672863b1b6e082460a837d006a2d5c5ae8b5515be250c03880591d02196451d8dbf1576214c1c58dcd1baa2adc5a780310a9600747c08b231e1e3d845b98f4f02e22db462f8667061e1e7c0af405d8056059416781e30e56017416d859a80e304ac5ac87f880b32d5455b881f0db2147c19e403d96ba2b5c57b8592803b00d401e8b4d0bd220fc28a8b5d003a2d544a18b5715be01c45208059009201c4215812b16b62d6424287ed09e600aa02cc81f0db20164595407196ba2d5c00e8b5515be00d44a1803d169a17a441f896b0b2601c45ac812b0ff101c640f86d914fa28ac39c83d510c620ec4c88622807b2d5c5ae801d16aa250c56f896b006a00f455b881f0db201c45208a43109a01640d283d30a0a16842c8899103521d4c526897080e30074768804919ca18ec6db820916ba2d5c5aa8adf006a250c60a837d007a28ec6df8abb05061b644b5881f02323a04429838b1b9a2adc5ad8b4f00622d64095858f0b2607ac3bc877b00e201ec7878b5b1f022d542a58b5d12863b440248b571b6e00d47b08ce5082a010c1178c5f0cce2bac7a78ee70106327203dc02b02ca0b3c16d805c80b32d544be854f0e720bec2e78752807b2d6409587f8803b2d6c00e402580b200f4508401d80922d3c012808b16b200d400e802b0db20b0440f816502562d5c02ec19109320efc389842712761c4402c803d978a00f2012cb5d006a2d3c024801d00561b64160881f16b205945ab812b169a17a441f8a2b0aea023c0c885b907aa20d40f580250ce60284127868d0d4213ac54484c115ae2b6c5b4840d152229fc1088a8b14b2313c0b485e680af29a445c4025804a2d3a01bc873028500960c08a02803b015c5ae803516ae00745a68b4f01162d6420a881f156e125c09581bf07d60da4305884704ee029c42e8a8b004a13ac2db877b0ef21fac32780370bea29a4520888d0c32302a012c60b06d204e45a782c303c6125c09584f5034e0b2c628830d05e211bc1b380251275007601a8057103e2d5c55b8b4f16b2125c09581bf16ba20fc047821b0ef600740458369108e2174545804d006e29a46038696803b04ac5a78b5d00ae00d410d88150092339431d8db70412305400e8cbf1b7e2aec1be82831b9a3754018817116da196c2be8b57156e35b46bf8f6119f2148c74589bb189a01741018a9f018e01245ab803500ae2adc02e8a9f0406339431d8db70412305400e8cbf1b7e2aec6e68dd5169e00c40b88b6d102a35b46bf857d19f2148c74589bb06fa0a0c32d8c4d02562d74773868d04360ccc7408529188201ec7b08f4f0135031e7a780c707922d72063ce810a523e0410740a7908e125c1df8b7a80bb0124672863b1b6e082460a801d197e36fc55d8dcd1baa2d3c018805702e22db440a8d6d1afe15f467c85231d1626ec1be82830cb631340958b5d1dce00d43468b59092e0fac5ab8f610032006c02e8b5d043620fc2f486d9103e2adc1998e810a523d3c620807b014e2a2c39c8a391076157425340a78a3a20045f0809a80bb0efc02e409b9f02054a02bc05716b101ee76d83951da5017602882d680af04ac3fc401d96ba00d45ab8b4f16b2059424b812b037e207c36c82c1003a015c5ac801d169e1b64160881f02ca04ac047819103d614b4363868d14122adc545805d144600a402681a880bb2d3c0b282d1092e06fc61a80c7085a017423e842900f5017616b80a700b9015e5a6841500be11ec045810d03921d040dd883b0aba284438884e512761342014c00504b21b6c0508320803b2d3c36c82c1103e059424b812b037e006400e8057032600a402b801d003600645a786d90582059416884970256023c0c881eb0d8e014450481c903ae072c216832f081e05842644029969a1054045810d00520724272809b12761d040b08475161501ae5ad84850d9a1fd2024c06b16ba048c5aa8ae50b66250c01a81350fe6200c58f8b1902562d643fc804910361d8c5ab86b312d608fc1728b4f0586078c48280a10ec205dc4fd869912fa15ec4cd417796aa250c2758af704ae059c11d816f96aa2524087406b96ba048c5aa8ae512862d6401a806a824700d409a8805100604ac5ad812316b2012440d8b5d0ec608f43468c350706211c3fa886116ae153c57086b302ee1a642d3874305ca05bc5a7417782562d6c0918b590ff230d401a823d0706211c3fa8487026a200c5ab80f90092206c430873f0e761acc5ae8ae10a9e0cac516868d100a2c7c58c876310ee29d44b284eb11da2d3c1f0850d020a16841618155122e306a09ac035026a17bc2f98c8516ad04d60958b590ff200d4024813502562d6c0918b590ff2012401a8afb16ba1d8c11e832b0d1a30d41c184190d62211c3fa8a3108fa12045ab86d90d66128c4258a43169e201c0d28743136205ba09acb550db22d5c5ae8035097a2bf45a78cad15ca16cc40d876316b21acc0bb81e305ca24140508761026a25f44a480be82df078c4cc4123806a2d645ab85f716ba1d8c59186e9058e) (ReplayFast.packedGroup 6 0x2b4c2bb8152839f214c2be8c6883971094183849704dd07264238294837b09ec0a9ca6b114a054a063ce950f1e031a0ddc169189106ce0b48a5e8357248456981aa83632c8c59541538286054c65b41ab9dde23e415c81a191be1a1c0948271051e064e0af8f4f0f31060674a8a3d0f4231e408888ff0d0204a4138828f028629ac0c08920832322d44598996825f1e04097418b924229ac0a1400b848a002a0c0c7750caa3bec77e83c71dde271c230417780663164597898682d331d4637827282cb1dd42a8854b02ed026e04d85511dde0ad20acc555071900a60148b54828f2d3451580d8818f3a54063810d174a1e82095ce95166a0602091c66f02ca0d3a06ec3a91da5036e5a6866d063902fe4738c5a80ef152c05f40759d2a051a012caf316ad00765ac801d16b610945a7802509c62e7a015cb570b922fc45dd8b84804b2d6400e8b5b084a2d3c0fe8075060a009424b826e804b2d5c5ad801d16b210940958b4f03fa01d41828391071e211c0128b4d145615d427185f909e20e4c4b589e50e9628c401580770bd2089414a407790521acc1ad855516862f24112829480eb2d5400e894300ee2d5c56f8b5916b610943a5802b12d6125c5f8818b17de2d3c0f484e3004a2d342ba80750bd627dc32488ed02de032c33785150aaa16341a082c711ea140c06d407599ca18ec0128b4d102a33e40e78867108a194c6e6818b1ada17c45a7807700622ebc14182751b6e01d45b6865b1da204ac5ac801d16b610943a5802b0abe15f46bf8523026a2e2c5aa8b570a961f7c7a780dd15a62ddc13d894315be25ac24b826f09e63d8478789211dce29ac777868711f21e640af812304e211947ba86830f3e1a2c53e86271bf20d1c740821481bb2d3c03b8031004a33e4672818b1ada15f46db8dcd169a205429185f104ea01d45b68b5516ae2b7c4a188e702d23a0402c8df880ef2d540128b4d16ae01dc2f589f70cd6037203bcce50c7600945a6881519f2073c43388450ca6062c5aa81ab1d0219646b6827516b600745ac84250afa31a44298ed11b9a2d3c095874b1afe0a0462f854b0fbe3b9c3ba8f0f12420ae41c08ae512863d840ac802500ee2d620accdf90a4e239c62d8eef11f2237c34381911052109424b826f17962fbc5f8815883233a547a7879902be048c13884651eea1a0c1348a5c831718845ac418192362e9405341779da62b4a0b7c8ed10d206a2097c92105721a04097816f04e105c6773811081db00cc076416f94d6050c61c416984921ec4745824682cb15540f9416389420b1422a400d801a23420b0caa7188a2f920afcf7b0c1d054e7bc863882873de430741359d1626ea097cf81191904a67c0868882473e043174119975219a2088c6630cd1043e1c58668821b2ea433240c78cc61992060cba90ccd02fe3318666814f15e44e5409b968a3b72041cb23072901f640f852480f70efc5ad407597aa2b9a038c0c10cf101b61418ca280cf2d2c30e8ca2804b2d3c00e802516b623945ac405d881a29fc07c404f95ae2bdc56a404b903e1f745458ace8093109427e4025969e007401281fd16b22d6c126802516b600745ac8425169e2d540fe852f025601243fc8b5715be18fc4b5849717de12240258bf113ee12ec47682110d5e2b3c3ee882f14c901265a7801d004a2d645ad81fd0586138c1368297044a187a01ac82913ee0562012c01d16b22d3c2718b55025600941008165059e07a403682bb04a22124050826316b6109424c889f0a6a14bc03a8891176a172403e847d05a613841f8841102520f644d683ba804f0b844268066804b00745a781e916ae2d6400e8b5b084a2d3c271802516aa00ac171852f006a1b642d9881b156e1acc38e896b004e2d54297896b0d662adc36c85b3103627dc2fa8791150212ec0ac804910ea23b453f8a850dbe1d7c4bb878d027e1cca013c027169e2d54297896b156e16cc40d8763009e283c088876316aa14bc36c816702c62e0c0d6875f10ea2ef44d582fb11da089c02e823a804f0b943c6888502ce058c0388403141e0f6417f8aeb145a01ec36c8b5b16aa28e45188a7f0dbe009c10b812f12ee2c2203dc0f9044e0d6c47682fb0c361f6c082816f133a21040d086e680e31b645aa85b3103617640ac810f14fe2a144bb823a80bb29fc4bb404f96aa16cc25280bf0c6d00d65ac801d16b6109409589e4804b2d5c0128415003a2d645a78b5503fa2bac01a404996aa19f42978ace806b2adc5aa8b5b0eda1094243867d0a5e2f24567402990ea2ef2012c01d13a22d6200ec12b006a2d7400e8b2300ba0fac672863b009236dc104802519f22d3440a81cf108a36fc2f4883f0a2a2d6c7c08f0f16322d5c7b08b59169e373455d8031005204ac5ac87f8805335b461a81e3047a1a341ed8383145a211c39287f51002121c5e48f4f035201c4160874b02ca24ec027802880e32d342f4883f0a2a03fc672863b041233e440a81cf108a0df41418dbf1baa165c5b6865b1dce15f46bf8071169a20fc2f4872519ca33e440a81cf1b7e37542cb8b6d0db215f428a8b5d1afe148c7458c470aea218c3648ed3106a19cc4e440718a461dd47458c9b13763134333405d96ae2d745aa894315be25ac0128b4d006a17a441f801d16322c7c02e812b16b21fe202ec81f0db228ac2ba804d14fa))) (q (q (ReplayFast.packedGroup 6 0x2d6c3a28b530fb22d5a111c44d0f9e2fe20e8c16316b607f41c2876d0e0e131c5d887ca838b20ac5d9419b808e20ea0cacb4f0dba0a9c14a417196b62d645ab8ae116aa06fc358847701b606640fc870682ab10ac0cc846b09920d6429d88a705e6011c3e6894e81b72d545ac8b5b037e125c03d8163181213cc0cc8847090211f416a84c90112103c1af8b67089a02c405683b0815315245a6832d01b6184201ecb5516b22d3c5ad803d070a2e7201ecb4f0d362d3c5ad8745007a1f645ab403d96a62d3c01e86dd054e0a5201ecee716b600f44f589dd162e2c7474081c516aa3a546fc82151afe2d3c3a28d6d041615f4613886f169633e410b878f1da631e45238ca30f4205c45a68b570d662b847a789e713c60fbc7b08eef03362d6c01e8e81169e2d342ba89e716b21d9c55e8195179a02a411181550689066e0e8842b062217d4414851117fe0b040de8efd0ba203fc4c682f30bda066a0e8ce951bf208546bf8b4f16b61d146b6820b0afa309c4378b4b19f2085c3c78a4719461e840b88b4d0aea2d5c3598ae11e9e3bbc2fa88290a222ffc06d85b505821a640de802b1dfa126c07e41c5842a37e45a7874519f2085c74a87a1169a3b4c5aa8ad31d523aac1bd837f125e0af428381c4832b2d5474a8df9042a35fc5a78b5b0e8a35b4105857d184e21bc5a58cf9042e1e3c7698c79148e328c3d08171169a2d5c01e8b1d162e27744f581eb157a1c1c773819503a22b4c7548eab06f60dfc49782bd0a0e07120e8cb5b16ae1acc5708f4f1ec22d6477781bd1df63bf44de85070efa0ef401541c5858e24c40e88862832b0b040bdc8290fb9053e5a6840b17fa11c201ecb4f0d3600f45a98441169900f65ac8b4f007a2d545ad8385173900f65a7869b007902be34282c712621b240e2403d969e2d6c5ab8955015e128c521860915c2164401e814f0dba0a9c14a414f969a1f1c50f8745029e05ec1968a6882f7085423882c70579053e5a687c715fa2bdc2438a1f12aa2d5c3598a91029e29a447b85c5159609f41dd81950e1e0b220a7c223169902be5ad803d090e2d3c5ab86b315c207ac3b38769015e1f2430182a7138102be3b3876914d22d3c5ad81eb0e0e00f423e8481090e287c3a28b570d662d541f78b59015e2c3c3d682d309aa0b0c36e819908d611a442382d50d0a1a7c17783610df2089c448835116ce0ddc26e815d08ba113a057c215169e1d9c3b48a69143e2d342ba80af169a1d9c3b48a69007a2d5c24d80a91482088a057cbe90ea21f1c23882c7057902a65ad81eb08fa12042438b5715c21bcc53a896505e602a4235897281532d6c5ac807b16aa2d3c3a28b4d0ece1da453481eb12aa1acc5f883ad03320b54264822316aa0fbc000888d108e022403f82ed076a028405480af077624c44de8685029d00f65ab8b5b169e1d143ec8b5b12aa2d6401e86b10b922d5c570859115fa2bdc2518a430c122d3c5aa87f50e8a1a6c24d89550d62085436e8a1f07de2d342ba87c70f460a94023817b14d206dc2c488470d3e0bbc448853b0576167441586f482f71acc02382b5169a15d424d8a1f11b61b544f68471111605ec4278a8505b50a9658a82ef054a211a01ecb590fea1b745ab8b55169e1d9c3b482df0f5a2d3401e857510e60ca201ecb4f042a2d643fa87670ed229a436e8a1f16ae2d3401e842b148217243e3849b08e20b1c15e403d842a2d342ba87670ed229a43fa86dd143e25545ab8b5510be00f457e815511b62fa43d189970f8e2bbc0238b1516fa0bcc542896485bf2d6c3fa8199108e24ec000869f0b92265c448849b16c105565a687670ed229a45ad87f503322d540cb82d50dba287c1f7849b0b9224ec042808900fe028416f80470f9a265c4a7888d02aa0bcc202853b076a26f43eb42df969a1d9c3b48a6916ae2c54179869704450b6e3598b4d008e1be439882b50dfa20ac110832685a306dc17b869902ce0ba445b86aa859f109421789d705d508ce5a78ae510321d8c59186b317a6143c2d581e304650b2e1638502844319dc11042c986261bfa10fc21f1019083651e87a104190b065a68a77063a2002106cee7123605940b8820c80132bf4549800885771acc1ad883b10c21b7c1d742b594fe1cfc37e42a991162262152c1b70b750a7e36e82a705290a6621584f316b10a4647681a9028208ea143c719034905b65ab86b315ca21ec2858a75111e1b7c0b6859c8503290c18d427990f6142c488888e84ef0f0c400820e84eb2d545728893169216c44d5897500820dbc1fa8bb684932904124405b80b6195a139cd6d189509b635988190db22d54579836b17de03e43ae826b98da23b2134c73d16d5085e6e68b4f042e3162117c22f16a900d65aa893f006909965138264842737341098b4e82bf057c7b087988427084c10b42678d5a26e212bca87064a0c242ac8b9084a3156439e875b0409093e5c78176847f08fc5ad424d969a28943714247950e091c0cd4249950e1a64123c7510aa627620cdc19b034908fe24b83ac840b1564102422f93e63152112caf313e621f43a4421b8d362d3210bcaa71afe35b42be8b8f165908565ad8953169d084e34d8cf8841f1dd4106c921040323fc0a941f59dde06f632a81bc83e727844f384a283d317d416f41df854a061c14e41bd973606f20ebc17111fe) (ReplayFast.packedGroup 6 0x1ac453a88051641013e10a8d7f16b22d4c3fc8d6d19f22e3c5a6802b107e2d6c5a78ee7007a2d7434687f5009e0cac53d8f0f0db22064243822716ae1acc3ae80ff10c2011c105857d184e3d3c23e84810c9e3a047b083ef075a102c24a88d302ce016c5ab804d1001016e02d8ed30f360e7c275835101562d3c4d88b7480b708546bf886f005607340e78b4d107e1b641aa820f1d2a08546bf886f0afa31a451e8b4d0aea2e2c7558c7101e5013e5ae89c316522d3201ecb5b0332065c42d8b59007a2d4c0158c6316b900f60158b5b050a06640cb82d516ba2d3c11e89c3169a1eb4423800116ae2d7459181e9169d00ae0158b5d117a00ac5ae8b5b0332065c5a781fd18ce2d62015cb4f00560a9c14a402b96b600ac0cb8199007a2d8c36e8b4f0e8a2d6402d8089010a295c0278b56810b2d6c0158197033200f45b18b550a963b447738df9169e1d146b6820b042a35fc2be8c27148e21bc5a58cf9042e196c1aa805b0dba0212044cb5b092e2d8c5aa8ae510d61d140fe812d05fe138c30f8bc317961c34128897f0f56099c3428553058e038445f815b094a16ac0c681a4810b2d545728b5b10d62c6c2a58ed11e1e0214490877518be39fc0fd835f16ae108c3598a8710fa10ac1288222810b2d54572886b16363d84787867b16ae2a1c12888011e9e054a02dcf6116b600ac0cb8199007a2d8c5aa854b10d63b4477382150dba3c3c6fc8d7f169e1d146b6820b0afa309c4378b4b148e2d4c74083010536214c67c8b571e9e0d5410b8c5f0eea24841008f711ee61e7c13a8a79038205ec0d4403d969e00f434d8b4c809f101c5aa8943150e21cc43e86f104a2177c2d5804e807b1b7401e8f6100b602146fc8b4f16b61d146b6820b042a35fc2be8c27148e21bc5a58ca31dce152c768835515ca250c58d802b1e1e084c5ab8f4f08461acc1328a8710e621f447f8c7904a22fe43ba88011242054c55f8ab90982074c3cd804f0f5629bc3ce8944810b2d6c0cb81990056216a02dcb5b032e0664015885b16a9013e1248246807b2d6c0cb819900563c3c5a98e8106020b5c7738df9169e2d6c3a28d6d041608546bf857d184e291c4378b4b19463b445aa854b06aa084c084877512420ae474a8f6116ae068413288f90f423bbc5698c6f18e62a7c7a7818080572d3c34d802a806b0b5442a402b807a00ac5a98b4d16ae180c54386b3031a087a015cb4d007a2d3c5ab86b3006a00ac301818d150e087a01ac2a7052900ae5ad802b03322d5c5a6803d169e00d41f98b5b16b2125c03d816303fa1094271876d0a720bfc383807f09020f8c207835f16ce02b42264035809e2d3c01e802b169a00d45ad819916b22d5c359829f07e6125c03d816315ca13240df81d105aa103c1af884703f202140448707015206fc42381b7033213241af83590d66125c572842b08d6055418f8933114e14ec0b3804100b502a62798bef089a12042708459015a02c42ca82f3077100d65ad8b570e8a0a7c1f9894b15ca00d423589f70bd620a44b585e30246242429088a0806b2d3c5ad803d0e8a2d64015829f15ca2fbc01a405b85e62a642f2402b969e00ac153829480572d3c34d8b5b0dba2d3c3a2802b16a62d3450f85eb015100ae5a7869b0055013e1b8894b13ce22d4140828680572d6c01e8b4f0e8a2d34015804f16ad00ae0158b56809f180c45589f30aea28941b88225050e095c0618a43048d00ae5a780af16b2036c5a781fd16b606640cb82ff09c6109448185f50dba1d1402d8b4d007a0dc414382e902ce00ac4f58317043a0b1c129827c80572d6c5a68371050e290c10a857502da1b741748167132e0b7406186b3144a0fcc4a58ae513b6013c57e80fd005627a44e785c90322071424d8a7f0f461c841ab82210a620bcc2eb892b0b9503f657e8167042a1b743598b4d0aea28945ad83f312962b945ac816d0056172424d82cd0f4603f40ca89d5038a05c20cac94b13da26940c840af854e0a52015cb5900fe1b742ba8ae516b6120423486f3088e113c448845f06f202bc01540db96b600f45a7874500b617d45ad8199042a1b743598b4d0aea28941f9894b15ca2d641b88287132e290c49982e905ba0a040f9827909d62bdc57e89eb162e036c213846b03f2064453f8221152a0b2c21041918d662594179834b008e0b6c38486fc81b7274c4f584eb042a1b745a68575144a2d6c5ac80db0b9211e416687a301fa05c637a8a9d08cd036e0b38b4d0aea289423486f3088e113c53888910442242c38f8a9480b72d6c5a78b5900b60e145ce407f96b611f424885c880b72d5c5a780db007a0dc45a78b5900b6279c4f58b5b0d662d345128ae50dba06640cb82d50bea0a1c4cb8a4305d20b7413c807f084e2d342ba869f11221f14202871f01dd01fe423807f014213b421040db854e0a5202dcb4d12960a041b885f5050d00f65a782a516b600f45ac849700f62d545a781d101b6016c5f340db969e036c5ad87450fb22d5a06dcb4f007a036c4f38955032205c206dc03d032a2d3c15a89eb05762d342ba8b5b16b22d5c5aa81bf092e01ec3a28199108e0b5426481f9036e01fc1ac87070142036c46c815508d60b1c17488a70d0a1c140cd42bb854e0a5215acb4f007a2d345aa8b5b12aa2d6424b807b02e207ac3b387690e0e25a40aa80da854b)) (q (ReplayFast.packedGroup 6 0x222c61f86cf028e2cf40988068804b2d6c0038b4f004e296c5a68b5913a200ac3fc8b5300522d544a181fd004a08542ba818705560a741638425146228ac5ab84fb00b500a60038b5b16b223945a74027969e001c5ac8b5b084a07f401586d9103200d45aa8025004e125c0e58c310eda09bc03d8487044e014c5a9825100b9009e0038b4f16b207f45ad803516aa009401588190db210940148307128e0e441c78847009e001c5ac8b5b169e07f40148307071e0e44423803516aa10944a38ee7004a08546b6802b10321b647b081cd0fea102c5188b571e9e218411380f9004e037c740842f16aa0bec2a58e951da235fc105857d184e21bc67c8b8f18d2073c51e8355007a3c3c032804d169901961c48801025d013e5a988b1009d01761178bcb12fd014e48089510601013e58d8b5516b6102c5188251048620942bf8a2d0ada1f8c4608bec807b2d342ba883f16aa1b6438b864511da21ec539402996b200d401e8b55005600a40038b4f16b6014c0038b5b16ae2d3c161802b009e19fa029ca7b07220e3c217404f87e62d3c16186d909c610940fe8199032e09fc29c85f505a204e44d182cf045100f601a8b59000e2d6c5a68a2b042a15d401589c3107e2d544a18763004a206436c842516ae00f43598a7b009e0e441c788470ac2102c522813d04d209aa014cb5300522d5a01acb4f16b62d64472800796b6001c5a78b59092e014c1558187179e109c01a8185061500d65ac80530ff2001c5ad8b5716a62d740328943005601745ad8497179e10ac5ae8ae5030e293c5ab8c3f0e6e250c229876308ee20143f987f916a600d42c5892480bb125c5e7842b030e1fd4572876308ee293c61f84530e6e20143f988c916ba2b942c5878b0f71014e0038089082a00ac5ac805316ba01944a18b5700e22d3c04482c3000e01945ac802b00ba0a6a038cb530afe108c03887970f2902265a6802b000e2d6402988190db22d74032894315ca1d8c5ab86b3015200ac0038b5900ca2d6c5ae8b4d138607ec5168b570d6620fc02988190db2250c57287630aea013c0558487011203e460488ed085629d2055cb5b16ba08545a689c303f60d642ba86d9107e1b24029894316ae009c51683f30d662064572876309e60a641a685cb0d6227ec02386f905e6201458f8b1915ee1c04447851906321b840bf8a5281532d4c458842310fa06340388a8706462fe452080690f921d4c221874c8113206436c8b5b090e11ac113826c80a700d4029406596b6001c5ac849700f600ac5ae876316aa00d40298187179e249c5b1832b06ca1f0a01acb5b092e01ec5ae876306d200d449381991811014e36c8b5d16b621ac24b807b0ec62d3441f89c316c60cac0cc8a2d1812293c5ab842b0d6203e45708a7508a6201458f8b190e7e1cec476835707c216fc60f835d0bc100f60298b52800f2d5c01e8b5d16b2014c003405b90fa21cc5728b4d107e15d451588430d9e016c30088ad0a9a11c439b842b0815016e34c89b30349014e5aa887d12862b9458d802b169e2d6c36c86b300a61fd401488c908561d4c20589a711da0fec35c402990321b645aa887d12862b9458d8029038d014e40c86d916aa21f458d8187038e00a64d38752804f1fe44588342800f2d5c0328b4f169a2ca47a7802b007a2d645a987f910321b645ad83f316ba001c5458b05090e011c044834a800f0854015803d16aa2d645a987f9169e01945a682c300ba3c3c7688ee70a963a046bf8d6d041615f46138e9510de073467d8b8f039e0d5447f827f05162d6c0cc83f307b62efc1ec86b318d228f416988190db23d845ae894315ca1d8c00388ff0056206436c8b550a962d744a18ed10fe61fc449b802716aa2d744a189370d662b943b185a3135616c45eb85dd149a201a013c38917161dd413b892100060fe40a9400780b626ac2d8800705ca1e340148573126a0414274888502ce0afc01340078d662d3c1618ee71ec22d642a58b5d12862b945ad89ab0b620b940298935127603c42748125110a2e2c0b387750e161cd449085c90e82054c24080070f75016e47f8f6116b22d6c1c48b8b0eea09dc49080030e7a27143ae815300b608ea044c63d0bc5017636c8b5d12861d8c5918a8f046632b457e860d0fde23544fa89ef00ba0c0a032c02b16b22d4c1f9803d16aa2d744e183db00ca040c5ab802b10322b943b18b4f0d662ca414589050b660b92032cb5916a61fe410a802b1afe35b4105857d184e21bc0e68e811dce00f45aa854b1da23a5467c8b8f039e31a41aa8a3d16ae28ac2ba802b107e2064773803d16aa152c5ae8ae50ec61acc0278f4f16b21fe43598b5d0056270c78788190db22d6c7b08ed116aa02245ac87f90d662d7410a802b13863c3c40c86d916aa2b943b180650e722c144078635027e1e32044c7f5090e089c3ae8389171609da032c285051623fc41f86d91ec22d647688b5516b60e245c5877504ee2484001854704d21d740a9805b82ce019436f404f8f4e07743c6403d809e00ac5ae8b59007a2d6c3fa8b4f0c9e0fbc049805b055606d45ed80eb18c60cac04280f50fa22f72042cb4d0cea146202dcb5710321eca027c03d169e013c5948b4e809f078c5ad8b59007a2d4c3fa84870ff200ac40c86d916ae1acc3ae82270c9e2d743468763169a20fc2ba804f0856) (ReplayFast.packedGroup 6 0xfbc01f40d594822cc2052c67501d501865aa83ef014900e61f78039055e024c5d5405396ba21cc4558a1f12b6014c48e860d0ef22f5a010c019003e008403040d1833a2d72057cb5515be25aa04ccb4f03c6096204bc1e3169d020e4aa8b5c80fb1b7436c829280e301c45ae838f002200545ae84b704b62d742394071803a2c8c0c3897b169d019e1538a3680930a9c18a402d96b601240168b4d0ad6033406480cb003a28ac0338197033205640388515061217ac1808b5280cf0074153802d117a176c627404980922d5a02dc4570fe90126016801d01b22d6421280990092016c5aa8b4f0cfa01f41c783930722211c518806714f901f60168b4d003a2d6404c804900b62d540f88b4f060e29f403e845116a6020c53d406796aa207c357873917921c0c61f863d0c6a129202dc385173a2d3a024cb5900920e145ce8b4e80932d642128b5500922be41c9896b0cfa2d3a024cb5510f600745ac842500b62fbc06880d3015e18d406a801d0c6a025c0338b5510f600b45a6800716b2109402d8bef01a6026440f85e903e20a9c024835b05f630f419786a9045a0b845bc40d596a60c242e040af96aa07c417d852b0951019e5aa887b003a2d64212805b17de07c431486330c5a02bc00e862d0c6618a45aa887b005a2d34003807116b2109402d8bef01a6026440f85e903e201241ad82fb065e1aa4254893f00cd02be2e081750952124c27c405b81a6026440f802d169a17a400e800700e22d6421280d903e215d451585190c5218cc316805b01a2034c00e8a8710f20c241fb88e31156260453d83930e4d016e5a9805b005a2d342f48425015e0e145ce8b4e815f00740f8802d16aa02bc53d828913c2161a02dc33913ca107402d814f0dbe065c0cc835b06020cbc354896d01aa05d40b58912815f2d545a683930f36162c2544099803a22f40cb819905fe2d6404c8b9d169d026604c80d3003a22f40cb819905fe2d6421281f116aa0a2457c8acf0a5e2d3a04cc01d0bf61ddc0168b4d00e203645158575079616fc47682f902dd01c6163883f062d019e5aa8b4d07260b8457c83d90ade039c2dc84f10c5213e2016c01d16b6019c5ab802d0121019e0168b5316ae2a1c0338b55015e26041798516805b019c1f983e3082210645168b7116ae07c415380d9169e1424217843118021c8c0168007169e1424217843103e230041448b710e46296c20482a708fa121c4d88b8116b207c409c8071120a0bac05081a70132000c0b789f7097500b65ac813900e20c1c17584d7034e025c074802d13ee12aa06cc6dd0db222f2033c38f0722019c4238b5a818336dc1228845169601646fc4071969e138c4d1406796522d3a014c51d08920f6a012c09d16d9003e0338ed3000e36dc5a780311b9a194415380290126065c0f6800f00260fbc4b4848b12a61ae45a68cf91afe2a9c1638a2b048a21143a78baf05062d647b0893b031e2b34197809d0db22db432d8a31081609a44ef8071103e1be401280ea80e3065c009800f127628c40f689690db22d342ba8a2b1e9e2d4c73f853f0ab6317c4cf8c0902963a5446e87e70f423c3c080880103ad019e0cb81ed12d201c4402806680e30a9c5a7848b169a065c0f689690372019c3fd88c500d1019e00382a703da2d740cb802901262d3c46189690916254c02786b9058e2d64009800f12762b3403386d9169a2894302824d1812102c0a78071116606c2033cf0f1b6e35fc1228cf9154e21140188dcd0e9e2ebc3288283013a2db432d86d91ec22d345158575058a3d3c0dc85850202171401b8b531d02141c47d840b04d220046048e95041900a60cb81ed005225a201ec84500cd00a607880f5032e03cc5a98e8103da004c0078b59127605247b08b5516ba06e415387f90bb611bc518853709363d3c36c8575027a14cc4188145065e00a4034803d16522d3a01ece950eaa19842ba86d9027a2d544e283c316ba2b7c768800719f202c451e8b8b018200f478781fb1dce28b40808276807b15d436c872f144a00f425980d881eb065c5ac84970d8103ce5ac80f501e2065c5aa8b5d16b215d407980f9169e063c1978a87066e2ac404740f996ba0a9c07881970bb62d5407c80f116aa21f4009800f16b224ec5ae8adf032e07b40dc8167030605141978a8710b200a45fc883d034a01a40a086b507da05e43a940f983721b6442c8547047620f439c879a81eb065c29b40f3832e06e43fd877b169e1f8c0c7832f150e00a436940f1969a065c5948b4e81db10ac1ee846e81c324ec11f40df83aa35fc2be824e81b706943e381da816336dc6228209154e21146bf8d6d0afa2e3c076402b9d2a39fc330802a815f2d541f78856815b024c15984d3046102a659a80a881571f945468b8a8153246c59380a6813b35fc139407996b62d4c56480790ddd022636c8d6d1afe2e3c67d89df156e013404e407b824e2d6a038c6e5121d01965a9888105de01aa02ec0bf164e2b4a029c9f300a5016e5a6883f08e1014e4aa889b0755013e1518ae8804f2554013403585f61d4a015c7a116a614fc1aa8b8d0eea06aa014cb5714821f52013c95f0ec900962f48084800f2d3c00381fd00562d6c10a8b59084a138c01382ab030e274452d87f9053a2d4c1638025088a17e45aa84f1169a28ac2ba8b5b081628c419d8b57111a)))) (q (q (q (ReplayFast.packedGroup 6 0xfbc0a58b5301160a9c09c80a30212135a047cb4d006e06240474109884e076206dc01d00f102ee04180bb003a01e205dcb57006e06240d98b4f09d62d6405d8b4d03c6268a05dcb57006e06240d98b4f09d628942ba81e30d7d015e773810d023202da01bc037169a2d3c08480e714d22d5c02b819300e21a545ad800116aa022c051c42f0039015e306810901ce29a445d403780ae2d5c08480e7006d015e0c480e70212015c0d58b54810b13840514057803a2d4c36c81890c0a039c0848b5716b629a45128057008e00ec06d81230176045a02bc01d0aea28945a98401012618145a780e702122d6c02b800101d602143d6842e817700745a78633001e02ec28c41bf837e317a0e2c01d03121a6a0dfc0371d0102ee000808b034500b601680ba815f00b4057400f805a003a02dc02d00b503b60768b5a829f00b40a7402b805a00aa013c02d004d06f6016820c801300b40048b5c837700b410041b9805a06f20a9c02d02a500de0168036836700b419f41b1805a10d20d5c02d098a2d720a6c02d0299052e016814a829300b40a44147805a051a074c02d01d105160168144828300b40a041a9805a231a09fc02d027d06860168bd6833b00b45e9419b805a16620cbc02d08a5018e0168062827b00b409e4131805a04c2068c02d01a104be016812e832b00b461b4193805a299a096c02d025901c60168070824f00b40934123805a048a08fc02d023d020e0168082832300b45548b5c821300b4084418f805a241a082c02d020904060168100831b00b4496418b805a166a07ec02d01f903ee01680fa81f300b407c40f7805a03da07ac02d01e903c601680f0831300b460740e7805a039a054c7a1147a3b9c054810e830b214c4cf810c82cb2d547688c5f02f1036606c8b54821f3b9c0b2407780ee043a05ccdb7169e373401880b880cf2d647b88f7314f21e7c19887b7112604e2012cd6d03aa36dc5a78dcd0062019c3a7802483072d341608a771045060640f883a82cb05941cb8774815b024c1bd837f18ea31bc056417791be1a1c0c98128815336dc0bb87a1015206cc08c404380862a9a0afcc9103c2057c09440a79b6e246c0dd80a681bb0374768417f87e600ec052417d83c6202c5ad417b819a08140e3882f102105e62a584be821b3b9c08641758a961f7a06cced101b1025e04b8b4c8233246c0b2410d821a04642a58c64821f3b4c773810e82e32d3c6e688cc82ab1f4c5c740b98e9e02e2039c09304be01cc408824a81732db42be8b3a815b10f405682ac816f23fc340818b025102d605b80b50171044e1538bdc8177044c2f780bb16b904a60aa802d025105b60f182a081c303845ad40db94d2036a027c1e3009d05ae2718aab16b903ae15380ea82b710ac0ad412b800e230a02ec05d00e902a6054812a82cf001c6db8209048a05f46bf40df9ada037a0aac15504e1058e51689dd07b5056e24d85c882b3211c4b44007800e00720abc00700390556147802c815f02bc5ae414f92862d72013c02716b900de01b8b5c829b250c5ae414b98c62d720a4c87316b9051e20b8b5c81d303a45ae4145912e2d720a0c4b116b904fe4358b5c827b06345ae413192862d72097c95b16b904b62b18b5c824f2bdc5ae412392c22d7208fcab116b9044e4ae8b5c82131dec5ae410592962d72080ca4316b903f658c8b5c81f72a845ae40f9963e2d7207bcc0d16b903d658e8b5c81e32c5c5ae40e78ef22d7206ccad301ab3b9c2a58b3281771dec2d0409780d226fc0d240958efe2734080407f89020ffa03ccb4f0bd601e203dcb55134e144a03ccb4d0bee1a6a038c3d316b901ae15381c880cb17dc2f5821a80b73b9c2a581f4807f007401f818712d2025a01fc01d00b60abc14682f316a601141f980f5005a2d7401f8b4d107e181454a86750c6603ac04a8a9b16ad016e0168b5d164600fc5a680f517bd014e24d8bce807f00740328b5d000e00fc032805309e22d3c5148b58807f2d541c2803f169d014e5ab801d00ca2d7402980a100f201c402d8a2f03ee1b3202dcb5900ca2d7403c8425179e124400e8053014203d44e9807100d630fc04a82af00b61fd4241807b023e048426f825b070a18d4348407b808e03ac31a856680d72d4c5ac807b03ee01aa03cc01d055e03d403c85f702ad01e65a983f30176047c0908b59003a01945ae8409084a01ec03f80d880cb2d5c07c807915be2d3c5ac801d187e2c8c07a805300ca1d4c4c8898f13160dc419f845301f61de41e9842b14d215cc36a8bce817700745a9828d008a039a05cc0bb0172044a03cc0d5096a0e441e6801d01f201e45ab84af09720e1400e8007055e014c56f8c3f095a03a454380f7045a220c51982ff035a1a6206acb5701aa2d645ce8b4e81ab007407c8b2301ea014c56f8c3f0ea6262c06a80fb0ef22b1c534860713ee27b206acadf0ea6262c4c789911646035450c8b590856290c4e88bcf09361ed40d280f701e103e65a78b5500ca2d6207ac95516ba00b2029c05317e903ce0f589a281e327dc25240e7848203aa029c02d16ba255400e8b23169e2d645ab806516aa30fc56f8753135a0b9c0298c2d01ce27dc04a40e796ba2c8c0298b5307e60abc4aa84d70bee05344fb85050fde2f4a032c01d0116318c03240d989be096a030c1890f8500fe1578b5500c2) (ReplayFast.packedGroup 6 0x1436c8ab7082a125c0a6818d08ea2f240b782fb0b5e2c4a02ec01d00022d3c5a6841502362d5c0a6805b156e01540d381c305f604b41ed405b969e2d345ad81e4808f2d3c000801d169a105402f810b01ca295a022c0ab004100de1158b4e804300540ba8179016d005e00e8b4f03c6056200ac0011e1d002600e8b4f03c60a9c003800510f201cc01081a6800300044f38044800300745a780371bf2001c6db82a7008a05f46bf8245038a33e44228b4b0c3a016c06f865b1ada2e3c2be8643026a00547408dcd11ce029c03b8f4f16b6000403581e3052e0b1c5ab8b4d144a03c403c8f6104fa0024050851a802b2d3c00e8037008a2d6c000806b036e078c1538297058e07140238b57169a15d40a48329027a2d5406d80a103dd000600e8b4f008a00dc0f182a7052e0b1c0be81c5008e2d5c5a68575144a000402e8063169e007400a800116b22d5c02d804700f63a040328b4f003a2a1c01b80e9008a078c1538297058e07145a68575144a218c1268c8307e60294194855b06921aa44ec8017040a0c9203dc01d169e016c7b08037000e01140e28b4d054e05f45ac8ee716b6078c14b82c71bf236dc6bf824519f221145a580df1ada2e3c2be8643026a373430e865b1e9e2d5c51280f101ea239c03c80a700ee043c0c1800904f6054c05682ef00f5018e5a98a870baa2464031824d190603bc3c186b7065101765a7801d00b63d8400a804516b600dc15381e301a2066400381c5169a05f45ac893b1dce0a5c1638df91b6e35fc1228cf9108a2d2c06f8d6d171e15f4321813516ae373430e865b1e9e289407880f505e601740408b4f003a01145ad803703c60a9c14b82c7038a2d342ba8a2501d221f44658b55059a10042e48349014a019443140819d02239c0538077021e09ec03c81830012054c056807b81362c9419a8e9480f327ac022405d803a2d3c023805b1ec200dc0038045038a2d34153817d1dce15d40f18297058e1b246fc8db71afe091467c88451696037c6b68b8f0afa190c09a8f4f16ae289430e80f101ea2d4c73f853f10fa21e447381851da6246c02e8eef00c6218c1268183038e06e40a8865e80c727ac022405b969e007401b81e316b60f02023cb4f003a00dc15381e30dba0a4a022cb5b16ae3d3c00e8b4f008e2d5401b8953000e1a6c67c81e3040e02c46fc8db7188a0824647821901be196c768804500f2018c0978e8118be05d408289ed13ea35fc6b68b8f054e0a5c1638f6100132d347688b55006e001c6db857d1bf2218c004864314ee02fc02d4063969e007401b869b14462d32023cb5b169e00740318e9500f63a0401b81e3143e1a6c4a98cf9000e36dc6fc8b53008e037c6e6809d154e02c42be8d7f1ada2e3c054875519461e847738a3d014e04441538297015a00c452f8b2501360ae41638f6116ae3d3c04081530032224c032872481032d3c00e806300f62d4c7408755006e078c50f869b12a6001c67c80470162328c74a8db71bf2037c3d08ee7147a37346bf8d6d171e029c088809d154e15f40548f4f04f62d5c0188a5f1ec20a9c14b80ad164a026c08c815280f72d3c00e8083006e1a6c5ef8b4c80c72d3c00e8083006e01140318b5307de1a6c5a6896f142d018e031801d169e00dc2008083008a1a6c5a6896f142d018e00e8b4f0abe3b9c6e68037000e024c0188db703c60a9c6fc8e810eaa2d6c34d8cf9188a3d3c4a98209154e30540b88b4b133e06141038969002601ec04e819906da10cc23e8a5f05aa0bbc08b887f11ce211c118891b010203741d28b4915a63bec7b0808e808f2d3c5cc801c808b020c5ad801d169e22cc01b869b169a01143e388b5034a2d342ba8147058e320a022cb4f003a00dc0f182a7008a0b1c14b4045969e00745ac80370d362d340228047026604dc4694047818622d40238b5500c62d5a023c01d169e00dc0f182a716b6011c1638296808f27a402288ab1832011a03dc01d169e0a9c00381e3098625a42838297033224c420780130991011e5a7801d16a600dc34d8b4d0126126c0f182a70aea09f454a824d014225a4009817f03de132414b86dd08da11a40ac836307f61a7c17788ed11222c1c29d4045969e007401b81e3054e30644558b5316b61a6c5a68b5716b215d403d809308020254022896913d2036c0cc845b190602840528a6903de011c354893b177618c41ad4045969e0074200803701261a6c5a682a7008902565a7801d006e078c15382c7052d01ee5a7801d16aa00dc34d88b516ae048c0c68b4d0aea30640f18147058e02544b489cf13d21b7403d8c830f0629a40998062828f2d3c00e803703c60a9c14b4123969e00dc5ad81e30edd011602280a500ca2a52056c01d169e0a9c00381e309860b1415b80ad09a623ea08ccb4f003a00dc0f182a7052e0b1c34d8a9f00ca20da08bcb4f003a10044328870821319844298169175d036e00e807911b102ee7b08921169206ea047ceef037101be7b08f4f02a5005e5ad849700de109c2e44013803a004c00b81ed02b101fe00e8b5b16aa0a9c03f403f893a0072008c01d0022005c42d4021803a024c1308af5004100de5a785f5006e2d5c0c480db011e2d540ce803716ae2d540d4818d020a2d6c4fb85a9007e051c2cf82d914a2293447686d9103e1bfa047c08f003a024c05d8b5b16b2)) (q (ReplayFast.packedGroup 6 0x5c00e80150006055c0098005169e2d5c0c68dcd0ca20fcc2be81e3100a254c0398a7b001e058c6bf8d6d1dce0654122820b0a9630545ac8f61184e1d3c5d7806d00523b441aa803100262d5c0398f4f006a2adc00e8001169e004c5ab895307e6058c53d81951ec2201400780291e9e00e42ba8b5903f6200c0f1818d01ee2ca41618afb0832040c0cc890504ba098c270815b08f2062c49d803d09d6027c57f403d901e013405787a48073000c00380170026055c0028ed11b9a19446bf8245182a15f40398d6d0416309c3a78baf00da1fcc402818d011202e43c78067008900d65a78003000e005c0098157003a00144028b57001e0fcc0b180291da2373432889531afe091460a857d00e635b41058c270e9e2ebc0368f610fe603e407e8cf9030600940214031969a33ec09c80250fca05e449082b902ee035402c8e810f422b4c63a8c6f1442049421e89ab09d22412014c001169e004c00e8a7b07e6024c61a801105aa028c01d8b4d00921462010cb8b00410066001888d11522f42009c01d169e001c6fc801316b6254c5cc807a80272d6c0008b4f003a00640f1801312d2066442d4019969e078c00c876f16b5006600e8157000a00540018007169e3d845aa854b1dce3b440f181670afa37e46bf8b5b17321a6c6b68cf9007a2e3c05883550fca05e449082b902ee035403a8642802f00c45a740079b6e055a002ce95000700745a7801500ba35fc0038db7048a3d3c773803516aa3b442a58b591ec200e4001801d00b62d5c01a8b55031a2d6c09f80050036006402c802916a6121c1f98886800737e434d861d108a33e45a580df0cb60d5447f8003003a00545aa800516ae2d4c74083f302ca207449080170f3e01ba001c01d16ae2d540c6813f10fa1d4c00e8b4f16aa2d5c6fc80071b6e01746bf8245108a2d2c30e869b19f2037c32d8ed1000a000c7a782fb0f3e01e40358044807300745ad849716ae2d540c6813f000a000c0c38c3f149e1d4c17d84130e6d00a65a7801d0db2001402a883f16ae2d540c6813f000617a4057804b02de24e40144035800200745ad800d00220014028805f16b224ec604401780020bcc0a7800516ae0634001803f006900262f4801d00c200e429e4005800200145aa8b5b0022017c004842b0f7d00260008015003a2d3c0028b5b009e39fc5aa81e3054e004402f829d015a01746bf80071b6e002c12283ef09ce33e40b088450cb200c400680171b9a1d3c5d78047004a06147698c5f00c62d5c004807d1dce3d3c03280c90382080c3ba80ba80cb156c5ab88ed0301011e000801d169e004402f83e907de2f0404982a702560ac423f816c800b00045a7801d16ae0634031887d000e078c1538b5b07d204c402383c1030e077c23f81e5000a20fc1628b59092e30243fa8a4f0856120c39b8197146626c411a8087146a03842c581ad0bfa20143fd81a0808f2d3c00e8b5b00c62d5c543806500ee078c153807d008e01e203dc69b19f2037a03ccb571da201746bf80071b6e002c73f82450afa35b41058c27108a1964098818d1e9e3d8406088530042317c5ab817100b237e2032c001003a2d3c5ab818d00c621f400381e3054e00443b28a9700ca017c197814504c20a74247889d047208dc21581fe80ef2d3c00e800116b62d5c0c6806310fa078c153800714f601cc03b8a8700222a5c02f832f01da123a03bcb4f003a000476880071b6e01746bf8245053633e40b0884502622d5c0c68063001600c40f182a70afa3d3c6b680c100fa04f45c782830066011c03b8001003a01746bf80071b6e002c1228b5b053633e4422828303f628b45a68f4f16ae20fc7b080250cb600840df80bd018a15d404b40779bf2289c32d806b1ec20112039c7f916b101ae00e8001169e001c0188db700ba35fc14d8cf902c215f46b68b8f006637e451381350c85011e5a7801d00c62d5c54381e316922a7c0e08261008d018e000801d000e3d3c5ab805d16a63a041f9875500c6295c67c8b5b009e01ac5ac8f611da21fe4058802510a6267c0228ab7153d013e0008b4f003a0fcc5e083e9054e2d5403f8093002204ac02f804f09c224f2035c001169e00745a983f317820fa41ec800703c60a9c049812b0a0e0e8401f84330559018e5ac806280cb2d3c00e800703c60a9c04983a10461018e02e8d7f00c633e40b08df9000e36dc6e68171169e00740008015000e078c4b48f4f1bf236dc02e8d7f048a21145a58e8116a61d542af818511fe00c45ad87f90026066404e82d714be0594473892101b2057a031c01d0d362d3a02fc001003a1d941c3884680bb00745a78b5b12a5016e5a78b5b03ca000420a832b000200745ab8b55031e063414d805916a5011e046817a800b2d3c5a680050585010e3f28020800b00045a68415000a0cac5aa4005800200745a78b4d16b60014021805b013e107c0728a56808700045a7801d169a10545ab814d02362d6c67d8c450086219c3298157108a011c05882831afe35b45c78f6100aa2d247a780b90cb60cac0c68ed100b20114740899e80b700745ac849701662e9c49d85c8805f193403881b0800b00745a78b4d16b22d5c5ad841505a605340c6805b00ba001400e802f01210016002893b0282079c045809f00b202d420f825516a6038c072812104c60212002c00116b2) (ReplayFast.packedGroup 5 0x5c0038b4f003a37346b681d50e9e2db44a9809c80432d3c00b800502ae00740038013145620fc3aa8d6d0416082460a854b1b9a254c0078d7f18521d3c5d78109147a009c7688031017200940aa8cf90272019c27b80208063000c00280151da228f477380c70f4223fc0b2804512421e7c0af883101b1009e0098a2b0bd200a200cc017169e00740038c45041207544228baf0afa254c3de8032801b004c01e85e90002004c00e8003002a005c003803116aa03f407c8ed3007200f401f8cf9008e2a9c2ba883f0d92311410488451ec200343298e7f0cb22d4c7738765002214fc5ac809307de0a9c2dc80a51b9a1d3c5d78019003a004c0ab80931df6197c1cd873b102e06bc01b401980562db404e805f036a1fd2006c013003a00f401c8575107e011c364803f00622d5407c80fd001a014c093802700910036009800d0032004c01e88591456011c01f883f0aea00e406780d30f061adc04b814916ad006601e8859145600fc41f85750612006404b8b57150e0404354803b019a222c43c81730b8e03ec0c8848c807729f4009400d8026000400e803116aa00345ac8039007a15d441f80470d9200fc07c80fd009e012c07d811f024e014c02680cb01a6014414887831276223c09d803b05e6170c2438b14809b007400a8005002e001c740803f19f231141048047154e21146e6874f175e28f43aa81091dce3d840188ed3009a0e240668b8b021a03fc3ba892116ae0ae440086810252050c7a78a6a80a728ac2df8677099d013e00e803116aa009a025c013009e3a047b08b59008e00fc67c803d107e15d401c80311da601240cb842b00a2012c009803f00a626d453e40538026013c0cb804d0006004c215803d145600e42ba883f008e1b2407c80fd05520c8402a89af0b8a014c36f8821081a1bec5ab80d7032501560018a2b0966222c08a404b822a222c476804b0e5d01460098047007a20fc2ba80390e72277c39680530dbe04ec108404f802600f4515803f008e00e42ba883f0d9203e407e8191009e222c08a819f135e20d45b4404f802600f42ba803f032201247408f6116b200e441f80470d9233e40188ed301f203f4476872f0096067c02785e90025013e3e085b8809b004c01f8a7c8097007400a8005002e001c3aa8ee7188a082455388451dfa04546e688eb0e9e3aac5d78109147a0d545c5877512420ae40bb88f91dde2b4c3d08b6d0ff20272024c013145616fc083899c808f00745a78952807f2d3c000803116aa022c00880a2807b2d3c000803116aa2d340458011014500e636c8012806b004c5158859027a025a018c03101222d5a018c001000e))) (q (q (ReplayFast.packedGroup 4 0x15d46e6874f175e2d64515883f00163d3c00787f90052009400880351d0100be0138013169e2d5c0048f6116b22d345158575031e00347a7819b03660404275806903c61afc010401f803a2d3c4a94015802a3d840e1801b003e0e2401c4011800600245ab8f610a9601b476880310ba60042015c00916ae004c0a4802e804f2d5c0c6800880230014001800900da010a004cb570002055c0098b4f003a00ec5a68575107e28ac67c8b5b16aa003c0088027004a2f6c004858505aa32d40d14027800e005c0028003002a3d3c01e803b004e2d4c7b0853f1cfe37343288d7f048a305467c81610e9e2ebc03682831dce3b4c0de8c6b0055009e01d8b4d16b62d54013403d803a2d3c5ad8952807700045a7801d16b62d54008808b085d00e65a48056804f0074007802680432d6c00986d9001a01cc0108149027a00dc41f885900d201c440f8812804301cc74080191d0201cc0104037803a00045a78013031a063c5a68b290332044c02c40198006001c00b8cfb006637343288d6d0416082460a801900da152c018800300260054002801d002e001c67d80330f422adc6b68019147a3734328820b041230540368b4d07e6024c01b8013169e007440f86d907e620c427b873917920b9c41d8487074e242201bc057153e047402080ea8067) (ReplayFast.packedGroup 3 0xb6006802a804300240108b568033002400c8b56802700b4009400b82ae02c2003c0070015000e001806c800b00143d0403b801202445ab4039800e091201ac0050f1d009e5a78009004e05aa00ecb4f0002044c00e4031804e066a017c1e5169d00a60c98b56804b05745a7401787e60072007c01300122d5c0078b53169a20fc2ba81490069003e67c800f006601ca007c003002e001c0028b570012007c6bf824519f22a9c4228b4d1b9a1d3c5d7800f02923a0451e8a2b031e22341bc800b00da3d845ac8f4f0f420054010400f802e001c0098b5702ae00740048b4d005e039c034801f1afe091467c8aa7108a)) (q (ReplayFast.packedGroup 2 0x3474080050076002c01a8f611afe001c01c884500063d3c0088019002a004c01481ad00390036006802a8013000400b8009006e2d5a00bcb59001a009c7b08001001e3d3c5a98e81006203cc00c4001801e3d3c0168b53002e2d647b0802100020b0c5a740018002006c011802502060262000c00107b5) (ReplayFast.packedGroup 0 0x16b6003c017800119f6007c00780090066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440008080000040a0002000000004000010084004000820000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440008080000040a0002000000004000010084004000820000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440008080000040a0002000000004000010084004000820000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 59, 74, 86, 91, 100, 122, 157, 173, 175, 182, 207, 215, 230, 234] 0x440008080000040a0002000000004000010084004000820000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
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
    exact (j12.mp hpred)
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
