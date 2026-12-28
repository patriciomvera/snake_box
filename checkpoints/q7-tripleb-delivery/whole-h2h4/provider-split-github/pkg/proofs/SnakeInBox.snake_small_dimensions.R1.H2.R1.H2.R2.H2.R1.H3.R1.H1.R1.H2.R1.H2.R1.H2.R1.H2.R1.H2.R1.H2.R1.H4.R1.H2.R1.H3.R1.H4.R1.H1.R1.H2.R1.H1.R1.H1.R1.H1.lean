import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21bc3382f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf61ac1d82b)) (.fork (leaf 0x10f1b3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635469893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10ea1b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1d636c658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10415f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc568a9) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13c848))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x11e80c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a232463889)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2d452825) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xba16c2a853)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x5602c)) (.fork (leaf 0x1622bc5382f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xb8d6a236)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1da39452865)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1da3ac568ab)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1c23646a899)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822c456891) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63ac718ab)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x120810)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1ac2782f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x10e1ed)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x20230440841)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x102a03) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ea1d439865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d22a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a472865)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2ec4f89b)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a899)) (.fork (leaf 0x19626c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c457891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x11f80e)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d236464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc53837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c63897)) (.fork (leaf 0x14624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x79072)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2844f88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xbdd742e6)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e234467891)) (.fork (leaf 0x1021e43a839) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1de3ac678cb)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x15a29416825)) (.fork (leaf 0x1762d4598a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1c22844f899) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x121892)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e324638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16629c51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a224446889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1622b44682d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d439855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x109147) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1101a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da39471865)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19623445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc56831) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437869) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1131a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc59897) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x20220430841) (leaf 0x12c828))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x6604c)) (.fork (leaf 0x17e2bc5582f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4b88f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xbbd702de)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43b875) (leaf 0x128820))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x112a23)) (.fork (leaf 0x15e2b45582b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x13683c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf616c1d81b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1822844f89d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xcad8e240)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1161ed)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a626c49883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xba16c2684b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba35462855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xb6d66234)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x102175) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239452865)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17e2dc578a7)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2744688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c457831) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xc758723e)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d639c728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc59897) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x15224444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x640a813024043084)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2844f81f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xbfd782ee)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13783e))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844e899) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xced96242)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1151c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c629451883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x14224446889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b635c69893)) (.fork (leaf 0xf61cc3583b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1161fb)) (.fork (leaf 0x1622b45588d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2744d895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb1d5c2b6)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023c4748b1)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619268))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e29c4b837) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13623445883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc56891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1101e9)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d232463889)) (.fork (leaf 0x108a0f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61cc2d853)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043c861) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5a034)) (.fork (leaf 0x1622bc4782f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xb9d6c236)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1722dc5a8b3)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646a899)) (.fork (leaf 0x11718d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e22c456891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c4e899) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xc9d8c240)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1121ed)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625c49883) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xda19426845)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021f43a83d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023e478881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2844e81d) (leaf 0x139842))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xb5d64234)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ea1d432855) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b22644a889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1da394568a5)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646b899)) (.fork (leaf 0x13a2444688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c457891) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1be27c4781f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xc658523e)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1d439853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x202384688a1)) (.fork (leaf 0x16e2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be35c698c7)) (.fork (leaf 0x18628c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11d88a)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b627c4d893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xde19c17827)) (.fork (leaf 0x1762d459833) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c22844f891) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xcdd94242)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a228448889) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba35469855)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1da2b44682d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2844e895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11a804)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622a453889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1722644b889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15623c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xc4581300)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b234464889)) (.fork (leaf 0x1021c437831) (leaf 0x12589a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c69897)) (.fork (leaf 0x14622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x6b056)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbcd722e2)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c234467891)) (.fork (leaf 0x1021e43b839) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d88b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ee39c6b8c7)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4888f) (leaf 0x130830))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2d459893) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x14227c4e821) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xcbd9031e)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 7 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae33c63847)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x124818))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea35462855)) (.fork (leaf 0x1021fc3785f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xb7d68236)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21dc39837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da394628a5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63bc758cb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc7d8830e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 6 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc53897) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17e27c4d897) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1ec3983b) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17627c4d81b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f636c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844e891) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x122814)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10f1c5)) (.fork (leaf 0xe21bc2782f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14e29451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1141b3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x110a1f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c63867)) (.fork (leaf 0x1422744d895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb155b2b4)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1d636c6588b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10915f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x11e23445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x102169) (leaf 0x11e88c)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b232463889)) (.fork (leaf 0x10116f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23bc678af)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043e841) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x5702e)) (.fork (leaf 0x1de2c45788f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xb956b236)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1cc33837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762bc568ab) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ca31452865)) (.fork (leaf 0x17627c4e89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1f63ac5d8ab)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235464859)) (.fork (leaf 0x11518d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822c456831) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x120890)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x10f1ed)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x12e25449883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba15426845)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a855)) (.fork (leaf 0x104a07) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xb5563234)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ea1d439855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17a2d4568a5)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xda1341680d)) (.fork (leaf 0x1822c457831) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x17e27c4781f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11f88e)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee1d439863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846c8d1)) (.fork (leaf 0x16a2744a815) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x18624c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x13b846))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11d80a)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e234467851)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62b45588b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x17627c4d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1f63ac6d8cb)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762d459893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1822844f891) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xcd593242)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae324638c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a89d)) (.fork (leaf 0x16228448889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf61cc1d833)) (.fork (leaf 0x17a2d4598a5) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12a824))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1da2b45288d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2744d81d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xb355f2bc)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d439865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1ee35c5b897)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x15222414809)) (.fork (leaf 0x1822c4578a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e25c4781f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d232462889)) (.fork (leaf 0x1021c437851) (leaf 0x12581a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1161a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744c895) (leaf 0x133836))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x12622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x6a054)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f897) (leaf 0x125643484))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbc5712e0)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e43b869) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1de39c678c7)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1422741081d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xcb58f240)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1a62cc49883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12b826))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11b806)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1de39c578a7)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646b899)) (.fork (leaf 0x13a2344580d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c4568a9) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xc758730c)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x114a27)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2cc53837) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee35c69897)) (.fork (leaf 0x19224444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x102151) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c54869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xc05792f0)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62ec578ab) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e27c4780f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762dc59893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744c821) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xcf597242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1181c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15629c51883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16224446889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722d4598a5) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc2d83b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1da2c45688d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c71867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x138840))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb255d2b8)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21d439865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d1a7) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d639c71863)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110619430))) (.fork (.fork (leaf 0x10c15f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15623445883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12222408809)) (.fork (leaf 0x1e22c4578ad) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xc357f23c)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a232462889)) (.fork (leaf 0x10a16f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1111a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x5b036)) (.fork (leaf 0x17e2bc558a7) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4d897) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xba56d236)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ea3946a8c5)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b23544c859)) (.fork (leaf 0x13e2444788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622b448831) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d638c5586b)) (.fork (leaf 0x14227c4e891) (leaf 0x133e604be))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xca58d240)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1131ed)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c237c6789f)) (.fork (leaf 0x16626c49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xa213c2684b)) (.fork (leaf 0x1722d452895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1021f42e83d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a2544681d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xb6565234)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de33c4784f)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x1722844c889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2444688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc48831) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc6d8623e)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1cc31833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2dc598a7) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be35c69897)) (.fork (leaf 0x13224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a473869)) (.fork (leaf 0x17e2844f81f) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xbf57723a)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2cc51833) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844e899) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xce595242)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x123896))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a22c448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16a2cc52895) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1422744a81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xb4561234)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be33c6588f)) (.fork (leaf 0xea1cc32855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722a453889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x17a2ec4e89b)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc54831) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xc4d82302)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0x1021c428831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1d239434865)) (.fork (leaf 0x1722dc53897) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18622c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc214426849) (leaf 0x72064)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17e2844f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xbd5732e4)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c234467851)) (.fork (leaf 0x1021e43a869) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b45588b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1be36c678cb)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4888f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xda19416825)) (.fork (leaf 0x16e2d459833) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1822844f899) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x121812)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19231c62889)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x124898))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23bc758af)) (.fork (leaf 0x16a2b452825) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x13a2644a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x87)) (.fork (leaf 0x1622bc5388f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xb8569236)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc39867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da39462865)) (.fork (leaf 0x13e2744d893) (leaf 0x114621440))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1622bc568ab)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2744680d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622b454831) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc8589310)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0x10115f) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2dc53837) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19226444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11620c05803)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xc157b2f4)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de3ac738e3)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224447889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844e891) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x122894)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10961338424843322f410c88c288d71b6c370842888d30a14309866d0c15119e55688191179116e0f28b0b03bd11664628b6d1185115e0b68aa288ab1d8437187dc88a720fc42c445186ca10d62318438886311945338aa688532334214442f86360c04216c2c905960932215c407114a10a64688270884b097c126407380e61c72211caa708c6020c0d6441f86b6294c20c441d94ae110220cc7fb134e25a2209c87910f6093a205caa7036a2bdc0d844079556228410f88a4880b114c38e440185820af412643fd84c20e021fdc2c7058a09321f8c2a5055609421f0cf391e910dfe1bf8da087bb0dfc6cf43d986fe36721e1c37f1b350f061bf8d9886230c4465a43bf862232ca1dec31119610eee1888cae87730c4465643498692329a1dbc34919490ed61a48ca287670d2465043b18692327a1a7c34f19110ebe1a78c86875b0d3c64243ab869e320a1cfc34f19010e660058c78872f0d5c613439586ae30921c8c35718450e3e1ab8c2087170ce4602434b86962fd21c3c34b17e50d361a68be686b30d345f2432197ae0d641908bc8870b0d645e24077953201da1c1c81b13290e06189830086ff36540008d9686fb05a4551437b80e201aa015caa904f200ac140437995421a5c59c869486eb2ff45ff83738a662a921b8c54715590d3e63e828518fd0d2664d8c9d01f32a8c07c8643154d0d1e6458af119190cae65b8cb9063f04ac551431199520a7465542f598d631a45758c408183030462a400b8016319462a82fb00160d441ab8c6505ea305c6138c3900160d5c19c8c6505ea319c6268c4f188230d4612837118290bee6158ae718590bd662a8c0d15b6303a005c37306220d5c614835118360d3c605834b17f60d2417d831f06560d1c17a800b1e8e3d145c5400b80162e6217ac2f5174d0d1e1a38bb086570cac5df431f863e2f3a17dc2fb17bd0d261a48bec86230d5c1a8833906960d3461e8c3f185a309c60b8c19181e301c5fa8be706ea0c841888bc717922f0c5db80e717690dd65eb85bb17a50dce1ab8351067231446298c4106de30e46138c1906e330145fe8ad917fd0dbe6208c2b15c230b21acc359176609cc5da435986222eda1abcc1d0522307a1a8c339069e302219cc35106ae0ce4190831117b22f6c5e98bc717922f0c5db80e517690d5e1a68be886a30d2c5fb434f869e0d341a48bea869f0d2c5fc434d97c2000c5f1434b97de09d45f8434985f60ce45ee42fb863e0bec5e6431f86560c7c5de432b868e0cac5d74347868e0d247a28f4317110d260058b96868f0bd45d2433985f60c845e542fb863e0bec5dd431f86560c7c5d6432b86560ce47a18f41170d0ce60058b9486570bd45d1432185f60c445dc42fb863e0bec5d5431f863e0c847a08f3f17090c860058b92863f0bd45d0431185f62ea4188831f1e7a3cec5c0431f80162e3a188c2f517390bee17d83111e7e3cf45c1431180162e4217dcb9f05eb2a745cd400b95322e32004c009166e002a179c009166a002a168c0091666002a167c0091662002a14fc009164e002a003c0091622002a002c005159a001a14ec0051596001a148c0051592001a001c005158e001a000c001158a000a142c0011586000a13ac0011582000a139c001157e000a138ca9f15362ae2128ca9d15322ada127ca9b153e2ad2126ca99153a2aca125c00b152a0022124ca910015091e536800a848b290c005423f947e002a11dc933001508d64188006845320bc0034225905a001a110c82b000d087e4148006843b209c003421b904a001a10cc823000d085e4108006842b1fac00142138fc6000a108c7e10005083e3ef800284071f5c00541f18faa002a0e9c65d000d072632d8006838f196400341c58cae001a0dec655000d06e632880068357193c00341a98c9a001a0d3c64b000d069630480028327181c00141918c06000a0c7c55b000d06362ac80068317155c00341898aaa001a0c0c553000d059e2a7800682cb1534003415f8a96001a0aec51b0005054e28b8002828f145400141338a1e001a098c50d000d04be2858006823f1424003410b8a0e001a084c505000d041e2818006820b1404003410389fe001a080c4fd000d03fe267800281fb133400140fb8992000a074c4c70005039e262800281cb130c00140df800e130400240db800e12fc00240d5800e12f400240d3800e12ec00240d1800e12e400240cf800e12dc00240cd800612d400040cb800612c400040c9800612bc00040c7800612b400040c5800612ac00040c38012129400540bf893e002205ec49d001102ee24d8008817311b4004408f88d60022046c4690011022e2168008811310ac0044087869e0022042c34d001101f61a5800880f70934002407584960012034c2210001019e10e800080cb085c004406384220022030c1090009017e080800480bb03fc002405b81aa000202cc0d10001015e066800080ab023c002404b811a0012023c08b0009011604480048087019c000404180c60002017c05f000900ae02e80048053016c002402780ae0012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x199650089f688a3114455846638b3a2d0c2d1466183ba2bf40f04441954a1c945a28722887b2ac42208b250879110e5588443161610f210cc2191559197e2208ab0887310e4558465d88862ac232dc74f154d19663a58aa68caf1c8455246558e3e2a92329c74d154d19463a48aa68c9f1a6455042d785ae2aaa326c0010fe10b3e1678a4685a30b445374499800a20ca179c2f309311576148855c8c97229c5554647918a2ab2322c8bf1559190e4638aac8c83228c555463f81f22a7c32242238002088a31dc8a51555144600185108c730a1406b42d985b22aaa16dc2db15550b7e16f8aaa85bb0b74555463584ea01aa13cc279155118ce139802c82df05bc551427784ee2aa2129c00504a505ae0b58aa282af055c550415182a22a820a6c14d154105560aa8aa08c170a1430541af835e2a9a0d8c1b1154d06ce0d98aa685030a04554427f84fe2aa213dc27b155118b63478aa08c571a5c55046298d222a82302c2f3151d12864618aac88b322f4556400980122a4a21dc71d15490eb621d8ab087231164556434d84ea147217dc009094100f601e8aa881330eb404c8c7318d217b463540998c0a0e4462a82fb072231543028099069a311c617838f0b7a0dd41c383590bc60e145e08ad117850bee6208c4505f60d3204ccc2b013230b2313ce4f09e639420a7c14f1541189605580a70499188e3cc85310b3d187e37384288c132a8c076817702e50d7e1af824c8bc7178c5ea4391872231722e2c5c51e19181e2e28f0a8c0b0e4462f437586ea30022dec5bd1821180e0bf8aa28c03380c1568e048bff34fc3ae8d408bfb393c4698e5080eb2aa413c807504f517ee00282508bf335ec1028d788bef35346a78d3f1a8234d45868d2c8beb1d1c553427d84fa2aa22f9caa905022b3c13e45f1940a27e22f7c0ad090e079a0b8c1711545169e1828b1905fd160e46788cb1579134e43e8435886a2ac21ccc30d065a0c221cac41102260f5a1c5c66d0ce6093a102c2050f9a2a9a1b7c1ed03b90d5e0f681dd06a3068c0d0824c866b0ccc19a834f8a8a175a174c2e911a62aaa1a4c6810d06093a1a3c27309a50ce6552872516ae1c82188c6150e39030655386370eae1d2a005c3470bde0c441a4834b19320d3c1ca838b00160ce41a8835718f231a463d8c2b06de03046168c6b0b062ffa060cc05183203046168c6b0b4e303a060cc27182a309461d8c4d018231821c5c38b186a0e6417a8c48872b0e6417a8395189a318c0058c7a8bdf0cac661434799ae33542f78cc5068e331a2f7c34b192a0edc1df83af865633021a5c3af0bde0e44631834b072a313a2f7cc770722317462a8c7518d62bb463443918696312c624836f069b0c84618434b86420e2c61b4321872217bc2f8834b069a178c19045f186ea300a2f7c5bd1825178e5e884fb17a517566c380071b11173e6e080051b8517365548dcf04ca3742259ce7d096639fa2e3caa90b8e3b7c5068ee08b8f2a8476f83f91dc1171678485191e0d170e79482f31e550e5e79880091e650e561c58c3b072e16f41a88c1687170e542e183750715170e2de8c148b832ab46d9881d1b6906b60d68aa68b7f187438e45bd981a0dc460745b998d231ac30085fb04e116de6ff8e111c26380c7028df9163e37c20b6c4d90b3505a6551816900be05b22d9c271052209422d7c5190885164e000825d0b2516b64388abc8b33216443184ef0b2a09c44348abc8b2b219c2c44593845a088a2c8c52b0e4d162e3918aa489d30c7418984e90b3d162643682708b0b28144fb456f845208744b4455b8ac21364269455981f20dc43a281ac8aaf157c2b0824e856b0ad45544555907220fc1804553954a06ac0d3871e8aa325ac5b3896c8a9f227c555454d8e362a922a5c2b7056209422a4caa907f200aa2a3caa900720adc13d41b5836a2a9a21fc43f156114ce3498aa08a370c6c554451994aa2a92282c5db0a0a145e2f382708a2b02b419983028a270f6c1f18aba8a1f206c463450d86360c742d0450b906e20f4127409b8136027c126450986da0dac1264507955622945b388a68a0b176c0af85d68a07228455545018bfa17fc55e44ff935226944d189a704e217dc2fc8abc89fb3b0c4d58ec487eb0fd455444f9840e043c22d44f79a7e070c6a044f391be236413844f195e605ba276c8c1155913a62968aaa89cb33cc68444e3967a1782270c8c71692230226dc8a9155512be1aa84ae89a3231c5a588c4899f206412744cd954605cc57a8456899716a42dd859c89933bcc1678ef4898f2c1c0ee44c583fe11fa261caad123a1162260c30316420bfa25fce271c750a7e744829f1d1512de78984b6897b0d9421c44bb9646110225cc751154d12a61ad843a893712a424d899a893f127c78e44b7893e3c6a25ac9a513462af2259c92b155912c62b2859c895f113c22144a989522a82256c5850b1a177224dc49b154112ae2af851c895307240e2868e894f18641384473901e23120c4c18908e51296551841108ad128e46d8abc893f3c5c1688f18893b2c94183449b834e06a434744978bae2d342ec44958ce227e223fc19903b505ce0b98aa288fb062c0de827088ef166c5a68598831b06341384473843e09c20ddcd3f03763502215c42b155511c621e8ab088df096c12a824c88db2a8c07b840906f9) (ReplayFast.packedGroup 6 0x81c3e1c12903b51b1e02886c68487090c11147c181460c6c180826304ba0d423dfcaad101e190c112886288ff080423f47bb862e0c023dcc629021618aa3dac38b13e51ec675587a39d763b2a3c3c81b10c50ba617482508f071ad42d6849f0cfa0ebc25b83be89f307b427c47778eb209c23b9c7590ab91db6136826906a11da61828b1d06011d8e68f8d348ea314a41a6474f955a15142508219031a17723a6c7590a7a194a3a5c001049d1d26556842904e2203c32147479682168239cc52506991cd64b381c512dd1cce0ed8afb03c11cb62f2853b0bb91cae2a0834c8e53179c23e47258a621e942cd41eb83d607dc0f0464b955609c4214852f0c95060621d81810b151c8e439886f15791c862f2852b0b3d1c7e1f38aa10c3a28344b646d78dae2a9a38dc09d0142093211cc7fd04722aaa388c903121212d22c4c5890ece1dac38845898ec61dac3b687670b122af2388c87104e11c3e20888588e1b27fc4fd47098ff21472383c96d0da20424097862c8e0b2aa41f3803b04f106be0d78af30361196e31b865a8e07066436a46ff94a62a9237bc7f510121932337c66f0cd6093a372c27b162a09fa371c52d0bca167a370c61b04e11b6e4b6822112cd1b6630d86548daf14e43ac84b989722d7432946d5814619e2369c19501ad1b464d386cf935209c2278caa309e2115a366c671140a27f2365c261014204b21afc7f70a390d761ae835e83fb07f41058aba8d9308ac11146c7806202840888632895f12bc55846c58f2206643de8aa68d8710e4360c19f033a093235fc22f04451af6116824d01ba0d8c0ce86bb81e218e235cc36906ce09320a6c14d15f2053a35bc17702f60942344caa9046e0fcc13c467f86c619ee22784448cf307fc0f6810f03cd17c633885f0825b00cc09686328cef15cc1a64675902a19321e1ce991cea0f0a336ce531cc50f061e08e448cd338bc72246679c5e3902324ce091c3d18866f08df48bab37846fd45cd8baa17322fccd451ab1178e6a28d5e8b9f0ee469845c79a3634c22e1cd1b1a6d0ec61d88d08809f013c67245c1999633922d9c04f19bd124e6658cde87830f0433c8e3087830ecc33b8e2087670e1c2fc8e0a870f0e1c2e78df6870f124c1c383b3078236aa249c5c11bc50e1e24983870cea35c2249c4910cda356a248c4550cd2351a22ac3b90cce34ca1dcc3b90c4234721dcc3b10bc6342a1d8c37b077233d21bdc04f07623382195c27500260fec1bd404f873e0cac666402d801e0034139804f08de00b219ec5230679001e3cf800708a90ade15b886b10ea0ac42d94345950619221a1c34506850d0624983408577124415d432186421a221bac32118b20dd42e38c70873f0c841cf85c318b5171633d85c48993132433f46b58cf619fa359cec11da11ac67608ece8d5f3afc76746ad9d3e3ac2355ce9f1d5d1aa673683dc8d4f392c72f46a59c9a3972351ce4b1cb91a867138e3c8d3f38a471d469d9c02385234dce011c2d1a661de8dec86ff35941bf46979ace0dfa34acd3d1aa11a4e69e8d528d233444693468f9a2634a2005c00b1a011a2e0058cfe8d1331641cf43218d120c846194689985e311a1cbcf21072d0efe78f8396876f3c8479243af9e3e3c9204cc09919d10e1604c8ce6801702640058cea86970e1466740998d120ebc1df83b701320d2c64b4689870a334a343c38519a10e5e7918396893f3c5424f45c59e0a171233fcf030b89181e78086068cfb3bfc30344c99dba132233dcedb099116f676c85bc8b5b3b5c2de44b39daa16b21eece7b07b90f6673c83d8853f39dc14f84b31d050a7e14f8e8e8cf3387433bce070bf337cc2e7c5c11bbd0ef66d883bc877736bc1dd43b59b5a0ed22e6cda9076517061e085cd0b9e369c2e08db68b9f173c6e245cd8b9a374a1bfcd7706fd0eae6ba83aa871f35cc1c745d59ade0e1a1e0c675078217546b685f91af917562ea8d8a8ceb355c336cd430cd334bc333cd190c43341c2f1ccf1077333741d8c32b19910e7e63783748657171c19583b90762323c636839e86570cac65d45c798ae170e6178c4286b32f0c1ac43e197820d621cbc3e1072e170c7974397872e3cda1f0c3e10b8e170c79645c7872e3cd2264c4c91de2171c77344c989923bea2dec5bd1dde171c77245bd89923be22d6c5ad1dda171c77145ad89923bda1eec3dd09663a1a1eec29f1d250f661ec84b31d090f6614f8e9087870f0c2598e8087870a7c74643bd877a0f0c2e08dbe8787173c6e643bd8b9a376a1ddc3bb077a17046de43bd8b9e372a1ddc5cd1bb10ed61da83bb0b8236ea1ddc5cf1b910ed62e68dd687670ecc1da85c11b710ed62e78dc6876717346ea437f86fe0ecc2fc8d84876717546c943ab87ba0eac2fc8d82875717546c8438f87b20e3c2fc8d80871f17546c7438787860e1c2fc8d7e870f17546c64385870a0ef404c8c9307690e161958cbe86eb0dd41dd83b3075632421bac32b19790d661c785bd06ea0e1c1ac83850bc5156e3108aa48a47249c556450f8eaa1d643ad87570b32204413884ef10ba16542d644658716142c12784f50ab50496232850e81af0a1409280f101ad14760008835102e1fc2274c2750a461472048c72d0e562652041c31b09d101ae13a8091010601aa280c2730ab513fe4d189a50a0213fa255c2750955))) (q (ReplayFast.packedGroup 6 0x20644c749b99562121c21f49b794a218123f7c1990fdd25ce065824e8cff0d841b1824c8cf719ec33f836104992146552897308751ea655287a90c3a25cc42849b589aa0d1a49fc529127d26ce199830a905f02bc31a40cb8196031c375882e93270294054824c8d0f1a1c355403181260444018498d931a264c55d49b186f60ec4272817f19b10bae1758aad0bfa2aaa4d6c907155526ae72a889b91a6399414f41af835e2a9a44cc59f1672168230fcced19de1f9c30f48978df61be4127485d9132226c4b341c9839209c2175ce4f05d63942359cea11d4e3af435986b5093e217425b867d112e16b24cbca4d0c09264e70182b51c0926463fa864c931f1fdc326498d9c0a380c1598aa88cdb380c58f8e04878719b41e14887910e2ab24c5c841069124be5518129125d262634089f0930f247c4c2c90711fd114e40d845292f72a840ab8ad302a925e637685430e7115ae2b585250dda24fa4bbc117023609324bac61d140a259a4b9cb650a9909961328aa892cb01ec1284951954e34ac2ff89499a6a35223d8c8cb0f61251e48c8aac9047208c555494589ee06ec55d4943954e20ac3ee874e9283220c442824e927f22142a1834c927b0b14120c22b04aa09022fbcd4f0bee34ac69a493b83c62b740ed409b849a026c31949399a7e22ec6a04937954207b40a84935955209f4589827a926739a475d83d91263232c755492f88220df2495c95908750b6e58982da924f14b413840e1954a03740708aa10f2e10ea490c91908b108e611c8aa8921f2aac16f8ad705b1240607881ac91f71ef42fa48f58f322a92479c7990a62166a476c96916aa25ba475c8190c9923a6060827091cf08241be472b89060ff2377cdf11c1e377431045758aea1caa0cdc6ef03362a9a28bc5e50a2d23962ed8b470bbd238e554823105012386550861d140a18a2254cab1089e12a246ec5670b3d236e5548277163609fa430c06500c6115a3c1caab09b619021f0ceeb1d7a1acc44b878286970f8466d8aa31542331c0bf834b19c633da354ceeb0f05171677585c48d0f218435443c39d2e21841e144b39dd612ca14fc861053d17361f0868689231f242e643b58f920ed21acc3e106b212446af43bb8f920eea34cc7c90d310e161f0838491b30f841a5404f86b20f84027409987c202621c3c3e10f920d641c345cf87c20d642e7445587c20d6422a43b386b20f843e483b31c3d16ce1ac83e10b65235e1ac83e1092235621d8c3e106b20ec21bdc3e106b20dea1cfc3e106b20e7a17ac3e106b20bd21dcc3e106b20ee469b469180161a42347c00b0d1d0f061f087c906b20f0235aceeb0d69132677584c88b7b3bac2de45ad9dd616b2356ce970d591aae74b86aa87b321841ec43dd90c239bc1ee48d39d2e3a6a465ce971d39231e2b4856d049d231607a86388053053c01481549187048c093824c918303dc0d941e583c62ba40f248bf8bee345468f48bd93fe280c55e48bb8ed61d9c13848b9954a1ba445bc759067122d613886d11022266a327caa103da04740a745339542193c5aa8532916305ac57f8172915b380c15b8e049047241c41148a995520aac01b827e914f0974131824c914b14f427645ed98d617b463448a39856159c61648a18252227e0ff81e2913b2ab4468815f0941225e27e8eca912b2a8426c87a50c51211e76188471d8922461ac83e10762336a439c2a705522aea438c91911fd1f8e3f18aac89af139c26b834690df00ec1f981588ca319445b285f48ddf1bbc55248578f2e2a92345c7f712cd002e1f0868b10de33644368857001521be1c2800a90db05fc66243e19916156c646435990da0d6426f83e090db2a8455483e1007e0d623e4c7c91551218673983271ce12176793839690af0d2c04c453f8aea14fc1a6485183e61f4c21d484d81461eea424c11b0061211e4e089bf04e120fe094812b13e513e604a84f8906710244fd47ff8ffe2672418c317061515e62ba8579049d085e11282170c8920be127863d08d11d363a68aa6905b2a84127838b0c261ee2018c0310c65039e07380e50bad20ae2ee81030bad20a61b9853105b9209e5a0859c904b17a42f58abc8ffb2aac3fe88238a62140a26dcb4309b5201e112821d0c811b664038b410db1208613884ef0a09207e2f285390bb9202620483d6895714fc25546d9954a1d5c36c4807954a1d5c30d858a8e8f206c4d0456f89de13d4138824f0c2a15ba2ddc245133d132e2d485bb0e8e132a402c7ad0f4a077c0878aa0837b10ec0de865684830904111480384562aa2193c803064e2aa2401c90f1555200601a8632892f151424b47ff843626523fcc44708891fc62a287528fdf118c222406d810201b23e1c1ff0f85059e22c87bf0c86059c13847ed8a8a11623f5c7f30c990dd6676818719dd0c8666d849285eb0c8417a83748fa707b43e98aa48fd337946fc47e799da1b7c677417f99da05fc677412f825e14ca3f2caad085213841c888130a7609c2270c4e115591f8e468853b09411f867538eb68fbf345c68f47dd8ca606ac2fa47db84da09a41264195832a065c12647d990ba2da442f47d78c86059c22c47d59a7e1d9c6a0460d8c1a182a3e7c7550f9d196e55387570cb51f4e30e8aa08fa307142c547cf8eb62af23e6ce471cb101b603686348f93368c11c8da48f8f) (q (ReplayFast.packedGroup 6 0x22ce55883cd153a20f45528a990a621e6440d8a53087618544ac8963118e142c4cf87831166149a590c40915451dde3ab8776805b00d40164b1f8a621e6455485630a2e168c3118b1d95962c6e19382789627037431c4b11806a02aa587caad124a1c3c2778b07085217241c841c5960a15340e281a71521263e41b8817131d21c64838a7b0ae221c2586ca7b0ae21e42583c563124a1cb44104b058356074c4cd4b0188262ab21d9caa906361c121c3cadd15d6228c1c3864915de0eca36ac1950da92bfe2ad896895fb352c68b85c6826b04d40b84afb95ba228c2d984e510da0ec257bc5c70bc7178c1c74af5962e09da579ca05152903ae07580d90c712bc655483f304ed2bbe3368df095db2ab47878a631e212bae70c8aeb1c322ab443e8e1a95d72aac1618e1a8d1f2b74687868e8bef34ec2fb47d183a61f423aec75d03822a9a23ec7170c46166c084847c95cf04545514ae3859a134c21c8431133d2b8621d847d0cad2b7e06e86ba95bb340c0cd8d04917f2a9c6968d39117d2b6e558844f057e0eb256cc0a306360c02254cab109060afc2544a9b95622a6c21c430786360c1a01cc039055624d241dc9311d7520d641a883b049d2b5e06d80d30da12b465658278959f269c4b74acd8bf21242565c4df007e2a82564c03f0b352b1e4d388ec958b34fc0df8d40840308040568732958708a442d4a678916299a560c123024e10b255fc333012e0c0a183c333012e0c1a426c48710992ae655684ed16f2191255bc24f1282193255ac2cd05fd2ace193830886f7228c62a85ed06f50e7e451839e8fc7348469a87e2955f247c4324a9f91a637f254ec44f06b612a4584865c95372ca421f4a998de21bcc127439f8bda0e7a54bc54511912a564fc8b7313ed1dc63d68771138d2a4e1848ae9060d182e340860a9523266c5b6899c94370c3c50d4a8f9c06152c7024a8d871e35246ae4a8b80c20942544c05903592a1e14b829304f922ae48388aa950b1754508429589f60a5442c404b85ae012c16f48ab8a6222aa1c7ca3b071d124651d8490875728ec1d5469794761a5a1bfca3b06fd0e1e51d8386876728ec1d949878aca261a541c61b0a2d29065208aa895030c94555405f86ba0f7c1eb405d80be01740aa40b391fa02cc1804a7f95520afc18985548c6707fc0ed40ab815601343194a6f955a10c41c147b1889211340be42f3889a0bca021c48514cd0106020804303591a7e6f28dff0b6e1a6c712869f1c6e1a8c72386871cb21abc4e987b10d5128ae49e8a2a8c9f2a8401d864e94db158c3cc87908fbf35342fb85ff0fbd29ae45d8aa494d32ab45308543145d299e4508add0f85295e67686e719dd1346556880f119a134252ace0310ea38123f1cd4b1a2a171a0e4c7b9039218aa1f4c3e915511d263f187488387070c0d94927924e2aaa526c00504e1291e55684290c8614f41c84927924e10aa50ecaab119a2872522c12b098913a629b84e894870f144fc4a4187f228145504a3f954607fc094846c947b285c59c86e2947735ac3d68d688133026466d8ce29473120c3ddc2bf0f7528de4d48aab0da214b42154a35902a13d412746f58a8a20aa25ec6e90dea2a9c5588463057e120c25e4a3395421e5c4704577845a09e22b9c5730aee093a0bec17d02f22aea293c527069928c655e875b1496195a517caad08b22dd432248f991f209941804a2d93f62d844f84a2b891604a40f34a2995520c4c11b802a944f0d4433f8638944b331c2e08aa119ee33e40bf8cd90925131e26381de944718ec510c31d1551286612b8a188ca708140ff86528a672a8426e8532894723542514a1f8c3218aa40ec81d155928763fd87828c872ab421482711026190a299c1050a651406064850094370c6455d4a1986260c2250bc52d0bca168224bc925092d285602b893c94270a7428b450187161402508ce0d0c021bba4e3c1dd15c6078a3daca050f691a5652482d08d271a543498d3f1a8234e46968b0d1a55270e24285090871232e42189f28f93294c55246ad98aa228c17a46ab896a2af4524896887bb0f7435643b587ba1aaa1c7c38f07690e161c28cfa8133026467e46ad91961ab21dec8cb1d590a7e14f8e531ccd0eee1dd87c9077a37ba4c8c3bb1bd5234e1dd8de8853f0a7c46943d99cd60f6249ec0af138d1eb63d68aa4916303444e147d3901a26420f9c1ed03e61f4c31446d98db22a92402c79910091f0658587c09093158c3d985e90bb50fd61ef83f307ea2a8433889f88e07121c381471f87be1c7a33bc6f30a5219da096c26702590cae006832a819703340654031809a00c2403c367127915d644285748a6b22c45514521813e212226dc6ed0a4214d41a64225843a2aac11284db100d19ae37886130cd6182a372c6e515510d7e43f835e941f122428c843e93db066c18f878503b501de1b980768b8317342e049e7840a1ef422d493f8dda24fa328c651154d0fbe4218841049d0fae1f783eb157527960448aba93c72ac428483ac93c302c418049df956212141d649dd8a12088a4edc613087513462688aac93a739a41ec49d1824e273e0288632939b0fdc17949cb820216824e4c2071545271e058824c938b137c13c44818662120418449c38da2186c4b449c19542136447049bf8c2a182a4decaa703fe03c40da49bb90f2) (ReplayFast.packedGroup 6 0x1f3c4348270811f2ab449280898a8a29845174063879a088404483d103ba1eb41778aa50a620f141e583cf15c6294c21d808f03de1ccc03180bf15522b6c06e83cb079a08840448aa50a620f440ee87ad078a0f3c3998063017e241c51d40dd95da0a0419389630a06153c5ba8aac811308841e883cd011207a40f181f91545022620680b10ace0bbc1e583c5079e0f441e680dd03de02242078aa281131eb455285310d8a022455481610ab605044378a1b04f1058655285310d8a02241d98aa91562023c5298a1b15d62aec0de8279059a00fc556866315ba249428b84d1154d0376110840d01622ac41e583c5079e0f441e681e3017e058406e842d075a2c74223844b1645058611083d1079a078c05f840d01620f2c1e7856715522ac41e2808f154a137c50d82810712112c575842d0c7205845514389879a0f141e58ab107a20e244ef865f155a2cbc1c6842d086218e407c899c881b08841e683d1081a07a40f181f91545125e33e84b6881b241c2b38aa9156208841e583c5079e0f441e682f905e20eb421c8281088e112c05d8089081a2a9441c8abb0a620acc48f8a3b10c61eb4551881d03c6056c111849701ba24f2177cab104420f2c1e283cf07a20f340cd82ef01ba2a942988ae3164e2ab40cd890705de2a9406e891d15522ac41e583c5079e0f341d982f9127a0bc421c8223050209e4218881d051200fc41c8a2f09962162593c93d05920eb421c8447089602ec58e8b23164e07a40f24b2783f22a8a591caa915d6286c1404b1d87fe2a8a575c08916392b8e2ad873303ba02fc03187ad028207bc43789e584f209f404389e490df2a942cc8aa710a2294a177c2ef1559137e2988aa90116022414086c5064e1eb424bc86f02aa056426f872485df0f341e283cb0336023c1108aa50a622aa41e783d105de0ecc59183c507960f3455282ef0a62066c55483cf0ace02c424b87ad03de07a4362808915d6166457182ed143602ec21c4aeb87960f141e783cd154e1bac3768aeb0a16206c59489bb049d2c8e39981dd017e018c3d681ef15da09f4140803f064e11da576c08915d92c7650d8abb010a0c22047cab1088e0e24047865e95db286c55d808506052bae1ca8aa295c7022455883cb079e0f441e6859915ba2aec2078aa295bb0214184842d15be2a8a47ec81b10b5103620688728b332ac4223845d0cbd125e1e583cd04422a940cd83d103c6125c0ff8aa2892f0814056819b154e1bac376849709ea2a8c1278161000218e449e42ef879a0f141e58221154a066c1e783d115ba241c2988aa915620ecc47e82ef120e2aa429882f104f200fc392859b0f5a078c0aa815b15450bbe39981dd017e018c3d6859905de166a56ec907079a0f141e58221154a14c40cd83cf07a22b7443b89070ace247441c88fe95bb1ccc0ee80bf00c61eb451dc3b315522ac42b284770b320bbe565808904f20bbc50d8447075926c655483b30b3628ac565831304f11a7e5758aed0d3d228e56e88a313611ace57686b287c32bb41f0489195ba228c44846a995da1aa2324caeb0c910d664518add06b11a8657586a0897f2bac25f404f9146013a2e7c8a315ba173a22ac8a315ba11522d9c8a30b65235e4518add11ad0ec64518add07610bd645182f489cb2b7427243b995ba228c1dc469195ba1a42005cadd0016344469443c195d62b744518a3b0781127e576849e896f2bb425b4ac995d6388a4f5cadd1a1d24ae56e8d0c90e32bac712475b95961a340a7422184420ffc551475595522c8c14046c585020c9c2cccaa907662b2413e433f907221c215dcaa90f32188c58e8662852b138c2ee4221852a2ab41108aa710f22c9c55287990a621ba419c875b0eaa1d643ab887b06920f3c1d986e90f320f141e78563124a2c7c3de880f0f2227ac53b8a730b310ae631e899484430f341e58ab1052a0b343df8519154a14c43cc8b31087606f4556892b153a21dc5ba83cf0766088457283270a9e258a110c5310f320f141e78b1f154600142b18aad10ee0b341e283cf079a103c1108327050200ac184808510d60ae419e82bb067d0886407892510f221ec1a48b7507960f342a7821d04421e1c57189eb0d892cc6556892b052a2a9443c8a99107a206c594c92509ea2162495c3cf07960f141e6839515450a5614a8aa7155a2a943cc85310dd224ac2048aa292572a94529892b16112c9e1e583c5079e0f341ca8aa29613298440d899e8f7f2ac432e8b09075910f65318a2e852b10f455687bf10362ac455483cf078a0f44593819d085a00d413c827d05da20044928294964f2ac459383cf07960f141e88b28965b06f42154b299552249442c8aa309f62b7c216803510020bb413c4b27879e0f2c1e283cd072a2a8a4c7c40715c11efe5528799155a10f440d8aa50a6221c41e68ab1153a0f3c1d983cb078a1efc4c7843d154a2a64556881b16422a8a3dfc7bf15520a84149856306122c8c13e47bf8f7e2c2432e8519037a2c9a3dfcaa50a620eb428c81bd155a2a6c53187be95cb0c045728308964f249458f822510c52c8e1938ac88f7f2ab449287bf163d2c8627a89250e1d28ae203847c92b30ccc05682fe91670a24140443d955a2a8c4c783c507962c841e783d1081e22cc55882c9155207fc0cc8adf085a28ac01a81e904f2286c223845d0879)))) (q (q (ReplayFast.packedGroup 6 0x27f231fc9250a8a177224dc4dd0bce198a228c80d0fd50f1658d845081072ab4492874880c7018c55080830f4a2a921c4c52302a5020e041808f154d020e041819915610d16408886b10b5051e2148390825f204c2704083811e2a9c5518aa500c62a841e283cf155a206c0418327138a0a0447084110e522a942988ab100c62a841e283cf13de2764338849b0086132c1c4886b0a2d020e3948aa3155a206c5538aa50a622ac40318aa107960f141e783cd140a1874529854d0876071404182cd057e10ac26e812f0b3619c45334083954218745028aad10362ac421c8a6f086206944cf863f134e0d143808083155a19c433986fd082624940a3408391c207244e28aa90316020a0a3c14708b11ca62048aa28e17145c33146fb955a234445242d38df60b4a2d2ca59157904be55084dd025e1692362c205127519d630e88508ac302b423f40b794a61fec05b88aa898f2d74590447d955200fc4f2445196422082188c1090b3d0576197830f0605018e0478062810b10a432340639562114455682cd02ba021403183d1079a2a9c263815d155a02145a7867508fa1f2455285310621131e2638aa50f5a14c4529855f0ac210ec30a850b016a093a33ac15d169e15a4042850b154a1786298850d94a60c4223ec56d08fa231a228c08f02ba02140318aa3079a0f2c55387bf0a322ac41e884c50ad22d3c5568aa50a6210ec30a845088fb104c05a4451918e142c4dd415d9562018c1e883cd02ba11440478aa688a3131455142ff864e241c1804235920e166a0aec0851562018c1e283cf079a08d415f82cd155a0cfc552815d0a62294c3cc8339143a10ec1d989b105760c9c5708103060604c4291881b10b5037628580dc85a7150c293423580c608d41e583c5079e0f441e68aa310120b4c17f8aac85a70b4c5588199154d0bfe530833f0706206c17f863d0a4629a4517850b0a7a1e1c42c810708310b4e169808f154d0b4e1e583cd075a10e428c8063010a2ac41e78451155a206c19f84310602267c19389a7154a14c43cc833908760ecc23e4235879e0f3415082ff067e2ab20aec063078a0f3c1e68aa50a62294c3cc86c5067210ec145815d13620c9c181415f8a7a1b420aec79914a614c41e783c5120e26c2042c0851545054e1938907060503763fb8674816b1fdc33a40859562018c1e883cd154a02d404282cd02a608d2042c0b5154a0f141e583cf07a20f340cd8063075a10e404680850de215b45808152810b103c1ff81dd01ba07bc042415382a61bc42858ae3118d02d61e883cd1562018c05a8235079e2a9415f82cd07662aa420883c507960f441e68809155a206c5298a1d0a62066c37486f10de61e6415d8aa70a1607140af8b0f0a9a2c442ad80d7085902d61e283cb079e0f441e6880903362ac403183ad0872023416980b502ba2ab2169c3c5079e0f441e6840f07fe066c03181dd01ba07bc0424235898a023c553415f8e16062c13840b583360eb4556833f016a0b4c180415d82ba0b341e283cb079e0f441e68809067e206c51d843105fe0c044ca852d0a460694517850b0826057c3878aa901ca143205ac81b067e066c55882ff06020eb421c8523064e146421887f9028e28ba031c23500c60f141e783d1079a2ac416482bf059a2ab45528a53143a02d43d6879901620d4455188a10bc102d65528a530a62159c19c843b0e52156c30e80b5099517860478aa68aa71d741284235811e018c55185531562066455340b7846a25ba05ac0b70169154e1e283cb079e0f441e6880915622a9452985310ace10e42f083c507960f3c1e883cd10122a9452985310ace29bc55685530862206c4cf89a70146145c26587ad0f3222822f0caa714ca2c6c59080a3015a145c26587ad0f321e843d587a503c608140ad882102aa2cf449689170ab6178425a86550e5e2672593c92900110cfe43b833e9643034c06d84189043207c4104b1d81a6208205ac0b5029d2c6e06880d508312bb63fd8ace95c71fdc40b864c95bb28744934ad18fee140a10dc21b0711018e0318a531549132e2658aa89477057443c843110360e0c4cf81a50da2104c285886e80c7018c2988aa4942f2d242f049b587de247447f470b8a1604c4081870b130f205c42f47f98ff210c41c181a50a1626ec127886f89d61c2e1a489b5049d1066368899f133a204431b827080c72a8c55280b11562066c1e583c5079e0f441e6886f00c60c9c483828104f22aa420c842d011e2b4220cc1f9081e0eb421c808d15d607bc450808f154d018e1e683d1033607e403183c507960f3c404840f07fe02c40518ab10ace1064176842d011e2b4413c441983360eb421c808d1476066c23b85a1142e1eb438585e71142106413886d1154e18dc4c34ad1954e1b4c0a088a094772aa450d8ad0930f29944ce49638a2e167a437caa50de61bc42858aad103626ec5908a98904729841c147f9903610c451b899e8cfb0a4413844df9072261a268c1c70a99132e3318acb09572c6c2cf44478f561e8455e440d800224f21c6c45d0ff107de0f481f703c50ae615c824e8713217c59e8862811f023c55641f983d207e40f142ef8dda12aa110c7f710450586435827081bb07a40fc81de80c72ac4031819901ba2a9a042caa914362aec140808506150376556808f9036023a05fc7590eae) (q (ReplayFast.packedGroup 6 0x27aa1d5cd63075524ae67c892a92f32b8c558475b93862ac205ac879016900e601c8aa887f30fe43ad4937953a2ac247dc46314dd02ce24780b28a03031428048b181aa22c23aac7ab0ea922064408a508c0f0d8c30342ef8a4a0bba3b8c19b0ee1046e5208a42805b046c01644919686124246bc2bf062e1da2455caa70a8a23ea406ca910322154211ec9a90c622a42084c23d044500fe558803f0ac604223ecc5f90b6b098c2da450d8a1a2a9228dc63d104504265508aa3007e0424552851b0dd21c0c553451b82122a84551851b0e062a9a37dc19d033e229a28dcaad007e2a9455481091542146c01d8aa9063622ac50d8a4104ee298440d89bb101a1bec20c887509d61f62455c81b107a20dc406ca6105721d462a187508fff1ef4583410982122a922dbca91133e298c2ac4109821200fc55685b713761ffc37986f101762a623ffc79914a614c44dd843b0c2a19dc05d824e8b6f2ab401f883d106e2a6452987990a6210ec30a86770a150446088810d04990c7646b8490852f06c40da80f914dd042601f8aad15422a94554829705261e8c189831d11e614c43cc86230b6e042452083f314a62b7451b8b2e860f095c18d8307164a2afa3eac9bb069116d60888b108b5716d43e285ab0b060e423aac90d136d1cee30d871c8e6329ec41c89f08a370a5c149851b0f4517e616585f88e031ba43c8468f835a01140d9449d863a12740a945f9885a19fc303416182c20e3a2dfc75504f916de1498755150d132e59c87e28933169c3808a9a88fb226c72a845b9c7e390a1c7c4290da212641384359857e0e020fcc961087506ee1ac838e82c71b444cf415b954e18f43758658813719fc1d6403f95622aa45508aa3021e2ab4243803f03da1c0c051803b09f229a422d8aa70342068c552820502b6058c5308545114e194449b8521013618f4520842f00022a5448e857914a22d22074c9190f0d02ee40d85be816f0bf4455403f890e2aa45508aa3021e2ab45a581ff033213140f281f9015e02c42b38aa50f5a07bc298803f016e0fcc33f880d127a229c216859309960e3440e85e70bf20c74189847708fa02ec20e81c5085502de5508aa3021e121c5a584c5167e07fc552819903ca1eb401f8e611bba355466388d9013227ac620839f144a24ac69288a31a4217dc6b083ab11a614c468a856718aa1a3c349837f0d322ab42fe8ed31d42294c05b8d2d0fc6171c6ae838f1bca16dc6ff88710d361a840748df11bf23bf40dd8ac91c721a9434386a913a6396471f8e468bf32aa43d18b35152506ee6208aa9150a2b143ea40e99bba355466388d901321a3c4f58c41073e28944958d250d260dfc34c88a31a4217dc6b083ab11a61f8c6ae838f1bca37fc34d85b710e21a842e38ea11cc22aa45508aa3155a17f4769841b080606ec2fc84910baa28445648e390d4a1cec3438e5913a63bf435440b7954a29844bc873110a22a443ff89950c3618544a788190a2e093c2d180fb01d100fe29885671552241c17e82f111ba1b8c23b85e7007e09e452083f3016e145c3688b2e969b1514530881f0bba20ac3688a91133e18dc40985169697023c553473b9c7e391a398c73b0e620ce25a4caa70ca2175c31e8b4781fa093a50bc53b0ab9141628b8a170a091aa67598ea109fa1aa25a2c67f0f7d139627285c28a2b095c28a474981aa1d225a1cd1511ad2d0615f8a18967f121c59f49b5920e15944da4b3f8332080224cc8130ff612621a5c34b12552cf6512892a9677383c56447d59c1a284445684910faa17e259cc74b1a912cde5518cdb02fe0e1a59ac0bd15d500b6054802c95bf043456f4b338a4e093a518c6d70cb609c2408ca3115491d2e2ff8d2c8437204410d899e81d303a44fb45898e9624f22a9cd3f0b1235020dfcd3f1a8206fc2a948a39882331c5508c550bda228a370c9a71022267a303c10d101913de370855083772aa412b81bb09ee2c843034b31956206642438a9a916b037c06980db11692cbe30d8550838334fc6a08939038206fc2fd4b219a7e35040e081bf07e12c6e53d883913e12c3e1de8eba96031f3c19c4afd9596166a0f4c1e903cd2b8e33f8ada825b1bac0964ad38cfe164a542ccc715422a1424885f90b8e17b44514a559c06381452a8160950b37745428aa8947713bc47243118622166a356c6ad073e13e462046ef998e2a845518cdb02fe28ea336cac90cda1bba534c0a306dd086e114821a94cf35841d544e39042145c271402f805e2592532ccf71255238e15288e294a314a429f4a4b9c1a2b2251dc49309c914fe376853e943727dc5b189fa93cb1394690460794361e8a25bc4e50b8d12ce2598607096d26c66f38df8933b38345648e3292e31b444cd492d9a4234ac4a88d3515f9245e6ae838e8b9f310462a85ed0b9d1e8e3d18aa891570bc413c47a385022b4c13f46a98d5e24c43d186a8825b18f44df4093809a024c09648a58ae6093c27a834690d700c4216460f8c1e18c4305480d833a2b7a3fcca5114962af23f5c24f0cef150433b46498c4219223aec6eb0dda093a3a4c0cf155a10a429d84c28e5f2aa418d82788e531fec4b844c18606130451145bf8a162ca21e6caa514a616fa031c0630ac60f321e8cd3f0eba35021e6c3cd00c62ac455183d10ace13140478aa68e03148c09246fd9072) (ReplayFast.packedGroup 6 0x9b436348718f9621c2169c87b05a519de43d867685d30ba472741f7833207da3cac48304c2289200ec01d0032060a00fc023003e060a28fc5e90f290dd628f8374931f0c444c7414d829a2a822d7c19b0a320eb2218c4310b5d2a265de8aaa80b7016c5444bc3954a2a645d9843a968f066c21884388fdb2ab453087ec95170a74313490182e2009c54544a7954e07fc4804315940a129a0c9c193168d0c3618a830d02f92f0611c82d685d3394417582e8977f145c138853b0bbd2716550879d138a18a25dec22b05ad2e4655087a511c12be61f38934809313c40b880491721009e0b8802706f905ae57c816a977703e41be4bb9940a2a8401d8aa8805f012c01782de976f0d444c987c693bb2774126406b80e201aa5dac24d118601440ba47cf954e1f3c37484b8976714643df4bb18cc6168c2ce8373064e0b5a5d7c48907592eb621884389757028c46b4ba98bfa38b2265c4cb15492e9e5bd891690af0dcc42b843a974b247423345bf8be616fa5d1c25105b3011c16c4ba180aa094257ecaa905ae09e41b98afc973f2a9c3de865082f72a8c089841102f51f460c087d104e111c62388ab0973b1eb40f6859a971f093423789cf9186273a16dcaa3021e2e3a16ccaab00aa0b6c16c4b718b9a2a8c66d8ce316e11f7e68f88bf1a761f7a33acaa50f4a19d22cfc531120e167a5c3c9191072206c42c42d980aa011c16c4af3863e2bca182c523123a0c12452c50b11492dee1cf85cd19c6299469083b909962a9259ac317012d0d36379834c92ff25fc759474b88aa1d2a18ecd2d06392326492853b11910dd629b834c830733b46778aa306ea060a58ac3f1126905ee0bd804909e12b6649e81950c6510f6556881b0879265e40d892510b124fe15f8ab08e1724144cb441f84d6107a345c57b0d1511c62318470883f107c55845118dce1442380c32715c911e63748aa708f2118459a441f883e0d6c208848302520f5c1ef8aa88dff08145bd443188622ab2345c7bd0e0118663dc84a6883f2ac45528a530c3a1e5c29883cd0de6107c55285630bc22ab456c841309b21c944448b14883f1c2c1b5836d083e1a2c55287970a620f3449f861915522e1c3a486fe8c33281430c470b954a1e5c29883cd1562120c30e8671140a2c5455487f70c62225454c46198ac6294c30e89670c321fdc38584d915311a2e3378a050d151bfe1d9861d140a1ee437f4ad99562120c55682cd10ee2b645544b9b940a18625ccc4bf0d450f6e1ed82a90be52e5e18d842d012d2e5610682fa9727296c5934b8789061c6c5c3474f90561d3a5c8c0ed04a12e3e0be8170971b1c6c1804b8b8f2e187431546198c3226a42a84b899bba1a7a044c08915591bfe37f84a6825f2ab4214812f04e12e1e13586cb085d2e163fb89748883148c18441c7954a185c31581c708812e0e29883cc894f1b444b68aed094d2e064398513050107260e4896c8e171e743854b5187de1b322ecc5df16a217625bec12909160f5a0c1c18304a124fe558826b127d06de0db8872962b2814529861d12cd24fe5528239127e0d6c5298974927f120c58a45818b0224fa58acb7d08222aa458a812907ad276e37889da96ff03e445547eb88261faa5bec239140a2a9430e8a5312cd2dee07c837c96f31b742c14b77954e08245af4b7186422db64368a6496c729ec5b14b6b8c3226a44b54b698a8a10a44098a6111912d9e53d83ef11fd2d76241806706da2d7226bc4d7049d2d962a0845896c720e43664b6189f6014c2eb4b5f954e118c07b81ac91832a9c23188c09293252448b463187ce0e52190c5c1064224aa1a7c7bd069d1836318860c8d9701443654b5d8e3610ba55fcd151a3e2afc5524b5b94be3aca5acc48915612d5652986150a621e6438e4ac995922a925a9cd4907552d3e5208a1a9697267c5ae899a8f1f034430d8a868f171e2c3c789f096370d2458d44b989722a9a5a4c8250bb92d0e70886a092a32b342ff8aa4807f018c01f40bf90ce02fa276c31b15c90ede68f8950872f0edc1cb44a189422da42764b398f322c32387c4fb0e1d2cd60cd8438837b06f45524b2f8a321efa595c92516992c961a88a688e97178c3a581ba87b339541ec49b3927a13123cac7950b3d025e04b89b28d2b296434a4b11932237f2571ce5707b101ae0cf806a837b14c43cc81bc83eb07d41794add8dd21ddc2204ac98a621e644284abf8b86132a54ec7f711d50ece554826107652a1e37487770e4d0efe28c83ac831b186c0c643af875e0efa263c4c711692a1648e8b4c94df254448b4a5f87420e6c21c4a5196560eb2521c2571365178655286f10f32178251bc2f5092528ae70889ba944f38fc3334a25857e0c4c572489f885a10d2145caa904ae2d04189828a90d7294c56e46f9821e227a317c09710d60c02308caa50de21432305c6f90c2218bc3054a118dd229b24f5ca6110362652493ce491cb121c652f8b268847067c211456991a2191a06ec68101ba0d22211caa70412108a06ac0d5019e249a169c56905a521be21685a68e2738fc34f428b85161e8a34ccaab0e2628aa2b6c56d018a21ba24ec90709391a5e00b8013144d183e378860e87771a5c1dd437f86fe0eea24fc6970d310ede24f83b6875f127c1d746a190e21a824e1c8711c7126ee4388e36870b0e144f540998132))) (q (ReplayFast.packedGroup 6 0x2b4012879903b2075c0ea81cf0afa2aac15f815506262aa20aac3090a92148c033872d0bba2d342ed893d06e2150455384fb01fe0a1402c805b049e06d453184331552206416c8231133e1b4400181550a65152655582bf015e02c435c80ad014600943cc81d903aa073c2be83090a461cb42ee8b4d0bb60dc42a08aa701fe01ec0d681b508660b5c5d8837302021b4419c85b7102622ea268c60312f50fe65298aed150615420d8ca5315da14c44b78735096a141408086d10ec2021a0aac60904a101ee07c8059137e1622030c0af01622ac435c8a7714e61e0405680a3004a1e640ec81d703aa073c2be81cb148228145508aa900c227fc27f88251522292452c899f102606ac28b406185762aac15f83130612148c2ee8b4d06e200a42a4826700bb0c84414807b06e60b5c21981ad036201745d0402995560afc0eb81d5039e072c1158231127a015c02c805b005205540da843300c22e8a15dcaa90146075c2be81cb0576198c0338a1507f101a64df8bba804b009403481d5039e15f41e980af015a24f4268878115621ae42ba8aa889a30f4c2688369156113461328aa9124a1c3440d845313e2286c277877d14062cac3968aa70da22fbc268899e8aeb29dc539826504ae249440d8b2b08a61e1c3968a1b154e13bc11f86d1133e13462db8a591691020e0418ab106c20d8c49e44ab80d2009412640e1958a17ec49c40839552020c13281d903ae075405782f704c2229c56d83ad08722aac28c8aa514c61d3c5568aa301c21e243748aa715be2a8451640e181c218e435d8b7e88cb0f7c404408381062aac0ec81d515b51106554832500761a221fac3df08220f5a133c281064e099a190cb510955099e554827d159617cc2ce41918a4a15d20a8c3df00c60f5a043c5e511a2285a041caa503b2020c13381d515621d3c0588799064210b45978a9b010e1bc421d819111f5021e13381d901622ac40418aad064210b449e80010cee028c3cc81510e9e15f4127875115520fcc2c9822d0b7e0a1c1848a21010e136423b43218c0e2a8a133caa7155a29840518aa50f3214c4558808303b22a9c55683210a3221442ad85450cee054437480b103ae07542be81cb115603e40c88b13127a10b4000824f15520fcc2c98267103a23cc517832708810c860ec81d506422a9c37480b103b2075c0ea88ab01f22c4c21683ac8643298c32f41bb81b6034c06f8aad14c204ba041caa1010628120a8c57d14f621dc0a84005912234542e3839f06422afc55285e303760f4449c80050305020e0518aa10f3a15f456481d9156207545548671093602c40568aa50fe60a14550879d154a19c424d8adb0106146426883f51559020e5528aa10ce21e741d6865f155a0b3453189250cee020c23281c70c2e20543c4877906f213843aa800916f11fce5f98519089e13443f983f515591fce4ed8aa487eb19dc232887908521e0c11c87f3163e2c1c3c083f489a32a94550861709a20de25bcc46b16f12fce05881d503b22ac421683ac959314c4552474f8a622a92133c4d91596053a0a8c907123a20e447f408d8c6e1d3a043caa9156207540ec83ad089e2aac5528799144215f4479844b0a322a6c0468aa103ae072c565814f02a2156c5648aa708c2099c043817d15452fc629888dc90872a8c318867115410d1e421834697df206c52d899e95f7336c5518c410bda2bea158c2b115512fb606280c717d720d448c88588357069c0d546c394c61b0c55841ab8356162a5cfc3d1173d2fa6118827e97cf24941a742678a6216fa090c12104ce20025f2ca6315352e7e2ff8939154e000c56282508d8b2e7c3628650939f2ac45318a610cbe0664553409f813e00cc4e74be3954605c456a8172974b2ab42a28a6117492f8642089fa97bf151448e87bd0af6177233ec7e70cfa060a5eec671063e18cc55140898606148c0444bdb8a1627da1dbc199154a34541db4bd9849e205455b4901955a203c51744a189422ab2077c90101de09425ebcaa10c3a28145e3838b03912f5653182c695ef2a9468a826f954e34ac2ff8af680ff01bc03f8634806309bc0184bd384c22df25e8c5190cb92f3e558835114a10ffe1ff840f15752f36552852b117105661b6842c81c705dc071815897972aa41f3803b00e92f2615f848317652f1e30e8a050db511c6558844f06aa11c25e2c2bf15552ef646184c493fb29044fe44eb89d60d1a5d3c41f0c622a825cbc01f1159114e12b8452873b0e741be4b8181f224ba5bdc89b144e395a05ac837016929465588a51087d17d607c80f70be92d56550866f0c512cd615f8b34931f2aac2b889070f3214c44c7862296a3168c5a7cacb15512c0e089880894c7298c55648d9944608e413c418f831e1b420eec7ad0f3207721c2c38519da026446c8cc7198a2c0c67747198de22d5230cc619154116ae12c8b808407080c2d546998e321a62024c04915451d2e3a58aa48817095c5cb43b194f62d420ddc3b103750a5e2058296936b21dc4da48a5869222921d8c3b116f5273e00889ce95bb0ec45d341c7838e2a823c7c0df0f1d284656e8aa48177031405d456d819215b23a8c0c501750f6e12c83da8c630964318432987ce2d3a0fac32903e91b1e43d87508d2f1ef450840d581b6035225dc00f0d2d0b1e55884bb087101ae163806a84db) (q (ReplayFast.packedGroup 6 0x10e453186e0829b09c428b853b0a5a021c58381f10ede1f143718b511216243425a814d10fa24941c8414d877e10e4531814d111212820a6caff11da25bc520814c81e715f40ea81d9004a00fc07980b1015a09043de8aab05a60bdc2688285143a2ac421683be834f069c551424183b203cc555887d004a07545588bad0a8a1344492890081e7101401f802501063a840ec81d703aa073c2be8bd5084214cc07980a3015a13446208c5517ce2a8c66d8afb01a6036c407839f0f7a151449284fb070a189c4238b710bea002c692892d1a420df434985f708120eac76983bb04820b0c77e8b5b15ee38fc5178217132238b443188391cc22e22120c7bd0a8a24944a140f3815a14cc0eb81cf0afa090448e834f09f603cc49e80010a9109060ec80250f7a14cc0eb81cf0afa24fc5548241143224f419a84fb01e5152620287bd08362a92265c79d099514ce29984d110262d2a299c9a709a1138e083886289a300fc05687fe8433151448e8218899719c45864433923a1fb2210c1d503b2009416c842117aa204c4d3899e884f1e645e64421884207540ec802505b2208a210c73f0e8a00fc2be80ad09c5106e2b58349167110163748aa485ef15145558be709c6249427a8a35119a104c323403f807e2a9c01281d903aa15f430580ad17ce1ef42a284f505ee2a9c5ea87dd0dd22a9217bcaab016a104c44b8527049d0b9631b89a9133106a6551805301e72a8c07981a7882e0df202dcaf500b504d64428b64807f2a8c012808303b2075c0ea81cf007e2a8c06f80d1004a07640ea81cf080a2ac416c8aab11ea1f245528a110a621034460403f9352206c4cd899f156203e40d381a914c6273c17282c70872146455582cd12da25a45cd8a41047202c4176842d05ee00fc13c81350d751036535854c880b186c55243438f7a1fc2172caa1140a19c43ce8a1e85b32ac423182c685a3227c558428b9552095c189840104561b2450c82870f45089e113810883631b4454841ad9c9e0b94728415589f603e44974025804a2a920a7c9250f0d021e296808681ff095c55440c388c202e620d82fa81170d24398407b854a2fa202dca41177209e202cc5eb122a1772012c0250f1201643c2805b153220dc4f8406192de2d5c4b5405b80b200943c28789107a27c202ccab106da0dac49e40579a2a1d2a015c681025900a60d681b3008a1ada012c029004a1e640eb81cf0afa072c05180ad05e20be448e8191005600a455880af0162142402c873080572ac45ef859f154e01843be86810d0619c44c583490bb617744a08aa1000223ac27d8371155224f411c860900b6015c3d184330055018605780b10a121cc202cc029156229ec0c8891d05f20bc4012879903ae15f40e586810d0619c44c58349136a250455088ff0fa600044758aab0b1a145c49e823915520a7430d80570f461014015c02f12f500a605880af005214245584029815a31540518c41015e02c40128799010607640eb81d5039e15f40e5806115f62ac435c8155036202e45208a05005614940148059081a0d22014c1d90106018455881cb039e07540eb8025014631040568c5515f602bc05886b902aa06c455582bf01722aa418983091482281434b80290a460dc42ec84fb05e62a8455189f101fe01ec04580ad03b20afc55483130612148c2ec84fb03ae073c1cc848101860a14034893d00ce0a2a061c2bf154602b40eb81d5039e176407f824f00f6206410a8be308b21ec453189b881170df40b980bd011605e42858421050a109c49e834300ce0cf40618b2280bb1c7c554402b8146075c2be81cb16a20c840a78067142900a65558aa906260afc051879903ae07540e7857d039600a4140802b00b902e60418061156215f40ea81d9004a028c62080ad18aa2bec05780b10d7205540d88aab057e2aa418983090a4602e416c877d05a20d2216cc06113f10b462a085dc85772b2c5d840b983b202b40eb81d5039e15f40e58001127a27e402cc05900ae2aac15f8aa906260c242918aa30efa19c42ee85db154225ec1b8854509f605e44de805b154e0df405c843308c2273416c8aeb0d6e06d611887a2836302b404183b9014600943cc857d0cee188c331890d121606d415d84b50f6629b40d887f706910aee52986770aa225bc30a87f70fd60d2407d89f2836b290450282bb154105561dc85e50bce17a42f581550da2294c1fc8a0313fe22f42c18a5905a21d94370851682ab17ac2f487990772055445e8a5909961b8428b41558bce17943688aab19b62a8c76984d10bce17943688aab0bda204c0aa851915620afc0da89b889a3145c30d896d1562146415f89b914c6206c4cf44cb9492186c3b2858a8773296c3e28b26836b298c4cf415581be189c7598e2d108e0e7c2e6809916e2349469085f700161a4c7308ea1178e37745508cc7093e05fc1dc84cb0756234c77e8d150e961c4a030c0af0162020c0eb81d5039629cc53b8ab10d7201840aa84ff07f22aac15f81b51026267c5318a59141e2094567896d178e2aa410e855b1542134416741b589fe145c30d896d141e298c40d899e82ab018450d80af01622ac435c8a7714e61e043c680ad01461e64041857d02aa19dc3118663121603ec0d882111112223c12789bf101a25f44c084e082ab018450d80af01622ac435c87810f1a) (ReplayFast.packedGroup 6 0x22442e145c79122171a2e0c8911a410e7e1cf85c08b9b0e7c2e642f585ea17022d5c5ab1551080e1018aac83b30764127441b8dd2106a013c0271545174638b869887eb09641fa446586a611922e4c98f1549168641a8bd88adb2e0c55244a5894a2a8a0f8c88303e1086610c8aac8867238c554425b88662ab204fc25b013d13a6063856c869721ec274432386460d2a09acaad123a04d21dcca7707711676063875087b70f6c554459390f22a722c6c6ed0d8d12be06884ae8b1725042194501923a250447f44218d2610821bfca6706fd1086210837e88ab20f422a40ab8066049c13180aa88e70bd42e6445589ea14020ebc365160503865538d2b0bfe075a00ec3d1003a295c07043eb8eb2021a119c2330be50c0e18183351559043608680f102e50c7622a831c867711cc556407f80fe0942106c83711d5059e27181668173083419d80b8863b254418e42f7890e2eaa160c3eb0be50826307824e832f0594368406f80de02041608197105d05ae551841701ee0bdc104805302d511b611c83b2807b00f401d8628839711b455841198dd21e4c0e540bb850a04645528aa907ce149c05a87eb0176104455144e389c62162200c66d14950e0641c8887057e26b447f40138026003420083808b13292c59d8aef0c4114a61b9852915022a2217bcaa300a6105c17b457589ce04042ef4077809601dc16b4549849a00d45c7453394c22a5a296c9a3059d0f862798aac85cf3a8475386b316b20f82170c2e705c205f2293c26109060f5a0b8caa302e61c3c0b844eb84b204a41fa44a580a6129226ac4d509d5139e41385a089a317a43d08bf0899f01ac28441e18f5a1e5c0f044b194c60b1a246c3af091a0e5a257c0df14d512565508a0506f1124e0b5837c88eb10a43c1446d86ca0b6216ec7c514f22e4a02ac83913f5011e02a804705b9119e55580630472140a210c7df14cd015e551810f00ad1016461863283f7234446440c5864e1da2045c0c9018a022a0f4c1fb03d10fde02b8aa2877f206455b43b795160ba21cecaad103624821a5c1ef08ea0fdc17942e38d361a745778dfc84df0b8c62a82f5167a09bc37742e3869609bc37783b705c61ef45518aa516160e7455443b783322a9a1d6c39f0925069e07b81a6873b2a84356839f1882066c2da835100020b2412e84ed08362ab21cac7990a62294c3c743478b6a21ba186c2bf095d0bde55180f711cd0b8e6aa83b7122d0abe43b89848513338c532426f954a345455f819904dd09a612f82228483066437c42158a2e12c20f8c919102a11620e9c61b03a61d943af88bd12d9076640587f5156d075e69c8d4c83ab2ac40cc82d8839f009455641cb8f5e1e420abc6d9179a09c20a6ca570cf904260678108823708ac382410981a22c72079c39b073903be40f80d38da22d2a041c8391435016e502849480af03b40bb8be2808b269c4d48820807f2ee4520805b155100960798aa7004a07640ea81cf0afa2a8c02b8ab105b210d45af8aab059a0dc401f85270de62a9201fc1d503b2009402b80f3154e0b645588aab086a0b34231865f0a32287455181cf16be0dc401f81d70afa037405880ad05a22c1c1428517124a1e0428580830bbd009e55380f7004e23045af804501dd020e27d846d13e1015e552805701060afc558408383b203cc5538025176602b402b803f03aa2ac416383ad14c61174230844d01061de43708b0681071e6404180a3015e015c55180f3154e00fc01281d703aa15f40e586e104e2145c1488721030214ac193855b0c3a2d4455486bb1542055c49e88a702fa1adc11582af0f45020e056803f01a6020c3c08b068107020c0ec805715620afc0798aa7004a2a945d98799015a179c0678925103613bc2ec854115520c4c229811b015a249427780d3007e2c1c3be8aa908a6179c2ec8541154600940ec8109127a0a1428586cd13fa27c41ca8aa08237265c42d88370a1621d40a68bd6821728143dc4109842a076402b81d5004a2a9455882bf01e62a9c163845d08c20eb4120808317661e642be80a30216179c06780b11546075c0e78001002e09a408480ad0bce07642be8541032214942ef82f703e104265eb810909aa0d1c145410984d200042268aa50f320afc12789bf0c2a200c08d80f91786042456a8be306e61adc16d830d05c60b7208dc79900d2200c08d82230512099a17bc523156508560ec805703aa00945528ab1057e03cc55382c7048229b43cc8a630bce028c0578aa303ae073c2be84fb020217242e884e70b4616742928327042a24f43ed8001049e01a4401811b1166088a10ac28501e2093c49789f1042a119a120c0ad01a600fc3bc8b06829b0a143d188031279042e2f382c714c62a942f087990c4619dc3318893111a135426784e080af2a8c5558e2b029a090401f80d30b7217f404184fd1d6603cc69680251d4207642be89071cc22aa46ee80a3015a310462a839f0bce173404c800b16e2349434988bf093e015c3cc8aa480af198c24d811f0202042c66388a319de1f8c1d58cdb11a63bf402b8e3f0d3e3b4c5d3892511f909061208aab0a622a92120c14d03e3034c01f857d014602b4188876f0bce272c282414d815a2aac01f842901062a8c01281d903aa15f40e580a3029a2aac06d81f10a320efc43e89cf025d07c65558a1d10fa))))) (q (q (q (ReplayFast.packedGroup 6 0x246447f832715520984185812915322a9c0ff819909f62ab44a08709123220d45538b6313fa2a841408609051e1642173c2e71555133e04984ce80bb060402e461b83fe00940f345d3955a25040b145a58db225b202ec6d100b90eae4f283aa8b371bc43408b388b2b246441a82ae8b232ab440d8aa9106a250427188630e12058c3d18a630962152c148873c849309242d244ed9a6a156a005c77900150446553824d022203c40148172896f0afc22787ee88bf16441384427949618821d3c52b150d0e6e030851917810e56558844f1689002e0058ab0870b097436442e795520c4c11b861b05be28a44b287a28017121c005426f872a14c43cc8427067202fc1c741f989da0e9a005c7bd00150216338808480171e04005408584ca1612034c0f714be124a005caad096e2aac05a8a530a6238ac1028069154e117c2cd8e611bba1e6427d881b0c5203dc249839b001603f42ca400b8ba611cc66d8ce30d3e1a440bf85f1198e28dc4f283ab09f60814553880b1be22a7c71f8aad0bfa002c1c28693093e17ec25f86a31dfa3b4c4f889f9108a213c7028a2b1c8e39644e983dd03f23a8449882e7113639547218e33149637e46f2826f0efe009433c8b5f09a606f40818371010918a671f8aad096e2aac2fe8e2b19b6002c2e9847319c61a7c1c286931bba1a4424f806908be05fc2f88cc7146e27941d585fb097e1a8c77e8a530a62166c73087990efa3b4c4f889f9108a214c7028df1153e28ac7238e5913a60f7435489610875165634087ea896f2ab4034859b15521df42ca445f954217c21d5cd2d1a6a12dc1d542bb857e2aa41898237089e110415d8688866f117c19b8b948c3708dc227804a8b3701a43be87308b2b1fb401283588adb1cd4555832500e20ea22adca8d003a1bb221ccde50e8510c66968aa71bba2a7c00f86290fce1bb46f243a78e02166a1d0c3a1074e0df2170c5950f0d065e27a87ea81231b8c217406989061e040948aa9155a01a4555809104c200941ac410587de076413840918ae22ab427d8839123202441b283cb0dfe0e0c54888b50492041407e8681128223fc3d98710820b1e6437e894b129e13bc3e8409180d22aac554831304c22d8c55083e7155a246441c82bf040a1e6427d86311606206c3c384e3012203f434089d91282065c0b18aa70862182449b81050c360adc3f187a3006a08ac361409190360afc37e880f0db6253c553899f033212c2034caa90fe609845298531155a08143cc84fb016a200c0488365079613bc37f881b15221f6c468834b069201a401287d706b210ec4aa82e081232aa455680b50ada200c52985310f322ab455083e704c22c0c40d84fb004a048419c843b0122156c553864f0da606640818759087224940c748038bc2231a2b6c7990ad91fce19f8aac841b21e410647c593ca1f123ebc4f508251cf63f9868e873b21ac5554197955a206c530873d0739058e3eb8162831f065c0c741038206200a407c7990db62a9c5d98199030212c40b146db884e034a082c96d0db61f42080c105020218b22e9c5d318a9203605a87ea901703dc20b84928e87180c31447419a5a34d45538b530756007425bcd15096d1cfe3a1873f13291cf63a0873d1329200e08085a285bf2aac11b844f05bd1ffe0818ae08feb262c1a489fb129a23aa3f9c0f90fb50ea65558237089e0b5a1d1c3a30752124a3f8c92312261f3a3f6c26513e11f8e57c8aa88703251c1c047dd8b8e2b346ee8aa90c922e5c1c3416d818e03240b647db86ca25c23e4c2bf0626290a1e8c649158a0f443a747c59a6a1bb2070c0e11a2e1f7a2facde50be9109e2138aa487eb0d6c1fa47af94b600220e1caa708ba070a3d0c4870ddd1e4e2be8300801f003c36080d68f1f2ab449287ec8f1b2b3400e84908a070c9c18985028bab379c2ea41db840a1ef40ed476f84c20c6c3b746c78d8e2ab23b7c483171901ee03d8aa88deb24742bd87bd0de91d9620f826d15411d7e28c8a508eb310b4558475584c213b23a8c3e70a4d1d3e5478aa88e972aa413084408e8b2aa412883f1006f0c6c01b4629945618a45778df88e6b027c126423395520a94119472989ba11da38fc26b08222df238bc19915611c4e30e8a4f1416259a387c50b14590e7e1cf892b19b60eb2382caad0a8a19f2377c0ad040e076a249c49315451bb668a8aa5151a17cc2ff8d2d096d1b8e551848704c21bec12e871b04c6099436686d515411b6628c843e831f298c35d818f0c89065e0cb86ba8d9b2f742c246c79232059a35dca6308c6267a359c45d08c221ca0e3c1c703021ab613886d10e5100de01b86e482d32a8c029820702d11a8662a85ed0b651a7e532886d05e91a7625b886d0b8d1a6e20889f88ad32ab429d856885c32aac529864084a708c4170825282db231c3ce816c8d332e2c55046918bc622fa33ecaad124a28ba336c3ad096d02fe05f87768cbf2ab4442839c8c732a942988a530ce9007e6ee8aa9145618a44568df9003e2b146f289e512910bd617a892b19b628da210c69108410dfe2ed85e30d2622fc1bf404f88e6013a314ce131375188670989c28c17384c35042e393220b8a301c9911bfd17ee46982e28beb234c6ff43ab9a960eaa2f9cd4b122d0e161c28d2480170e1400540998132348a2f1c0991a49176e04c800a8b87) (q (ReplayFast.packedGroup 6 0x216c1a2885910ea02ec1ad8b5d116221dc477864a817702ec41c844081272ac4554809306122a8420f8aad0012206c265842d050a133c37989250a162162267caa1140a0c2420f8aad1036002430e879714a6249442c89ef038d132e5548aa116c61d52205ca9901f62d52184cab106121c0c0ab4335820e2ac2184cab115562a845548b630f29055e0ab84831561069e3b28ba706da102a0abcaa7011e2a9c5568aab09da09ac27b87bd034e2a9c5568aab09da13dc3de854504d60cd42678ab10dea24742bd8b610996106c55088410a42055a0d3c0291562069c18444f784d62cd455844ed95562a9c5568ab100122494276845f17ce15f42128aa889db2aa45568aab15620afc0048b870ea9132e3cb86710d16028c51c4335954e0cd42658aa8866b023c5554309862e0afc3dd83090afa0cd2267cbab1561132e53d8ab104c2028c51c416f82de115c07c82050ca1108e55380f70845069e48e845e804f2a9c0d3802700a21b0225ec581065d0e6e1cd896c80d72aa404984cf00d602ea257c7e70fb9117e2bd834e889b1c4c3554133826618b20abc6e915620afc24387990ad62c342cd841b0d0600041a881d90ebe055a212c313057e0d641828452836b2aa418981b482d305a4558440199b62cdc2488d3f1a82008c324876b14a902e623080b887cb0d9455843218a2e0c82090c85b16de217a026c04d0241071e3dc81c683eb0f7c5e9400f86da003a08dc3e503e901ae0358325084a046c12641098b9a338c22f85b3021213b2158ca5315da1b4427b40d98ff6153a06bc24d0a12036406b41b7836e0fc206fc7e714ae113206dc487056103466f38df90801008e6a084af1a7d008601180210e9d033e06780d114a9006e06d80df14a9006600c801b0e9d12de6ee843888bf2db41cf444d949a060a222ca7b0f36280c385444186361b8c31743ab908a27c21d3c9ff0a590e76214820886eb2ddc2db432f93161f52183caa900760c9411b8441162e2bc217dc3e105bd041e204810685e71054249410786ca041a159c85313f507260848d34832f1174222418194c2150c32f411595421e5c30e81810101041e0898750810b1b8c5c64081954219c4502861d178e0722034c7670c2e1532004caad001202d438c819680132ab42b1806915562aa455386e900160094530874d05520afc01484fb00121ba42cd8b39083603f404040098e560d642d3811504ca0974131852306a21e1c083827104520874434800906aa2b6a004c75f14361d1c5638a0301f22a840878a5f06fa081c004863e80d32aac0348029155612f437986f10a1605e2034c029057e066403481ff005203dc00584fb09962a8452f849280d32aa401281ff057e0d64395808515420afc27d86fb00d10ac61aa84b682d317e454d40098bd616a42d887cf14ee002203fc16900fd0aae2c48e3285532a9c530865a852f066c56d429389f603e429a402f81f2124a014cab1005e00a45558677155900be243802e84ef34b43e24209955a0e440928558805f158c01741b992461eba017c02f155906ae40d899f03720e0a084c5c110da2792017c02f00522aac2ce8719101903961ad8150805f002c0148aab005e2aa4425885501ca1cb408484f5101a183c1c740e5804a095c1998ab501c900de5548257055600da0b9cc5505ea17b41bd84730d220eac0bf8aa1198a17043a040e59556294c3cc8531060e040c1998257004a145424e850311e60e743fb80e5041100a65588029005e2aa424381aa822308e40304029955a2ac43cc80290de6009455381ff0a4a09d45548313005e13ec15f872b0332121c08a83590b4e099412e8263114e148c40d8863118603c4271861b0d9a286c5508a410c1205cc19c8137160a0adc13b8231031e0442014cab1090e00a20e7c77708bd00a60148aa9005e06ae08a82bf0f322ab440d8025124a1cac53f84e3098e2c240698a1b129e252c1d340298ac62ac42438aad057e2aa40178029004a1caa014caad00521bc428581798f0a1e244f84029954e05e440d82bf15520c4c017800b0f3213ec0ff8199124a00941fe85a70aaa138c43186cd14362a845208323021e186c0d580f9092605cc05e813702fa0cbc159872d04ee1b4411886bb005106ae45a88fb15221b644a787d082fb1ec40be845d087d05e6554802f022b095c24381cf06b100be01781150ad62ab208ac00b005e166c3748b3901fa0d24040caad1032162a017c1151562121c2c8867115422ac42b8800b0b3603f45538799005e1bcc29281ff03321c0c0818aad01010456555833f1559020640d894106ea1ce436885b6805f00bc19f8aac805f164407e800b0b36093c40b8aa90ce22a8408a8839156229ec2b883810f3200bc130825701062ab448c89410b421e1c271821d0fea256c4ae8a910f0a06aa017caa9062620e41948aa709f6020441c8aa906520c4c558802f04721684556402f95521e8c13c8293051e0a9c15484f102ee05e409b802f05e611243d886b305f502060408aac835706ac0c082708103093c40b800110722aa448c89410f0e138c38485470f4609e415882b3056a00d40408a630ba502065538ab10d8210fc224844d03fa182408882510102011c14b42fb83fa0bea2c8c4f514f61e6400585710f221bcc55886f1155a16543988aab057e00942438941106a) (ReplayFast.packedGroup 6 0x56c3298247048a1edc07b8241157a124c2448a031065025653a887081232aac1928e2d012231542398aad124a38fc0048d551cc2121c05182bf14fe1eec1fe8d150f823b4c04c866103da2a8466282f50fbe108468f8a67030a12fc0558aa714de1514101848701462aac15f87c101220254004848701462aac15f87c10cc207b455087ad02561d7c47085970f5102560ed8009090e028c55582bf0f8219840f68aa10ebe02543d44203896e3acc08a881b14c2138c322820315560afc051848707fa04ac2c242038d8a18dc31384f30f9a0b7c4e98ea107ba20ec27e82048157121c0ff826b0dc5025655685870b1e18fa048caad124a002404a820709f22a8440d8203011e2a9c0488839170e21dc27185cb0e92082c01982711736121c14c4091840e025424380ab04d60242101caad0b3a002427c8aa1012a080c1468aa70332010c41c8487052d080e555879504050a66004819904d6131454d812708590a5e0cc86cc851b2ab40fa80cb12810a26442853e84df15e426b42039556080a135c123034224ea10dc9050f4e26da108caa10b061e7c235862a84172ab4466833a8267047c099419d9d963b1c07d819d09190816357818a8407002427c8aa1140a02542438a7f057e1f043d0812b13ed07f60068aab07f615b20fac81b0f1d07c64368288838f02941cb41b995560c941d441a785ea21b4027419d8b7a02920c5c0ff1d960ebc2d680a482373a9c08d41859bba17ea0bece55053d05d61de86b082df0ef475e415792621ac208dc9311d7904667248e5a822b391c353410d8bb61a4a07fcefd0d6903ee77e84c8814b3bf424b407f814a01fa02ec05d1549009e20b802681db0efc12740e389e205ba06bc571070100ce0198aac8187043455140bb861a2ac2034c0691549028610580c2813f11ec19b409d857a0e1204bc0710b85024e0f88aac801b003404f4089907a13a2042c48f11f101c61cf85c0807b290401e406b81be2b72033c353081207d2019c925087900c6271821b04e100260188ab10066019c004806b120e15c42228aad10ee29ec29887990dd200ac16984bd010a2d9c08c807112362444408406b8e062a9a004c03315621c0c554803100ce2a9c051806b04ae0022035caa7155a0b4c01586e9016a142c50d824f00d6280c2748a7704dd019e0198aad1562019c04480850e062a9a044c06704ca2ac455582bf10990216015856b07dd019e0198ab115561c0c558848700cd013e0278a6480e70a6435f4009863600ac55884870f7a2ab40048089060620642b9406b9436280c0388593154e298437489f1069216342a1877b018206e43a687cf0fe20b82033c0a3155a00c45588009154e1ba42a287bd097201ac15f831711ae0c14033845e80e327fc50d406b8772249450d8a030a1d019e55882bf062e03fc04b4049948209ea01dc4bf0d4900ce5508031140a1e5c30e86710f7228cc55685f1091e161407d8837153200cc55880a314fd00ce5558a530066183c356852f0e3900ce55086710b0a28cc07d880c806300c42418ab08063012403580330062107c550876502ae0ecc03386d480670d6c558403195622ab40248a5300d6055c1b5836d06ca00a4018846d116200cc0358365155a00a45c3403380660984554403390362494554831b00760f9c042827b10fa216c2b4807080632ab4035881b06d60db4492804914a6055c550879715520c6c04e8aa10c3a1e5c556806b06ca206c0148031124a012433b8a5306be19bc0508aad0062012433b806b06ca0d7c337857b10ee2aa4130831b0c3a1e5c014836b06da1c6c4928a5302ae0fa45048a0b0066206c3788bea8067024c01982cb033e01cc31a83710bb2080c2eb40339552206c28482730066093c13d885b0c1a01c2050c61901261bc45f5409d810a21f42b4808080e321d40b0404995620284208826b15560c5c035803102ae2ab4004836b06da0afc38d830506160274196833100e2044c136811b0a121b040be806d06560dc42eb820517960122038c031155a01ac1b5836d0e362aac18b82bf060a002405d80a1154218740ab8aa90d961424360807106560dc42ec8a050736269c4d48516817701ac1ad8ab0814301ac05083e5005102865588aad15560afc554806b06da0dac5c3876e813b15ec3c9406b955a2aa418d826100d6294c5d38925013a044c236803b07ce0cd413d80290b3a206c406899710b6185430789d7056e259c0f680e2813b2aa40358ba7155a0274378859d101902760358aa1140a18743cb8a530ce2071a049c52f0a761c9c0c585d880d72aa4130831b02ae2ab4555806b076600ec19a86310e9608e411587e300522ac45c3881b124a0afc5e488b10f76216c5c6809d01420adc0ce80d680d72ac40048aa9154218740ab8aab179201ac15f8261140a1e5c18d89670472024c208884307b622a401e86990e5e236c03d83e3054e1efc22481fd01761bc437984790b5606141e4808105220944076817507620a345a040bb95562aa40ab8bc915421874035811481272aac554815717922a84502861d00d6259c3cb8093042202ec379840a8177055c5558bc915522a8430e806b0229024e556899680d72aac15f831b052e215c1d4403195620c24049846d0062294c0ab8aad15520ecc18d826100760f9c19a81a704f600a440d806b124a))) (q (ReplayFast.packedGroup 6 0x18745e3849b08190c3652981bc861718dc530830993521d1a183c52b116d0b865518cdb05c10c163db87cb09450c0e5508aa302fe336c2f68c55198e35546208d1506390a9e29c82a685ef15ac53d826d019a15ac53d857104da032428042f5988231542f685c68447336c55185ed04450b860bf866c858b179c47242c38bfa1f32160c0210036053211ac53104690a5e0388d34809f013c4f28d550dda2b74662817f052d0af64d58ba904b50a9e29585e50ee50a7e37487570c6e0d0a143caab0b060a1a14cc52b0ca90a261448aa2852f3454272428d944e2b8a144c31f0f410a1e3fc863a832f11240cb426f8ace158c3e1426d86921a5a135c6b905b1096e3348b7a8233116c08c4255804616e2123c91d0e5908ce4c9847e82b7268c4d2815b0089035e53d80d6845f093c2858450844f148c19981668447310462a81e10d39086e066870e843324f420242118ac61e7424d420b8356146c2858030840b13bc43242038bce28ea0fac1f5155907f655380f703fe118c3474051821e095c02880b1100107ce24281f283030bd468f8c411a6a2a342f98023030107ce1ad84ea83e31bbc560895883db19a41ec403f807e145a0f5c0ad0f9106de6208c55036d078662086a081a3034471941df8ace10920dcc487144906de2f6838682df3aa40b741a98262168a0c5cddd070d06062dc85c6821702bc058897881cf09841ac400980122ac2055c1b70501028e4ba87f717ad02461c589f880df01bc1284073840e06a2036c83b1da6062a02eca710435010e30e8a050d5900fe48e887716d100f60f8839e806f3b4c2d64009890e0022006c83913e10026004805d033207fc49d810f154204ac135803f155a2aa405588770e92024400680a3085a07840c080371082164a01bc03701222aa418d82570012028c006805d03fe09ac216830b065a0cc40cc893b021e2a840f081eb025600fc55680ab10ee1d245cd8617007a01b446180e70cfe08b4143838d058100de01f8aa900ba00240cc80ab03fe24ec0878aa1014607840958aad10ee247401b87e50a82042c063882d140900de0488aa90012028c006805d03fe09ac21681991276043c55081e1025600fc55680ab10ee1d2448e8a2f103a039c13a806d006e184c01e87e50f72281201bc03f155a0024554805d01562474517881d10ee130c04882570146043c550812b0332010c00683ef04de1f9414e8b9b006e01cc506823304a201b456988c283032a845318be5087e146430e8a050c31042e1f7826e807b2aa412b831b053a2e6c1f887450dca00f411940e7821e2a840958a5311862b4c18a861d021501ce550861713ea18ac5388a750dba084202ec03f011e2a9a01fc00900ba043c073805d15522aac0398b0b014600fa09acecb0b7901ce55582bf00ba1c0c004805d021e01cc073c48714d101ce02e8aad01222a9c530854515560c5c00481a31616043c55580a30eda09b4592883101ce19fc03940e78012068c5858aab089e043c051876d04da2c94418867f045e089c111829b00961adc071405d890e2a84004805d0332010c0ff809115560bdc49d8af280bb121c02e409b955a220c5d2405d81460172046c44f013501765548aa1154e032c5568a610a8a039c048800915560bdc30e8a05011a281430e8091001a2a9c0658aad14c215140738aab05ee066c0d081a306a2030423783fb000208ac09a83ef071609bc3da883f03021a6c28483d70372090c4f38ab90f5a0f8402e8519121d0236330808d0f5a04a4095883f11961ee442083ef128215e43ae84db043223a2073c091155612240738aa9060e028c01fc325001202440068aad03da09045538a610a8a043c27c82f7123a0dbc4f3835703361944000822b0c7a15e401f882b03732ab45538a610a8a1b5c51886d11026018410f8ab881cf028c0734181955608bc2378181026a0e2a073caa10122002455582f716e61224073819900861b32073c09101ce003455440e795422a9c0658aad14c21514048800915560bdc5b984891552039c048812902562aac55082f7140a2a52073c1fd011a066c0d081a306a203041fd846f000208ac09a838b04de039c3d681df13ce194c5188715178d04d65568289026a14a421b824281cf2aa40d081a308de2aac1a8822b07f62a84502861d05ee1ee447b8aad0a8a096c261824307c210dc487408d940a2a9c0658aad0a8a247400486611276076c103808d110a220c4a0838b01ce07ca0c0c255155608ac0008325155a151416f81b906c20dcc121828903022ae2046caad154e151448e808c83fb2aac2278aa701962ab4530854501220bdc5b98325046e07f400082c506c2095416f8baf0486066c09a8ab901820e2c0c041fd9556113c5568aa70a8a1224048800905ee24741a881fd1276076c1b18207175e0b0c046418184de13ca046cba50af22ab45538a61011a19420adc7b70f962af2048caa9001202440478aa703fe06640ad80910012023c0878aa7015607fc0cc8043154206020adc487127502ae0ff8487014602ac262826b024e10ba048c15b154e02443818aa0812300240ad8aa70332010c0ff8091030320e45168af3091224ea0adc09110722ab449280090a8a02542ce881b0f0e07d45308b8703020a344a084e3042e220c55c84fb15421bac31e8777057208ec3a381ed0ea6) (q (ReplayFast.packedGroup 6 0xdc5878eb301ea0dc433e40ab956206640ff848704ae043c02883f30e6609040fb8169015e07bc0a486b30d7a09f2050caab155a17f47158d551882336c01e85cd06fe1a445338aa31a5a00b400f8aa904ae2ac42438aa7033207c462a85ed02120b8c6ee8439007607fc730853114c638fc3e689d307ba00cc0348be50a4622bc16582c90142288c3c184c1127a230c11c836301e212ec4e7859903661a3c1bb844b015500ce0368a050c3a25fc4b640319272154c102401f955a206c555801f14c21c1200fc02d15562ab44928ab110361e945518531003e01a433e83710a76150407a81ab070600c42858613034a1c74529401f9be200b45558ddd1aaa310466d803d0b9a1a445338a9f0bc604340c28d2d154e00cc66283ad1562121c556881b0bfa39847158ea11736294c502861d003e25b401d8687014614ec33e8e3f12fe0502034caa7033207fc24387a50a62298c5f282cd05920b2c5de82190ace0d8c07884a707fa10740d9837100d2051a0a0c7cd13a601b2051ca530f4a028c18a855f07f900ce556881b155600cc530870480672ab4492802d15562a8c0878ab1090e206c6f887a50bfa398462085cd19b600f42f1810d0a6238ac6aa8aa9154e34b434881ff167e066412081f7098a299c68a81e103de052c2b380af016206143b18431007638fc3e689d307ba05040a181690d7a0c3c1938b1908ba118401985bf11322aec2d482b510b5050655887a500da294c7598317118100b6555808f15562ab42fe8e2b19b6310466383ad007a17342f18aa3154205fc1b7810d1aaa299c1dd8aa902822ac4243802d0bda315418e82e30c020c0c1d88a2b0076014412b810f1cc214c455381ff0332131412081f70ace02bc3d681ef1c7e1f344e983dd01d60fcc0b486bd0d6616fa075cab1090e2aa403680eb1d6500b612b810f0f420684016439b9c7e17f475084fd02ae37742ea899d1c8626ac08d803707363b1c3f08eb301ea0dc440d867c82832ab40a08aab14c2206c38241419882173466d803d0bc6043466383ad15462a840bf836f1aaa299c0c28aab155a17f47308e2b154e34b413b84b71a2a00ec5588487167e315418185ed01a2249c4e983dd1c7e390c4d584fd02ea377407f832b02810f0e0658b9b14a62e142ab875d07fa0ea2176c89d0c8503466f880d085a32aa44838a21090e145208bcd2d198e355408b41e5880e258a0b7c14305e21cca036cea109fa01b20a1c3f303321be40878607029226cc192857682830ebc33380a5078605bc01b4117959a345417a40f5954e06640ff8b5e81d7121c553819904ae118c39980af01621ae4168843501ea045c07588c505da1a3c0f283f10286050413d43bd953e1fa4213811507661a1c71686af0bfa0ef21fec7a509350fa612b8aa70e6602bc49e897701ea231407581e50d1e050c0a08b14876726741eb811907650f966ee8360842737741a1402387b61abc56680ff1a7e350401183af0ed6295410941c7884e26741eb8119038d0f8e081850487c3398423e8b0e87b70ec425b83d70d0e1abc07f83af014a00dc41d89d30232377415543bf9c5a2672186ca4f06190ea63d2861d077d07260d381c887370e6c1d483ae87b3187c25043d79c7e0e32109c99d014a046410943d185b20da456c43c9954a14ac17b819b06a50ece34383b280db1abc03643b38d5e0eca175c5e70ae901ae2e681a70bc60434038849f14ce17ec5cc83871c9e3944175843911be01aa0e3c68713a6071a00ac7cd01fe274c00a8396842724cc01b41c79076055c07d8037038d083e55087a506a61d7c5ea852b0a4a25d45eb820f042611621dfcbc7039d0ef63e683b381fe274c1d78015907600dc05240118022005456940739546048c039403d8b9a00f455140fb9d9603ea01bcecb006d0ec66f3860287533b4c25940ff9da603fa1cdced30b8904565a18114871b182c08a4387897e04521c2c60b0d450e0630586a480e301c42fb436f93ca17da1b0c5890c410d0e2c48e34812720d4049403f8bce00fa013c027154509ae1358ab0811b0234558428b88362ab200bc011002e0a2a186ca7106850c1e1868aa485ef0c1c552429f94c20a7a0f5c48703d5042e574810a80bb281c02e409f882a027a007c017001d06161dd8184812b299c210818480b32a942a280951072247c2b28a7b0f321ef417b870d00b212b44848b0081bb077406e435f954228f43d28bd686af0b540314105954218743d28993140a2aa45518207082e230c5c7845706fa2d3c07c862d08d21b9c36f810486a71d7c428434994a21d7c2278080868b06840d188a70371024e55681d9049e09c429e809286872424501860484432aac5298ad0831b2aac529887f044103764838aa50a6221442cf8311031902a655582d3154a1e6437485310c220c3405a8a531172287406e88c70a1602a4127402d805a10b44ac433b823a1d4219bc413118e2cca19ac799155614c432b843b0b921c042e8431f9be20c7a160c2c109210cae6f8849107a2062a192c25d04c62b6218fc4af031506d612b81b4802702bc009431b91b219020dfcaa10f4a0c6a048ca05012106d659081b5037d099e26c8724834f069c55140a989aa09c2026c0a9009908c65548b21037e070411885e704cd0c765518cdb009d085626e8214863719cc4e043178a62) (ReplayFast.packedGroup 6 0x37c400b8043154e06647308ddd154634b46aa8c410b9a3a8427e8019003e0afc5548313090e2ab44928df1002e00540218aa70332398455181ff1a5a355462085cd021e0c8c12082010e6604ec68a8c55015e02642f681a704d61a443b180951d66299c71f801b08a60c9427d80c2803333141cf869106fe299c2fd8a9f1c7e0244132825d09c616143668cdb025602b41e88c551d6617b408487e9077a045400c838d076e0502048ce3f1be2355462085cd073e1a445338a9f06fe17ec27e8ea11552007c15f8313090e010c55381991cc22ab469681b9002631541bd826b0bda0a5c2ad8eb30fd20ef400c80cf076e0e14343806d13a61f3408a8cda80eb28bc32288df05bd006e120814b0292043c0fb8a0509fa3a840cc8ddd1aaa068403a823912ea018450789a708ba11845cf898d151a0ef200bcaa9003e0afc189848700862a9c0cc8ddd155a2a8c0ff8d55188217345508cc702fe0c8c1008733073e05cc1bd8277015e0dfc2fd801b143205bc19683311d6605d408b80170079006e5538aa303fe121c0cc8aa10e66007c6ee810b1882331c1cf8d55154e06642438aa104020dec551817f04ee37c43f481730bea17341bf85fb03fe1ccc0578aa9003e0afc18980431cc22ab475084fd04d63acc71f83bd00420064067801b173e0edc08b838506c2050201ece3f1bba17d42ea8361071a398475084fd0d0e0f6c0368e2d0586274a00ac0151552007c01e81eb0626121c15f87690ace095c0098a190a46010c5538199155a2a8c0ff8a0504d60a8c15089f905660244095854106fa177c07c85e50bce06c2048c21b012106861208149029609e200ac4871552007c01e825700260afc1898043154e06645508323002e3104554801f007a07ac2f68c55034e3554663837b15462a840bf82771bba2a9c15f848714320cb4198832302ea045c2ea81ff0626010c12b801302de3acc2e6869114ce17d41bf85fb1c7e18047308aad1d4213f400a4017846e19ec33f801682eb095c0da894507da00e20b7c487154e066423188070d720fa201ecaa9003e0c4c5538ddd02de00f4516826500d100f63d2801f057e2aa41898487155a249440d8df100862a9c0cc8e61154634b46aa8c410b9a3a8427e861d145a336c13288370aaa00f40dc80130122159c348837f18aa149453385ed021209ac2fd8eb31c7e0ef470280cf003621145df81ab160a298c36c854c82df2aa400f82bf0626121c0218aa70332377455181ff15421ccc05783951c7e37c46aa8c41198e0e7c6968aa715462a8468a87630332121c10082f50be61fa40b98a9f0b9a178c348809503fe1ccc0578aa9003e0afc18980431cc22ab475084fd04d63acc00a8019019e07041db8117070a0f940a0c687028105a675084fd02ae20ec0a3c0ff006e02941d78a7d072d050e6f88c4119b600f46aa8cc7075a09dc3f48d2d154e315418185ed06560d0a08acd2d084e0b041f2401d8656007418f40eb955223c415f825715f902de1aa82d88157206c0ea84b1014306ac0b340699562066415f848702160c0200ac427022a071c3438e2d0d5e17f400a405d8baa0f6a00bc25700260c4c3d180170d6625dc0fb404384c62782016caab173621aa00fc02d1556007c483856504ce01a45558aa3003e00b429889070aca22642f585e915622ab41fe87a50e4200cc01f848710ee11dc5a7805d15520664050804314ea0a1c500824b0c2e1b744d78379059e2f7417e82f10e461b92050caab003e2ab443b84de80d32a9c440809b12e500fe556891d10ee14c4483856511320ff401f806905d9010e0cc81ff090e05ba019ca53062900b655884871556007c0168877155900b6551801f00662a840168aa7011e2aaa016c5651552014412b8ab1021e2aac48385310e2e18cc12081f7015e0be417887ad03de2e743908311169e00b41f98043166100b655589070562294c01640438d7a1acc1414033803e2aac0198877155900ce00f8aa115462aac019808f154d00ce55584df14ea29c448f88391562043c48385310e2e18cc12082f909a21eb446e85eb155a2e1c074881b050e16a422c8245047e2f941fc402d94821ff405b401f803e023c555401f9556294c5558aad014221e4016887b07162ac416685fd1c5635546208cdb007a17341bf869114ce2a8c696801f1552095c2438aa7033207c462a85ed02120b8c6ee843900761804730803301562cc45f28e3f08c61f3475989d307ba206c6628ddd0bda1e942fe8c4109fa281430e86af0f7203fc1d780a5006e0f844ce85d509221f9c33e853b008500ce5ba8ab11552095c3d285fd1cc214c47508b9b178e25d4502861d0d0e145c444896d08ee237471f84dd156a1f3418a852313a614ec03680330c8a260c75940a19556294c5558aad1c5635546208cdb154634b4016801f1552095c5588487154e06640f88c550bda04243008e61014203ac0558cc51036050a075c0a115562ab42fe8e2b1aaa310466d803d0b9a0dfc3488a67154634b4016801f1552095c5588487154e06640f88c550bda04241718ddd087200ec0ff86011cc23a843438e3f0f9a274c075839b198a028c248853b07b1050e2fe8d55188200f42e6837f0d22299c1718ddd087200ec71f87cd13a60f742f68d2d1562138430f84910baa267472189ab09fa05d407f83af014a)))) (q (q (ReplayFast.packedGroup 6 0x336c0f0801f057e121c55483130086281430e801504ae004c50c85230ed2159c40d8017003634ac0e48a8d011e38b4185862705420a3c1518e3f1d4217340d385e30a8a29847308ddd0046043c071813d027e09ea011ccc500e201ac533868708721f344e9806d1d66008640386b906a2083a00dc199003609ac39f8044802b37746aa8c410b9a31542f681a70bc600dc0708a67000a000c556859d078638b42ff8aa319b6078469581c9151a12dc6f88b11021a061400f8487124a005c1858627002a008400a8cc5006e34ac00180050f4a281430e801f155a121c15f8aa90626249400b859d078637c42ff8d551a2a0f2411186d1159a25ac4b680330472146402580de80431fa46628e611d420f5c3438d55000617fc2f68c4118aa0a5c54685cd034e178c0388a67155a336c27e8a611d6610641d98023052200840c185ce806f000c00287a5140a187400f8aad090e0afc5548313124a005c551881b0196010c2a28199006a006c09589a9134e1b445ed85170a56157c2ee83530e7d005600180050f4a281430e801f155a121c15f8aa90626249400b8cdb03c216741e18e2d1546206c27e8ea1008631042e68c550bda069c2f1854514c239842ff8d5502fe043c18e836f006a34545338d2b012a088c566805d1d660f24368874712d618dc138821f0c89001600f82bf1552121c6ee80371432148c12b8399062612042f68c55188217340d385e3198e01c40868d5514ce0eec2fd8aa109fa3a840218aad000615145308e61011e0a8c14782a1002e2a8c66d8303002a38b43d1810f1a5608ac00280e300ba1ec45e78eb2802b2a84551817f0606336c00f8aa90626121c15f8ddd006e095c1cc8013090217b462a8c410b9a069c2f18cc700e204346aa8a67077617ec1bd832300862ab40cc81ff009e00f475980f7082e1ae400a4037998e2a84554801f057e0c4c243804300062ab45308df10b3a206c4928aa3060605fc08780171a2a00d401986270c6e0c2201acaa3090e06642628567015e09ac39f8b2a806734ac7308ea118aa31046aa85ed155a000c66d8add136217340d385e300e2299c54f83e5021a0eec2fd83810d0e13f42a28a610bfe062c109811913a6055c07f83af014a00dc08d89ab04b60f047168e0307d602d40b0875d0181005e55484ef03be080a00ac19705b5000e5588487002a2ab45588aa3154e00d4522801f033213140938123001a00cc05b83fb17ca06ac54a8a410006005c2b2844f155208dc3d28313007e03aa01acaa7003e2ac40cc810b00672a9c00a8ab1000628145518033148a2a52019c567006600540018a0500a900ce00a8a7516e6000c50287a5002e2ac400f8aa906260afc12b88f10e4200cc11c8b6b00c2269c10a86d08067000c3d28721006200541868a05002e2ac45518aa715520684019851914920b5c1b9889908ee20945a7866504fe1a1415683a6806718743d2896d0e0e1b4426e84e680630ff40194003954e2ac40cc8aa303fe007c550873302162aa400f8aa3002a2ac400b8aa1154e09040ff81990e6600d42b285ed1d662ab440d8015123220e43d6830d1d42355462085cd198e0e7c1bf8ddd0d22299c2fd8d1515462a84087817f002e2a9c55881ff1a5a007c5548313167e095c62a837b04ee17d40428a7511e21c8402b83030baa0d84001881b155214c411a8a53062207145a7838f05620adc02440039c5a0aac1eb8119076a05a403d813917c603e454888b50da200c40018040810b355462085cd198e0e7c3488a671bba2a8c550817f155a00545588aa7167e0dec13b85f518aa2aa400b82570bda3acc48c88391d420dfc2fd81ff1a5a007c15789fb1c5a290421c80390462045c2ea82ab07ae04641da8169008101ee2f68ddd188200e411880419aaa015c59b82e903d900d6553819903fe105c23180f703fa201c16c804106d209ac2558bb5006a05dc09c8b14802f2ac4243807b003e2ab400a8ab1154e066400b80b71036246441c82bf17ca028447b8a2c80f7005400b87a5155a246440d883909c62a9c558801f140a1874516856503320afc478801b0e421b4200bcab1090e2a8c550810f154e2ac40cc801f098a042c6ee8df11aaa3104663839f1a5a2a9c5518aa1155a00545588d150ec60b842f987e91d4209043d6810f098a06642b285cd0d22299c54f837f0bf605fc00f8aa906262cfc05780b105fa050c62a830304d617b41b08eb30802046400b8e2d07ae19a41da828d02d101a655381ff021e18245548323033203dc0fe83a3099a124c2a586b70726094a00cc0f305b1005e48c881b1072138c2988907046a294c3908b4f038a058402482b0802b2ac4553801f00322aa4189825700d2355462085cd1552007c00c81eb0bda31540d3837f1bba1a4453385fb090e095c00982bf062600540598a190a46005c3d28043154e06647308aad1a5a3a8427e8a050c3a09ac759807b090e2aa400f801904ae0afc1898aa71432005c55182410292052c147827a80f733141bd82970ab6206c00d89a9134e145c04282710a561c845a88cdb10ba01ec716814d09220172042c4ef02661ee44f4886480371aec2d24019802a2aa400f82bf0626121c5538199155a206c492801901b62f940d5899f0216021443184e3045209c429d80748033007c15f8aa90626121c55689251036) (q (ReplayFast.packedGroup 6 0x2164014835508462cbc45382ff1659010e55486070fb218945f282270b4d006655485b50fb219fc597833480232ab40018aa9004a121c551801106260afc1ac80430ed2169c132825d06a2148c40d84e310b21e1c3c584fb0052002c02086e914c2013c10380531546121c01286cd1542043c00c405385521d34138822914c20afc2438799134203e452f84930691013e53085230c7e151414f82170a2d0046555808f002101065518487154e07fc07b86cd15420bcc034403f85a6142c015401f954607fc0cc8531090e00943cc8aa90ac60fac14f801f10fa169c291834f09f600a423180f714be294c54d84930101007e3de856314c206ec1f1812e80232aac551848700062ab40128aa9154e06640ff803f002221f42d38523003e0ccc40d885909f600a4269842306ce230c079401f80062ab401284871556004443e8b75007e14c43cc8563003e167406286230622000c55585310f322aac529803702f22b8200fc003155a004455584130c1e21ec2b18aa9004a121c43e85a70a4621e45ba803f154e2a8c4c487810e5a007c17f80c511160104229856f0f0d007e2b18aab0a62188c28b803680232ab4554801104ae167401f8aad1036007c5558aa3000605e455381ff033214c4556879914a6164c50d850d08760cdc4a7837106e9010655489251662114c23180288023000c008803f01122aac2988003155a1e645298a1b02f210ec183895d08e90046001803f155a00945518aa7003e1e2c2438aa902ba07fc0cc8aab0a621e640bc80110a2a0b444ac805301720c6447982cb05922d3c4618b8f03ce03c45f1837d00ca100c55d81c30671004601f8aad1036000c0bc878b155614c401287991552164c020849d0a4614340228010803f00fc5518aab0a62000c55687991552158c00f8257029e05e44cb8029001603d41b88a53052a08943ff401f807e007c556859d000603240638aab0cee158c29887991552206c49284f508aa22944328aa1169e0ab4194827b0b7e0c9c3fe8a52803f2a8c0018aad007e2aac00f87eb0b25012e5558677132e007c005822f160e294c0de4049954e07fc1328aa703322aac29880250f322aa440d883700822a64168849d0a460114008860f0d020e744df40458206216c08f81a880832aac298822115321e641888719002100fe5518003155a00f655586770ac609942988487004a142c307801f10fa2dd417f86230a2e00de5558a5301b1007e3078285124a206c2b18aa703fe06645558531090e00943cc8aa9006e0b2c1648569007a158c55481030422179c55085a30a92007a01ec42904e2191c10483710cd603d45508029152215245614037924a2aac17f831103ca10a428c8125087d007e08f885a80232aac52985310f32104c1278a1d06961cec138400795560ac452980d4800b0c441584003800a000c556856b006e2a8406583ef037e25044b987d311d620643d2830d0c3a28140088aa3040e298400f8be10b0a2bcc53e8a75000e2a842b581bf12e600043d28aa3040e2ac401e805300e60e840798993058e27b40d182f7020900f62b58aa101960fbc0df894112e6206453089190616059a003c2e5133e26544d1895709fe254c07c803d17c600ec1388777075214ac29e87370aba001c251403d954215ac0df897310322984065894107de0b94363403b954204cc08084dd0a2100de0088ab1003e2aa40f58aa3021e00145568ab1000615ac5308011170e20e448c881b01d2138c01b800510722ab440d891909c6000c185856b14c200ec06680c9012500ee551810f000a2ab45c384fb0022081c1d080f31072206c48c84e301d2000c2b58a61003e00ec53e8a7114ea0b1c0ea80bf033600f40c9874702be196201ec005155a2ac400f80111546081c0878b8709f603cc1d08003007629f41638aa9074615ac096824f04e602741a840379612146c26384190eee14ac01e80fd01da254c4aa8487006d00f654a83ab129e252c53e80368077001441c8aad103624642718b8700062ac42b58a61003e27c415f80fd0326110c127875d0e8e146430a89a70da21ddc14c403790a21dc432a40338c3a28143d2867512da14ac29286d1071604cc0808986802300140018aad0ad6004406583ef01360e2c2c24021923a15ac53085650f0e008c40d85bb048e0c14153401180062ab4002801f156200442a2891d14c21594554881b011e0c4c101830b057e0bec55c401794c2151440d8ab90616159448e82030b3a1e1c049823b002d00460018005002223dc0fa4011803e000c0028aad155215ac010860119b62a845518ea1156217fc18180511aaa17b462a8c410b9a069c2f18cc700e2299c550817f15ba0ec408683bb05c6043c71f84fd123a159440d808f04060c2c01a8e2d1bba189c68a8d2b145600ec2ea81b70f9a0aac3338669076a2b8c0be80108043026c2a2891d14c215945c388391036003402a81930f0e2ae450187470476056a00bc63d02b61d1a008c1570236051a002cab1000a007c5548345037209940088487015a1ccc1038aa280232a841448584800b2ac400f8aa9000a0afc189848700862ab4001881b124a005c0108a6100221062011c81b14c2082a010c54514c201d45544011889e121c15f8aa901762f3c1d28010802b008455440059aaa000c2ff8c410bda00145518c55155a) (ReplayFast.packedGroup 6 0x2aa40cc800704b20fd4168800f15560b440018129155212141fa8aad0c6201042b18036801f2a8420f87a50f8e07c42bf8877062200b2003c003154604a400f84850ac2001c01e8aab154a1e942988aad037e0f3405a8a98800f000c5518129090a007c0218aa5007a1e945558003154604a4242801f0ac214c455482610ac6013410381990bde0514007842d03f21a3405682ff02da2ab440d810700520d1c2918859004600fc0158019000d010e5558aad067e158201ec003154604a4242801f007a2ab4555833f0ac100f65558aa50a62000c2428aa3154201745548261003e02b409485610ac6008c10381990bde07bc083802903d20574556881b005600f40a9852310b202a441e8048807b000c556881b007a0d6c003892513ae216201ecaa10332000c2428aab0a622aa419d846707fe117420e402b955a206c43e887b124a2164025850a80472ab440d83110712011200fcab1155a2aac00f8877120e2a940018aa302522aa4242802307ea294c06a8a1d0a62141c2b28031154218c4028802b06d60db41a88aa7127a0372011caad1556007c43b8aa90006241c1308485154604a45528059067e0d6c033815100461ff45538b2f03320be43e1401f954a2a8c00f8aab007a010c5558aad10f621f443c800302522aa424283f514a60664137804f000612140cc826f02522aa41fa826115560154556404f95420d7c44489748087023c553403d954a2a8c00f803d000604a4554848507ea2aac2988aad033209bc0158aa10f4a281400680a3005a18742a888d10a76021c3b0890d121612d44948390807b07d4553402b800612140cc826f02522aa41fa826115562ab4318805106d60db40ac8ad9127a0bfc021401f95462aac00f8aad10f621f443c8aa500062aa42ce841300562a940258aa10f4a00f2015caa70056146c0838aa08097000c2428aa500ba00f60cc8003090a2a9429885e10a1a1f0c0d280b1015e23ec3ad401f955a206c4928aa9000609842428aa302522a94555853100b20d6c03381510472008c553819900b62aac556800306b604a45548261090a054411c820d0b3a013c262801f153200f4025405b84de2a843d2800d00b610a402f8519139e06aa02fcaa515421e9455681c480b72aac092841d0c81008e556892500450166556881b000612145518aa5155614c4529805b155a2aac5528a53143a2494001848515462aa41f381d700b2008c553405b954218e43d283cd0c3a28140518b9b00b62a9c0cd854d12da14ec2f281fb121a242c13787611346092414a402387d60bbc011405980062a8c55483e7090a075c556881b124a2a945558531033209bc02e8045038a2aac556851700b101763d6879904810156318805106d60db456c893d00a901665a8805880b72ab4394842a80b310a418d405585fe00da00ecddd0039014e620878d04aa2b32027c0030916044c5548261016202bc02f835d00c608b40ca8adf049900ce552861d0f4a2814023883900661ee2023caa50c3a19d45e3896d0a561b3a020c00306da0dac2428aa9009a2eda01cc7cb14ba0f12006c4dd001900ae22a89728023046c3f0819c801b179c2d1400b8f9a04642fe83be80072a94001801114f62ab4005800d0ad600ac1f780390d0603b44af80548073000c0088730801b000c0088a7b001a2a8402d400d954e002c55483f300062ab40088aa3001a2ac42b8879900821a043418257008e1bcc54c832f131607640c6803914260aea023caa91546003412b8ae707e62ac40ff819107ee0cbc01c4041800600443984039978a0b9a006cab1170e035c19f8029009e2aaa005c00b00062ab4008800d0072014c55881eb155100e62b5802b07de29ec5ef829f04da145c44187d2804f15c4292888506990036553800b1546014c001801114f62ab455488391232206c5b1808b13120c4c550894104ae00340b5802910ca0ab43d182390e1203b454c8190801b002c5548053155a00440018a7b107226242b889190626020c520808b04ae10cc5b18aa10072250447f8903001a0cfc55880d710362a9c55187990772009c0cd86f30eea2a6407681d9160e1c244ad895d129a0a740e986bb04a2011c2a681af06e212b2013c00b1552014c5568011000629ec41c89890626020c520808b04ae10cc5b18aa1001a2b9c40d8aa715462ac40c881ff01da2c6c11c80010502009c1568029155d002e5518003002229ec5568799170e20e448c881b0106022c005898909c6250402086e905160c2c28e86f712b625740e74041955a0044558800310722a8c5c380290082027c5b18aa100a603a427d8068808300440018aad00821ba402c4041955a00440018aa3170e20e402980e9005213ec5588aa703322ab45588003004a0102029c00300222ab419f8aaa80230044558404f833211c201bcaab00862dd45558a53077214c43cc862306221c8428f80370a2e17ac15886d103a61a5445e404387722aac29887990c460c44390851f0a0e17ac15888cf117900663cc8aab0a62206c0298aa71552010c30786f1085200640cf80a70931010e40d8aa7009e066c3798a9915362f94285800108c606ac021404f954e006413a80a70a16013a00cc6071552229c00c405382060c445108ae504ca217c08f81310cc5013e40d8aa7155614c43cc8aa90c0e1f641a3852309c6))) (q (q (ReplayFast.packedGroup 6 0xa4338801502222712008c00f154e000c0bd8aa303fe015c0068003078e003c0088006802b2ab456b89a9177d0046554800304b20c4c028843300de1422006c00b0022003c5568aa50ad6000c554809b154618c455081bf12e5000655087a503fe000c094800d0bce1ee4292803b0ce22f741c58be3016200040788ad8802300445568007154e06642588aa90006003c0058aa51036246400a87a50c3a2a8c3188a0503fe20e41c1815510ca04cc00c82c6802b2aa4001800f154218c45514011800e0754553400f8016003c5538015154a1874008800306ca2ab4552856b140a032c00e8b09003600cc4a985a08023000c008812915450046005800f154e2a9400a87a50006032c0088a05155a246440d883909c6011c5b1856b002e002c0078aa7002a00445028aad1232206c41c84e3008e2e1c27d830b14c2059c4438bd113920e8200bcb091046034c551895301f20bdc10380ed02e2066c0f1813b037d00465568839154a00442b58016802b2a940078aa700162a8400a801d955a000c1b28aa3170e20e400880290082008200acaad001624640018aa1023a2aa440d8015154620e442c84fb009a081c0078aa7000e007412f83cf06a2124c16380f9074227aa00ecaad1036002c48c80031542047455483e7002a2a8c41c886309c6003c553880901a60a44103885913d60a4c0bb854b0db6001c00e801515462a9410380ad1009007617b87e3033604dc4e34015954a003c553800b10722ab42b5801700231eac186400f8006003c1ea80030022003c1b6836b001600545b18232802b2a8c0ff800b0aca2a9400180110c3a1e94007836503322ab448c881b003a007c014884905ba00540908859106a08f45df821d10d2219c226401f801e000c551836b06da26ca00ecaad1232206c41c84e2802b2ab448c881b154a149400a86f3031e0ce2008c003001e0f4c0088aa0802b2ab400180270ab214dc3ed40118006047455481990016003c1b28aad1232206c0038aa5170e20e407483cb09f6138c55184f103fe00a40bb81e306fa04dc07c87e30fb60a442a5400f80060054502800f000e2a9430e87a503322ab4258800b1232206c5c3883909f6040451f81ab0dc209c429582c70156063c443801080372ab440d8bed01fa225200ccaad1232206c55286e1133e26a40b1818f04e2221c295801197661532007c1990016004400740158332002c550800f00232ab448c80031036099442c84fb000e12c41e78aa3147e07fc0178382801f06640058003023a2ab400384b1154a2aa45c3883909f603a45518a3f03fe00a41c181ab0c12078c14982b7026e1f8a005c007154a2ab40018aa90f2a039c1308313057e159c05880af15261424291800b0f4a187400780151552001c001800f057e09841cc83130902002c55680e7004a02c4057850915262a940cc8197002100565538a610a8a2a8c3188a05002a004c02385190b5e277c17b8351039a1b44115824304d2266414d8b80802704041624011800614245d9897504720664001850915520984551812908221c7c0ff88a10a262184032829b17c603c44ee400f954a001c55483130006098415f8a930a46039c2b38795001e2a9c101800b0f4a02c40578509140a2ab440d80470a3216bc4ef865d05ee0d44069822b074a09a2007c0051c5a2ab40038aa90006039c0128d551882173468a80990f2a31542f681a70fbe299c0078cc506f62a9400580970ab612dc05880af0a12066415f8bb31036025430e831304c22a4c29185671cc213f47508a05178e072c00d8eb31c7e34b41c382f519b61a1c02986af01a2046472189d3107603ec24680a5026a3b1c3f0801d0579003e0038aa90006039c05880af0a122ab40cc82bf032e2a945d9800b062609845498025023a0c8c19d81f712ea02f457582390f45002e0038aa90006039c05880af0a122a8419d800b08222a8a005c003000e2aa40738aa104c20c4c15f8a930a46159c3ca8aa5155a206c0088aad1036001c554800301ce00946aa8c410b9a345404c879518aa17b40d387df012a37c41898261057e2a4c05880af0a122a8419d80bd064604746638a671cc213f475080051c5a06640fb8197096226340e58b5b006a1b8471f8d2d030212dc1c386870d5e2a8c18183ff136203440d6800b001d00465538aa30406041c0778b4b13d600e406989a513461cdc17b82a711aa111a007ce4313a626ac00840058006122c5588003000a04a45514005801e001455481eb000d003e556800f1232206c0028877015a20e419f84e308fe2a9c530830b148d00165588003000a04a45514005954a00140078565120e28f4554800304c2001c0098030800b001c556800f10ee2aa4001890704c22a8408e80130aca2474552853100320014556854507d60bac1584005954e066400282bf1542000c55480b1015e14244f18357067500160ee8749000900662b28aad123a000c4eb89d5055d004e0018aa9046e0392007cab1000e2aa4001826100260d6405885090ace0afc0078019154a2ab440d861d0f4a14c452983cd0a9a2d1c33e816500610066046823703a20542007caa11562000c08e8aa907ce001c130801306b20afc05885090a4e018c11582d506a2278a003cab1155a001c5538a611556206c3824007803e2a8c0018129090a2a945558531155a) (ReplayFast.packedGroup 3 0x2aa40f580068003002c5568aa50002000c00683651552003c12c891d0aca004455087a50c3a28140098aa10f4a1594556891d0ad6298400183c7037e032c127894107de206432685330fa60b9411c81890641004600580010006003c006836515462aa40948aad0aca0db41b58051127a0d440ed8a8480032a9c0cc8003001a0db41b58aa9001e09640038aa507aa0f1c1e58aa303fe0044550861d0002264c2528bdd172212545a78187126a27445c782a507f601fa000c011154228140038aa51552000c30e8aa71546002c00683d50aca0f1c0cc836d06d60d940078259155a24740008aa1140a2aa430e83131366)) (q (ReplayFast.packedGroup 2 0x140f98aa2800b2aa40018261155a0014554800300020d6c55181291072002c552856b000e113c4e78465155a206c594809b05710016001800106b6001c5548237089e0f7c002879501ce098418982bf015e2a4c16f8077154601f403c8b7d0682103c19e400b954e066400080070952000a000c001001e) (ReplayFast.packedGroup 0 0x552800100122a8a000c00309162ac40008aa90006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x448a40000900000004000a000000000000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x448a40000900000004000a000000000000000084000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x448a40000900000004000a000000000000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 157, 159, 174, 204, 207, 226, 229, 231, 235, 238, 242] 0x448a40000900000004000a000000000000000084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 119 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j7.mp hpred)
