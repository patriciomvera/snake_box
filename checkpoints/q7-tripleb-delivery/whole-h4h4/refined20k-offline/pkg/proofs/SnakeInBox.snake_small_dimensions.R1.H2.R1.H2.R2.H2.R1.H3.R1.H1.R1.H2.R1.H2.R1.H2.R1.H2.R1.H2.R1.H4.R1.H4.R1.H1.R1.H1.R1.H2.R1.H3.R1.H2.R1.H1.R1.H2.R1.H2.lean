import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021842c851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2844f81f) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c63867)) (.fork (leaf 0x1021f43d86d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c428831) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224446889) (leaf 0x144858))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe35bf37c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d61ec3786b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227448821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d638c658ab)) (.fork (leaf 0x13a2444688b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x124898)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21dc39867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xf05d9256)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ce19c31827) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844f89d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x122814)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf61cc31833) (leaf 0x1378be))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de3ac738e3)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1298a2)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2b452825) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x10e18d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12689c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x128649276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5)) (.fork (leaf 0x1422744681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf85e925a)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235469895)) (.fork (leaf 0xe61ac31843) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x15222414809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xcbd9031e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61d439863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16625c49883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe65c5388)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdbdb024a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021e43a869) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xbcd722e2)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023fc778df)) (.fork (leaf 0x1722644a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3646b857)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf616c1d81b)) (.fork (leaf 0x14227c48821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1922a444809) (leaf 0x140850))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x123896)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023846f8a1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11a804)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e2644b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xecdd2254)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3946686d)) (.fork (leaf 0x10d18f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3585b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc4581300)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xfbdf025c)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c698c3)) (.fork (leaf 0xd619c31843) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc9d8c240)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da394668c5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a228448889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x128820)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x104139) (leaf 0xf61cc1d833)) (.fork (leaf 0x15629c51883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd95ab248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb9d6c236)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x110a1f)) (.fork (leaf 0x1422644b889) (leaf 0x148860))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf25dd256)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd1d9c244)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x116a2b)) (.fork (leaf 0x1e61cc31833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb1d5c2b6)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeadce252)) (leaf 0x1111c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110619430))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e23c4580f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x4e01c)) (.fork (leaf 0x17a2744681d) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12e8ac)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 6 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10c163) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043c871) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xcdd94242)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1622b45588d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe75c738c)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be3746d8cb)) (.fork (leaf 0xe21b42682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x142854))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdcdb224a)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e42c839) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d88a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023f460881)) (.fork (leaf 0x1b22e44c889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12d82a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d61b435863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844e899) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15623c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd5da4246)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xee5d53a8)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x108a0f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722a452889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x12223c46889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe25bd24e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3a473867)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc658523e)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2844f897) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf23e2)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c698c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x102131) (leaf 0x11620c05803)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021f43a86d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x120810)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224446889) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe45c124e)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15629451883) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d638c5586b)) (.fork (leaf 0x19a2444688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd85a9248)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb8d6a236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4b817) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf15db256)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ce1bc33847) (leaf 0x131832))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e821) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x18628c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd0d9a244)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb0d5a2b2)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe9dcc252)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023f44087d)) (.fork (leaf 0x10f1a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1da3ac668ad)) (.fork (leaf 0x11518d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdf5b724c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11e80c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7)) (.fork (leaf 0x17a2744a88d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf95eb25a)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 16 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa34c62895)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x13466127c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x121892)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1622b4558a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe6dc638a)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23646a859)) (.fork (leaf 0xda1ac2682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xde1ac2784b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15a2744680d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdc5b124a)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e434859) (leaf 0x125e44486))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbdd742e6)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722844c889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be35c698c7)) (.fork (leaf 0xde1b435863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15623445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd4da2246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846c8a1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb4d62234)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xeddd4254)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11218f) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12781e)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11f80e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x6604c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfc5f13e0)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b2354698c5)) (.fork (leaf 0xe619c31843) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1de39c63867)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xcad8e240)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12e25449883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe5dc4250)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b43584d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xbe15c27847)) (.fork (leaf 0x1c62cc51883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12589a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x106a0b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbbd702de)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b22644b889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a433849) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb2d5e2ba)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12a824)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe05b924c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5602c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfb5ef25c)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4e899) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14622c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xced96242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac728e3)) (leaf 0x17a2b4558a5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe7dc838e)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c698cb)) (.fork (leaf 0x1da1b42682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdd5b324a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbfd782ee)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c470881)) (.fork (leaf 0x1422744a88d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf75e725a)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c63897)) (.fork (leaf 0x1d61b43584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822844e891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1962ac45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12b826)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c436851) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d22c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023c4778d1)) (.fork (leaf 0x16224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe2dbe37a)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3a473867)) (.fork (leaf 0x104a07) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc758723e)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2844f88f) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12f8ae)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635c69893)) (.fork (leaf 0x1021842c821) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021f43d83d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc8589310)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114621440))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762b4558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe3dc037e)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1622b41882d)) (.fork (leaf 0x14e29451883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2444688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd7da8248)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb8569236)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xf0dda256)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ce1dc37867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844f89d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c728c9)) (.fork (leaf 0x18624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x122894)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc738e3)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe95cb252)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21bc2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e440879)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10f18d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdedb624c)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc157b2f4)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x85)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf8dea25a)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba354698c5)) (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x19222424809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043f87d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x121812)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61d439853) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xe6dc6250)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43582d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1d639c71863)) (.fork (leaf 0x1021e43a859) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbd5732e4)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b22644a889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf4de2258)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee3646b857)) (.fork (leaf 0x107169) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1422741081d)) (.fork (leaf 0x1822844f821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3ac658ab)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd45a1246)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023846e8a1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb4561234)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2644b893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xed5d3254)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1de1bc2782f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722a453889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3945686d)) (.fork (leaf 0x11018f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5d03a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xfbdf03de)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c69893)) (.fork (leaf 0xd619c31823) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61d439863) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762b45582b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1288a0)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133836))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x20230440841)) (.fork (leaf 0x1662ac51883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd9dac248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba56d236)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722644b889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12c828)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4c821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd259d338)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb255d2b8)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2744a815) (leaf 0x14685c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xeb5cf252)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdfdb836e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13c848))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x4f01e)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfadee25c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235462895)) (.fork (leaf 0x1ce1a433863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xda1341680d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda17426845) (leaf 0xce595242)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc31853) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c728e3)) (.fork (leaf 0x1da2c4568ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2744a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe7dc8250)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b42682d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x20238440861)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdcdb2362)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbf57723a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023e460881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12d8aa)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x620bc1682b)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19623c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6565234)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xeedd63aa)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021c437851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d22a452889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x114a27)) (.fork (leaf 0x14224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe2dbe24e)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x102a03) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc6d8623e)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2844f897) (leaf 0x14b866))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12f82e)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 17 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c69893)) (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x760d419823) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1c23746a8cd)) (.fork (leaf 0xee1d439863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762b45588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe45c1380)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xea1cc1a833)) (.fork (leaf 0x16629451883) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d632c5586b)) (.fork (leaf 0x15a2744688b) (leaf 0x141852))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd8daa248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d639471863)) (.fork (leaf 0xee1cc33857) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb956b236)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x10ea1b)) (.fork (leaf 0x13225c4a889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf1ddc256)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce19c23827) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844f899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c72869)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd159b244)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1141df)) (.fork (leaf 0x1e61ec39853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb155b2b4)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xea5cd252)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xde1ac3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1161a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2444788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdf5b736c)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e88c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x87)) (.fork (leaf 0x17a2744a81d) (leaf 0x14a864))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12e82c)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea35469895)) (.fork (leaf 0x103163) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x720d419825) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f861) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xcd593242)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x17a2c4568ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe75c7250)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x1da1b43584d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744680d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e434839) (leaf 0x126645274))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d80a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2023fc60881)) (.fork (leaf 0x1b22844c889) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844e899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19623445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd55a3246)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb5563234)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xee5d5254)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0x10716f) (leaf 0x13583a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x11318f) (leaf 0x145683504))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12789e)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11f88e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x79072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfcdf225c)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe619c31823) (leaf 0x130830))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1322240c809)) (.fork (leaf 0x1be27c4781f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de39c53867)) (.fork (leaf 0x1021fc3783f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xcb58f240)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3546685d)) (.fork (leaf 0xea1cc31853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16625449883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe65c5250)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b43582d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xa213c2684b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021e43b839) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbc5712e0)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf3de0258)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21a433829) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844f891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de3b4758cb)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x123816)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023846f8d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb355f2bc)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23dc738b7)) (.fork (leaf 0x115195) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12a8a4)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da394668ad)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x144681286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe05b9370)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc3d802fe)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfb5ef3dc)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba35462895)) (.fork (leaf 0x1ce19c31847) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227c4e891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x18622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xcf597242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61cc31853) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc728e3)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x129822)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21bc3584f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12681c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc05792f0)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x20238460881)) (.fork (leaf 0x1ba2844e88d) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf7de825a)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be35c63857)) (.fork (leaf 0x1d61bc35863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c22844e891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11b806)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x112a23)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12b8a6)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021c434831) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1d22e454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe35bf24e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c638a7)) (.fork (leaf 0x10817b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc758730c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2844f88f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfe5f525e)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18f431f8a0287eb2494490891f124605ec31b863914050fa670789271c210f86429885702f50f7e4f9829902fe0c721ecc59d0bd90f5e4f7838d08d60dcc1a381d9014a021c0bc43d18dc21b7c1dcc7bd02ed0ede4fa87bc876b2344467817687573054615426784ce27ca1d2c6570c9d06ce72181b31c890e566aa8d68872337240d48dca870b39941c2438f8532045a1c6c46b06950dae1b58e6e870b0dac73643839242247c501437f896e291c256426993e609a45228264806300c44fa87c086eb196c0bd437393de11ac18d436b9cd2070473543698dda1bac0bb43678dd21b9c0bb436593d21d442f643618d12253a0f1c1e313dd0d160a2817a865727a43a8832a868709a44f9426584ca27ca1a0c6e313ed0cee0e084da84df27cc14c826e866f09bc4f94333896227da195c9e9110617b2172c2eb05ca05d2177c2f505dd0c964ce8984864727cc13d820b04d50c860d086550d0a193a18ec26f149209a218dc1dd13dd0c662f889e8860b211c182431790f621cc501430986f60df40ba430782b620a4182c84902f50c0e2fa89e885df0bbc0ba430186f20ddc0ba415b904a056c41442ed87da0fe4171c7e910d50b861aa835b02f10b7e7458e9a8443088466342dd8442331216dc22119850b661108cc085af088465f41d783ae2f5a16ac1d717a90b4e0eb8bd2858f075c5e842b983ae2f3a104c20917910ade1048bc6856b08245e242b384122f0a158c2091781085e10b8baa855f085c5d442ad842e2e9a154c21717490a9e10b8ba2854b002c5cd421984322d22151c219168d0a7e10c8b44853b08645a14105820a2ca2109c21316310a1e1098b16842b085458541fd842a2c220f8cafb03e207f4576427783e22ba212ec9e70f4909364f1855a84930fc4089424786e605d2114c62d0c5e280a113c797124623aa111ccdd05a2337a110ccbb000232f210fc1d913dd058e4f2820702c5087602e89ee84372c842d58b22842f2e7c0d08ba084132ef45df82078ce227c2101cbad14722eba0fdcbd917b606660cc89ee83af2f2c0d38bcc83a32e2c5c48b5f14662d82005cb4d0016081410c8b8503a22ce45a48b59001608640828b8503a22e1c5b68b6f16be2d845aa8b4704362cda0e8cb77165e28a4598400b843a087c10c8b4b040a2cf410b8b2d04262c7c10481d703f6080c10381d100163a6474b8aae8017002c55e41d183a22b2a103c20715a9080e1018ae283f707ec57941d783ae2c0a104c2091621087e5a68b5c843b0864102810516e22dcc5af8b61169a2d645a48b3b04372ca45908a25164507c60f88ad7030e2b620f8c1f115b5086659f81a31681081608282171655041610c821b040a07f40f88afd15fe2bdc5758aed15ce2b6c0828ad884370854586421984262c6a10bc217042a0824587421784262c7210acb0500062c1a109cb13033a2c52104c1d7040a2c020ebc1fb03ae2bc20fdc20303f62b82101c20704062b4a103c20704123a5c74a8aac8413002c55d420783a22b22102c1d703fa2bba0ebc1fb03ae2b7a0fdc20303f62b42101c203040a3a547498aaa840b002c55c420383a22b1a0fec1d703e22b720ebc1fb03ae2b3a0fdc1fb03fa3a4c7488aa883fb002c55b41fb83a22b120f8c1d7159a07c40fd8e8f1d1a2a920fdc00b156507c60e88ac083af075c0f88e911d1e2a9a0f8c00b1569075e56181d193ca2afa005c9e1156100260048a67001507260048a65001507060048a63001506ce0048a61001506a60048a5b0015001e0048a4b001500160028a13000d069e0028a11000d068e0028a0f000d000e0028a0d000d00060008a0b000506860008a09000506760008a070005061e0008a05000505ee4f389e313fd05e64f289e113f905de4f189e713f505d64f089e513f105ce00589df001105c600589dd001105be00589db001105b600589d9001105ae00589d7001105a64e6800a82cb22d4005415b8f66001a0acc7af000d05363c38002829719ec00341498c8e000a0a3c645000505162eb80068287173c00341418b9a001a09fc5c7000d04f62c780028277162400341398b0e001a09bc585000d04d62c08006821314f400141078a6a000a082c5330005040e0038531000903f6003852f000903ce003852d000903c6003852b000903b60038529000903a600385270009039e00185250001039600185210001038e001851d0001037e001851b00010376287800881b7142c00440d98a12002206bc5010011035623e800881a711ec00440b188020022057c3ff001102b616e800481570b6c00240a985b20012053c2d70009029616a800481470b4c00240a1856e000204fc2b500010276159800081370ac40004099855e0002046c2ad0001022e0bc8004811305d4002408782e20012041c16f000901de0a6800080eb05240004073828a0002038c143000101b6057800480d702b4002406981560012033c0a900090196053800480c70294002406181460012025c0a10009012604f800480670274002402f80ee0002016c06d000900a60358004804f01a4002402580520002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8621b5ce6706d5110e72b84428a2b395422144839ca6120a289ce51090506ce71681b28a2338ac0d9443d9c5210f2224ce2708790b7671182dc85b736e416d42d99b6e0b621c8cdb5072211246e1439187223742287cd6f0a1b356c285cd4b0a1334d4283cd1f08cf088c68542c799b20b1a229ccdb058d0ad666b82b48567334c159444f999e0aa2111c2d7089e114c666822319c1114e2298cee889f113c67e4221993a088214ecc9b05390a1e64b828688af324c13b42d78a0a0b5c22b8c9108ce328a22bc4571961141663d850398ca140662784fb987213be61484ed98260ae65ff82b183f62faa153cb8f03f907ee22381fb05720ac45d88b8d054d07ee0fd8bdc888f2de416fcb4f16c5017e573805e85472b9402f421985be08641518e808433086474442df85be111c1518e7e888f086474341b3836639042238e36836706cc725443d887a38fc2238e34887b06cc72442dd85ba38f42238e3285bb06cc72342db85b611246e342db8722375216cc2d90892371216cc3911ba50b4e16984491b810b4e1c88dce858f0b1c169822319d10b4e2298cf6858f113c68242b5856a0b1c1118ce6858f114c67a42b5889e340a159c2b3056a088c67242b588a633ca159c44f1a010aa615482b30446338a159c45319e10aa62278cfe84430884154846719550aa622b8cb8853b0b7414e846719510a7622b8cb6850f0b6c1438467194d0a1e22b8cb484ef0b6413b8467194909de22b8cb28437086c1698215176a0ad210dc1fb17c107f60fe82c705660aa45d941fd83f62f7a02fc29d087a086c14381fd04ee017a275c555008627a2273cdad10fe36aa232cd811b0610c423244e3833a16642c94435833a16842c94079833a01fc03c43f9800210d21d2c1a107490fd648f892107f20fd226dc3d913d10e760ce859286070e8c513839c84d727a42f78a6f060506ee4f98267147e09aa0dcc9ed037228dc0dd44b5896a27da256c4ad13ed001e003877e89b31afc4f641c1838227120e4c1c90a0d135e2f689e889ab17bc4f444d38e7a27ca268c73913e50aee00082ba829f06840a7440583521012267c1a70d0113360ce807881eb03d44f440ff81fe27a207bc0f713d103e607c89e886530ca44fa44cb830e00aa0efc1df13dd0c9e19389f483b7076c4f741bf837e27b2264c1b913d901be001806e836b06d44f641bd837a27b2260c1a10c9d0aae00382aa86630cc44fa432f865e27d225fc7cd13e912e635b89ec896f07244e7400980122752259c98313ed12c639f89f2895f26344fb44ab931227da254c98513ed128e25789f684db09b44f9431d863a27ca24fc19d0b250ab639d89f2853f1cdc4f9404580121442021c045008627d42ac89ec842b0ab414f8b9317162e2424f829f172607445c48b8b172a18945bb8b7b16ca2d3410a449f93d204a214fc29f093e128c14f8b4d042a2d9c5a7829d087a086c14381fd00be09dc5728a1915cd128e14f8b6116ca2d3410a449f96be2d945a6821485ff323c20f8c8c836f06dc4f642f985f20bfc0ba449b93ee26cc371836e8927032c063817489232a3c435448f868e0d2c1618489805205e2242c94f1521017e02f8af88887110c72f44838886397214fc29f1701086e10d8b24887b10f4599448192ea253a23fce3912f238ea1aecd3106ba34ca23ecc610e2a318a23dcd811096360a236cc610e36318a1fbc2a107ee11a6308811488cf32841508c9e88cb213c50144618dfe27c2196c32d13e9117e4f480f7145603d2039c9f50662285c196407180e601c410f4459819a13d413841e183c227ba18bc31710d503ee4f480ff142e03ea1bfc9f3031a09e4136436d88d6060c22542a58d0a1a340bb42a1854227ba10bc37f13ed08260c68266840b1a3c348817682af055c33089ec84071fdc3f9817683af045c513811c820b34c41b68d328017080c22c81d70412084c5dd821700162d340828b55054a07445b4400b854a07441028b6d1706002c5ce445983f62f92101cbf917ee11645f3820317d111661098bb7056e0b54157c1fb17c5084e1578459053e2e0c109820516dd11665cc829f16fe2ddc5cb8b8b146a2e2214fc21316d62d3410ac1f116a1084e0f8810516ad07c614f845908be084c10a805f03e1117e10d8b2688b310f459a405f93de2bdc02f8af488af32b40038cae88a733ac0028cec889f33e43e544499b760fcc6de4447888e38c44b88e2e888f27d42238e2f12e638c2223c9ed1c5e117471844439cb610a472c42a39cf6072473e42199d0600247424205820a2d6c10c843d040a2ce2082c2a30886086c0824443887a2cda10dcb21043627a40428b2283f72f640fd89f30d262f6a21fc08110fa27a2028c9ef03d2014418d424598c20914631443d965e025c598443997122e2c320863b02f509fe646827f191d07764fa87c283b327bc0ec808703b910d616482f9057510ce4758a8b11d910c66c088551b050dbe4fb8983152a262a123c36f048d10be019804b045910b625989f6814f0e64053839e88571ae44f6419983321a2c4f94429933612fc4fb44238c3e05ea20fc755051a27b220ec44d08a2280220dc5f313d110664f68183081727b40aa81e5037910262f5829101f5100e05d80bf02e91006209841102e90ffe1f9835087fb1f743f3817a87f720a4545882a87f3)) (q (ReplayFast.packedGroup 6 0x35450045f793e60a842fb8586865727a42a9832a8c1f22ec4d8898e8c1b0544305c15d029d108e08b8049022503e607b806301f1049e30e8422824b04940938a008bb70a9c09445cd9b46151416c85510bfa0dac6f985dd1c0e0e1470c84490a2516660d3817a89cf1734413447f80be176a151c47f09ce0a8c6a08d531a76166210ac05f17fa27bc4f68be90b7208546028c188b8f017c2e3459188fe1642288c47f0a2114fe273853e85a70a8c27382d285bb11fc16e439189ce0e4228bc05f0a2d113e2d0844e8447017c2d080430446349a159c5a1056511e602f804308f2320a15ac5a1056914a62d085288437017c10d460580be0852109c05f04251426021805f0b421422154c05f0b42010c154444780be010c223447780be010c23b44678086168402f846684ef010c02f85a104ee35320fdc04300be07ea301c04300be11e463e42b980be010c15c42b180be010c15842a780be010c15341d180be010c0e8451f8016147a28ec00b0a390b5e02f85a100860b5a2a8c47f0aa106ce23f81b28a2b11fc28a443d88fe10f2224c47f0891150e15185428a830a8c2a042d989ce0b6216dc4e71b520b6a2ffc2a31bc117f61518de2859b0b341cc45fb832206540ba433793e609b4518833689b325544ad8a02885727b426c8a7508550ebe630824318c50e9e1d383af140117e64fb86e3136a12ca2fbc6e313e117d64f9827b037517ce5c58625171117c60ab865f046517be45d857311d917b61f48e188bd71e640bd45e98086017c5fe82b88bcf0d5c1ac8a008bcb0b8416283508bc7347469f8d410bc30d746928d071a21177e69d8d3d06ba341c283451b86d6144c1c285dc83e31dbc37081f08017017c28d85df17f6155c2ed800a8bbf086c00545578b722f9a151cdd711a6376202fcbad02ae2eba021c04300be13ac151404393da177c02f804313d2155c15145df93ea0a8c023805e8bbb39e410c45db842a084a2ecc5bd093d175e0c580348bab3474692458f93e602dc2c745d3936623344c74129971604a45c4415982b22462190c177076a19bc19045d180b200d22e7c8c1131d00d601a84ca8b9b29bc416404f8062013c265439d8b7a0e72134c9f3032e0a6413445cb8072132a03dc09100f505660ac89108b3335446b38d790b310d8e1b1817883ef303c0fb8c108b93318438f8c6288c3306c0fecbfd09dd07c62de846083a307c40e881fc8b8f2ff410d89ef183a307c2dc8c0517ce0852021c2a30086017a2e2cd3b0b7f344469245bb981e1b1460845b9981e07b460845b79b020ecc6c145b59bde380a2d8cc37187d0f86630872318c505066c083e11b0504fe0a0813f1051052e3cd895d029516be09982aa85ef0bf417b8174868727cc140817f0685166629e855b0a7e368c2a082d90b3116b614c81128b5735942d3cd791b1d01ee03d84cc8b4333243ce8cca8b3706740ba40c180b603022ccc5451bc616442cacdf30b27381c70c45918aa211241b58513055e0e1416a458f93e60a041ef458d8e2205ea2c5cc3f18a9052e473814b11dd04ee3cd89a9104904de09d813709a9162643b88850705161e14f8a7b09a5161620f827909a5160e4f483f50ae61534135458187d602e41e6416182a605840a7457f82a605f40a745598b3e26a42ac457d8d060e922acc79b0ab115ee4f4887d0b4a18743a883188af322f445f81768aef1d242bac6890e8115ce491892502f515c62d589e88adf27b40f4856d807e06e2060c03501820604265456b82fe061414f429385020a4c2694569881e10340ba4567836a28ec0db456583ca07a40bc456193da0a240a981b68abf27dc4cb88c10951157601b819b0995156e6c88d751ab235822acc879104915566f58e0485a737746d882d28a33361c6cd42d785ae35da287cd5d1aed14366ae8d708a1734dc6a6450984463482283cd0d1a41115e6868d26889f115c227450598ce31f2281cc671905111e2238c508a0330ec62844fd9876315a15cc2b9185513ee5f68c0683f707ec60044ef97da3002276c4670a1e3622233c2d70a1a35ca16bc2a90a16357a154c2770a12353a13bc2770a0e34e213bc22308ce348a111c22304ee0aa416b8cd08447088c687427789da09dc2828c9489db11e42818c7e88f311dc2808c6888ef111c27d8c52888f111c2778c3c888f0ae42768c2c85730ac415c8c16856307ec1588c0283f70a9c0fd8bee8057003c006818700b20b94015444393921e9a16fc47908ed059e27e816683e307c428c41fd83e22dec0fe844717210a9e0f882a705be2df20d9c1b30885144628884428a2b06cc28a45518a2214522a7ce0d1c3d152e7058e1e8a93383470e45459c1638722a1cde51bf115066f28df68a7f369c16d453d9afe365229dcd7d1b2914e66bf8d928a6f35f46c945359aaa35aa299cd571ad514c66ab8d688a5f34b46a1452d9a5e350a295cd2f1a8914a61638d1888a7114c68d422199120882293cc8b0441149662f8c728a473174639452198be31d228fcc33188d147661a8c488017002c611451b8016308228ccb7b054d07c628c81f116a514665a78b66843339cc10c42d59ce2086215bce731ced0abe7388e768427084c605421b84263022005c2130016303210ac21b17e1084e28c82af05aa0adc10a82131771146610d8bf48a2f086c5f942199cea) (ReplayFast.packedGroup 6 0x47463c8c37184a2d342a780fb00c603bc15385c71862310c28b806904f22f9c27d8461185e30fc62d8639190a0a7415a8d151a5234fc1d7851f0a4a0884294852f0ff235246a9853304f627a4024806b1c42379c6cb84a71c9e0e2443e886a84ab108c1f9887d10d503ee017806501f6093c2ed825500ba27ba12ac25505fe054c18080c885ff2f9c1cd89e9016d0956252848d005e093c0258255022a02dc1f982ff13d1045e6b18d7b1b1e368c31040fb81f601744f740fb805e03ec13d89e9049629643fc811714b200bc27987c113ea0d7468e8d09094a123424b87c90f8e047463c8c2501f609e45f38b4d04f62d7c3fc89e91c4239846cb84a71c9e0f9413f8c370b8e30c4621854f054e181427d8461185e30fc62d8639190a0a7415a8d151a5234fc1d7851f0a4a0884294852f0ff235246a985331bce22746b685b70a6e356429f8d650a8235e46c78da305b217f46f9842f0bfe0e446cf8d8b1aea35846a88d3b1a4a34441598287190231ac6258c5487cb21f44354117822e0fcc43e886a81f71294246802f0f8227d402580fb07ca01744f743e585fe0fcc2f6811e871336041c4439b9a3a296401784f30f8227d41ae8d09094a123424b87c90f8e047463c827f075e309461b851f0b8e30c46218525044214a429785170cca36040258e211bce1fe46a48d97094e393c27d8461185e30fc62d8639190a0a7415a8d151a5234fc6a9853305fe0e261f9889d1ada14dc6ac853f1aca15041f4839a85ff29643fc887d10d506c643e886a823b098c12c825300d203ec02589f10bba1dbc08c8a1f0239012e019804b045d03ee4f4808101f500be4f9866b13e200bc14f867681b7362c038c5ff1b3e0e42017c27f18ee0ebc61b84a5184a06c45f385c71862310c24684970cd627cc2e68755189631646378c85053a0ad45a6854f0ea22d84153860509f611846178c3f18aa31ac64082870566345c4f8876f16ee17a42808505089e344c6958a5905fe019432887f9083e08bc02589ef0cf621fc22f860708ae350428f85250442114c2958d491aa614cc1508239048227a46c08de702ae39846cb84a71c9e017408a83f701b60e241f284910a6e27d46ac853f06ba35942a08d3b1af235446c78d611b4635d416c8d8b0bfa367c6f983910bfe10bc71084dd08d6107449a84b900e20264017467b90d601741fb45cd93e60ab42688a8513e106c625280650cd619444f9848d02a628dc0d8806913e208bc025867914b21fe44f4845f01fe21fc316886b00020fcc3e485cc8cf31d4432a465193e6020432889e885ff019c17f46778f921f1c204462185b217f46f9842f0bfe0e443108d9e8cd71a244f941f9981e07e4608438f80ba0e3a332c06700da08ba034c06300d208ba328c7510cd5106e4f4831914d2106a2f6c29913dd1776344875108121d022e6c9f30812161c1508664873736047308d6d073635e41678d8f1bf6173225cc9f50f96179c19844098dc21b7c0bb402f89d600dc25c8175005e102217fc9f300da0bfa20fc9f300d20bfe117841f0cd503be5af8b6100d203bc117427f85fe09fc4f9454f97162e24096442f9bce37bc704854f0aa20dac2ee83850a2617b4224406580ca27cc252848d0c8e10bc328867704f629643fc824f049627a433c887d10d519e61f9811e80cb1294246864700ca094c4f689f10c8e1a24333465180c6194233bc05d13dd19d64d184b68ccf27cc20f8655855a2a1426846219b163564287460790f2342228cc51905a50e261c48d6c8b0b0fc402e811a80cb12942468a5900ca1fe424889f50caa21aa084c9f30f8e1f2433881770dbe1342032c4a5091a10bc1f987f90212018c032823104f20a342c2867313e116160328231051a09e4335867113e50426252848d045608b403489f1051a09e44f983f3085e04244f8822b051227a413c89f3085e1674370849f0c420fcc115822d0b0a01a41508607022904263338a850dbe0ab408487c702ed19ce4f986e10ccd19c63e382048cd727cc15684d1150a27c21dcc7c30771199e4f984d3054219963b789ef0cc7017408a466180ba27ba32ac87f10fa10fc31e865180d208b2327c9f70946295c25a444d93de065c226464d93e61da43a384d28c9727b40df8a1b0379176e2ed8b4d03a22ddc2f980b716be0a9a2edc9e916c22d342ed46499b0216dc05681788c8f08ac03282308c8b27c4625847d18aa31aa321c9e916c2176a31fc529190a14bc14e8395056a14dc68a853f1a52150469f85451aa615446b2836b1af217746c783851b46144c16c84490b2b17f42ca44058bce101231ec9e900820a2407a46319006170424f446d98c2318c2368725140500360cf800d05ea00dc318463998e2312c62a463784da28b41324635869a29341a546338192132a318c1750806132a317c5c907c205ea100cc7904c631da0ffc1ff04022802316c0b3016a05d2315c3db140118a62fe8df2831327b40c48618889b11ac10f4405889a107409283db07ca1012312c5a502f5188e0898a2b0229188602e89ee8c3b01741c6402d93de0154235834b005a0dca30dc9971176185a09fc13f09c515c63a585a909ad021604285708c3327b422a81de8c2f23a453a88ee8c2b1b8c4d9898e8c27215c2b9861180060eb40bc41df808206da06ac9ef03be28740f040b18162))) (q (q (ReplayFast.packedGroup 6 0x1642285c5ed0a15088e34a8b4d0bde088a23ccb4d0d2a11e229ac5ed0a690e562f683948a132d3434a8508888f2d3434a844688ef2d3434a847688cf17b434a8b4d0bde119a0fdcb4d03f5180e5a686950c050ae65a68695057107465a681d087571a541d5451f8d2a147a005c695001630cc62442d78bda1a545a685ef05ad0dae34f836a870b1a7c1c246c58bda3542361c69518611b0634a8c2e8d7f17b46a941bd8506079c0de413b911a04ea35ec9470e811aee1da866f1221013602684ca82330f3c08c458d8e1e163235cc03900551ade01c80cb00551ad606684d28b2b00e42ca42778d2a17b45a68d1d04ed146e34f85150a351ace34a8b4d186e312c23c46b198da30dc28046af88ba13220efc95d13ea11744af81df13d9157e4fb87f50abd1aa611d8a008a07140c14346a793ea05e417082bd065d1a964af894e8aef1dbc1f7c6cd0aed01161f78044864327dc3fa83208d3f27c473089bd1cc5147634a8c310a391a7662d863884870a8412b84d2847f090c11f81788d3713d42684699830a27ba34bc7e910fa20a234acc25184e083610689f30dca27c2349c2c902e91a363148e068d17248c47745058a0a113a343c3f310d5011e275804713d91a0e491861685632d345bb812905611a061f8805d0cff11ac1748346854f2d3415386428cfb0e4469445f38daa1b5c0bb454385c208e42f342a7854e07442f98b7689831a3c2604209922e2a3448c402993e609e44f9820b0411009e013802906590f3e1e785428b330eb442985988cf70a1c6358c8085b317bc16c805f0b42010c2768da0850f17bc143444f8bde113a14ec5ef0539149e2f78526844317bc11045098bde142213bc5ef04ed16662cc817888bb25c422e89f48cef0b0415d463f810e020c0de45958196015c26543d18f860f421d1c5ef188a135462c82210b6218fa030c3a300c20e62298cd111a5619ac2958d530a62359429b8d79005e363c2a2827f0b2a1642335cd2b0bc50c964fb87f5064916b602e85ac8ccb1d2c3a0407984220de404a80788cc711ec6b645b198de18e423e85b08ca319bc4f841d780ba075a31bcc0f0d9230420e4c4bd03910d8e4888a9b122504166988d33020a0d8a307c9970c1d18963a2875314051886002817a8c37020408046078c4a0c1a273c84709cd0d361a88a1f069917fe69883fd1a6517f6237805d068d17de33784c08ba71b4c2e94437852210dc4a7445d88ba257c4f6453393ee230429945ef991e0a34646421384262ff460245ed9a921fe46a345eb8cbe1e6c2f4c8e51536239a056c2c3074602b41a7418f831e12322ebc05d07da0d1a0f5c1eb03ce28022e8c59d093d17366bc8e071b1e09fc31445c797d210bc4f68c19183616e45fd84ee801326e400445758ede15d22cbc0710b0f362c6c6847b1ada1432045c2310c8e022c170455d843a087a273c79909cd150e1e98a008a83265c2b985ef0c36196c2f5453f9c2a10f2299c7f509511496630823f18c50d9e3e387c906cd14864f98267145e09b2254c997095113ee3b7829e89ab14846258c58897313cc20084ac828713540a184d6896f09ec257c20b04e112ae0088015048e0b241f38398895327dc2548a87095d129e3e084b888e714fc23942db85b611ca159c2db0a810a1e14382b28437086c60e42138426307a239c5fd0a850b1e2fe8df4856b0ad42d082c71a350f5e15a8d1687230ad468a42d9872217fa068cda505b1033e06780d0852311cc4f7428d851a27b4148876713d100b601683d6892f0a642fb448d816a17420b0c17d02c111fe17a855c80c7039c031403580ae00d2230c63713e5114e05f85d6887f1b442cb85b3093d07c60f889f08877161c4f9442f8a2e13ea20fc87d10d510760d0817481df1b4407743f78f921f1c0bb43e5936212ba1cdc11b145e04521c4c2990cc50c864ce84aa85ff26d425542e381a62802154c9f70802128a13fcda305b1095622d81c8849f09f41398a008497033405b805913d10346068817484031964260411d92461e8448a41198bce0cc208bc9a7096d03be2cf863080cb0fb41e6406381ca038c367832080b321f4171404b818a03240ba40498232287408d402f8a7e1502011c9ef00ca00bc4f6815306021f2c01789ed00b6060402480b516be008c08b40498b96045a011c35d04fe08041d78c37094a309452c854f005e27b45f4806502a61fe403187cb00b216e460c8c2f187e2ff45a682a709de0eac27e8c6b19020a1c1598d1d01de30c46218c5b0c72321414e82b51a2e34a42f1851f0a4a149c229852b1a92354c2998023030221ac02d83f3091a28dc332804b02ae365c2538e4f092e1f046848d111a4a34ec6a880491c421f2c4f68497091a139426e838d0876250c49a835906ae132421981e714020904493833a8093379c2db8d670a7214fc2a0854f075e09fc61b8e61071201245bb8c4b0551045e3e089f481f71f044fa40598c0a2d3460284fb17f60a9c5af830100b200d605a8181006903be5f4847f0c0a27b460e8c1f0b722fec602406985620ae41d585b917f5018e252848d00ca00bc4f68a3700d221fc21f887d0c7a21e44fa40499bce045a017c02f00ba27ba017ca59005e129424680fb00d21fe413d89e90496093c12a8a59005e13cc3e089f506ba3474684827f094a123424b87c90f8e) (ReplayFast.packedGroup 6 0xfdc4a781a108ba05d420582e1069e0c0404f804c865f1f243e384090ede227c44b839d040a0fdc4a787410cde1d1c26c43138f82009c4f788b913e237ec71083e903aa393c5af82a70b8e1b044f88be90c0a084c3618c45189631642d88c79190a0a74684839113ea147426a8527056a27b42dc8d971a3a0d742978d291a7e1afc29a8313075631041338c81050e17143628de704590c4e5af82a717d22ff4277428b9ada31642d88c85053a0e4462a8c6b0a5a34a46408d3f050e1afc68885351a4a0a8a141cc4104cd09d61438c411902099e625864518aa1ac2116cd6d1ace04620eac9b306ce06ae4cb898e834b320414341698756310462a407d80fa1332097c9f5034a055413a832c825727d401f835b065902b605689f0823335e429e855b005e09fc2a286291c0e3864058c4490a3502b64fb88cd13660d9c1b740278f8202b401383c307760efc1e383cb13da27d409584df016227a44f788b9078e0f0c148869902fa060406781d503a61f1c3e483bb077e0f2c43e894f08ba0ca40d281ab030205f44f884090ad61a6c3b7874b02261c0404b81750ba201340bb848b0bee08ac47088e3010a2092058c0dd13de0cfc05885cb023102c64f680dd01a627d44f480d910fa0a4419c833f0b9627c4097845d1172253c3e487c70ce210241ce85d1012e0e6408983a109860a5c058412f93da03744fa835713d20ca4023809105c2055420581bd051a280426b84bb047a08b2095c9f7119a126c4f84119841e033a048c9ed00c21254261804d0bce06f40a9817500fa024426640dd8e0627d2067c211094201340ba40ad804e27cc27a80ac804f009c056c53313e1009e01387c0809b0b2415d402793de01344f4816906e227b414889f505ce009c106820f042202b422e88b9129e1f1c10285d1012e1adc0ba82c90576127425540ad93e20844107820d13ea0b9c510837107ce27b42b780dd02ea000416482bb093a12ac03080970ba2081436b840b065d009e4f88169009a27bc45c89f5144211c423189e906e20f9c4f682910ba6129c013845d08b6286c4a787c90f8e19c4204839d0ba2025c145828313ea0b9c4f681e7052e192c089811502aa054c1de8493025e04ac353402786e201344f785d3094e11c423189ed023205a44f7804d0ba60fa4067840b08c611c46f389ed01ba27d42b78e4f05ce31dc510837107ce0a445fe80ad17d21814109851d0d862d7c15385c70d82311426a82211a1214a44fa835d1a3a14bc4f685b909de0eac620869d190a0a741c88d291a7e1afc29a87c90f8e1024205856f05ce0dc41f389e91bf635b471084c3137a312c62a826703ce06f42648153066e0d3c1aa83130c92009c1e685370dfe14042238c3716ee1d2c1e440ad885a02b425d817904ce01840de82c90672054c1128175066202441de84cc865f02b40bc428b93ea0b9c1e785e7065d0466141828b0231129e26184bb085904664fa82e702310f263b786b4866f0b44164859b0b41099e1e781c9094d073e14581c881bb27d4173851300720ef419440cf93de05a44f68458809b05a44f689f304f2082c19b826701ba0f241de89ef009a073c3e089ed04f20dc41f389f50c9605540a980cf05920aec381825585c2018424384c304aa179a381c33114360cba26cc95b09b20e0c4d789188df312ec2f3464d898601820b4c8b9052227b434c86f90f8e1f243e0894f13de05fc2dc8bfd13e231dc4f4840909a20a7c32681690e961dc42e98e4f16be0a9c5f484ef0756171c3608c41186e13f468e89f506ba342430282130a3a1b0c62284d5044214a4297869d190a0a741c88d291a7e1afc29a8dfb1ada38841f4895508ca14dc6f386ff18961402380c0c7012a044a37fcd6d18da320414385c50d8a359c37f8d791b1e0acc06885938a8a18a42c985908dff35b46c58d751ab2358237cc9ed13e605fc4f7445984f2082c22c46f79ac635d46ac858688ff19bc10040498126012202bc057016a11fa2e9c8b90ded0fe61fc8174806f26742e9402b806e00aa37bc9970c291bd61b883d501860f32147c28f07ba0722285c20d04160a7a284c50904ee142c378c35d1a0d1bbe283850a8ddb27d41ea83288a33108c0bc40438086119c6b6847b0a31187e2a6861f04d51bae0ad817a8b030dc41ea85808aeb1b8c2ba46e984161342373c29504e609b2372c6e10d8d1b764f9868909a11b6e23589ee8daf09e433346d3826a0c62365c20d0dc6099c13c89f28b8b34744fa8d0906ba1712364c87d09ad1b1e2e085d088b30a6422c46bb862606e2182c3050b4a0fea116c0850b5208b209dc5a902751a7e2db83ad02f11a564af8540875b36041d68d828bdf083c2f7460f8fda183a2efcd1d1a2634942ef453f9c32380c29f851a8c2336046c185b70c2205021cec59d07391a2e3cc868a8c87139c303423f98c208fc63145ef82a6053a2f6c1a302f509d6170833900c1013613a89f2806300c402645a18d7605da13ac275052a09b2289c9f50072132c19f832c804f2e242a7802702f10fe618083f885c7144c1c240af86520cb405782e28a631fa444e841e89db0a3413c84d087472d3432142d98bda1a7c29842d38bda1a7c1d140698d2a2d34034405f8bda1a545a682d8808717b45a686950bde0b4c2d0804300be13b46cd42a38bda1a7c15145918d3e)) (q (ReplayFast.packedGroup 6 0x10d422f40b196ee04a435982870b8a1b146b38539005e15140588e070c5209fc6c78d7b1ab23582104c6e50411128609e802713e203bc338831307ed08263388208893b06042ca438393e227a409e802705220e0c104c209129d0e0e4f486e50ce10da63ab8747070508263e487c70dca10241fb85f70cde237c10440b187d20da470c8e4f0161126e366874088f30c4435d43df98d6140a1b4c3690c1d0ca623c8286857f15c44f4424b89161f2c19441d585c205e415f834e827b27c409e88cd03a904f64f689f713de163c4f889ef13e6009c4f4887d13ee27b4148827907be092c3e387c9137620fc41885a10d8e04f41fd426d93e609e4105826c893337ec6f383e90b2512561d584fc8917117445c843688ff210c41f836288eb1afc2d5827e88a70854360442d8b8e1b021eecd3d0d890c9e27a832687b7344412a43d3971604c45c440f587e203d21e7c9f500820f7422d80ce879b032435c43c982ae06d21e3c29904e10f0e36684fa876317440bb43a988fa31321bcc95d1172253a0dfc1bf02ae239a19ac4390a110cce3b78736865b0b1c703432787ce0b9c37a43138d9e11fa175cd0913ea34741ae86ee820f041c26b42df8da6135a169c4c306650b36153858f16bd09865f489ed00f727bc5fe85b900f5095669280d2848736046c183a90762280211cc2a7091a2d7a11ac03b037d08be642829c83ff27b40ff856d0d3d08a670789271c21074e366874b09a5073e1d98312835b137c1e981ce8267131c0ba8301059904be60c86c0819f033c1944027804e11bc4f7410193ee230425440f586f20f0a06bc59f078d034e69d86c4804f009c29989f0819f0cd419340bd8b66138a048c2290ae501ee27783aa806b083c1088174804f1f043e589ed006a1a6403d89f51172009c02082890522253c22e828f065a0cf44f7847103a628ec0be8181036a0c040aa812f05c2130c2a185af0bcd00d63e5802713ea01ec2c0842d0522009c03d89ed13ea22e46fd89ef08e200d405e845d129e08543608671033a0a243e387c908c628840208d97079e01ac04889f513da116c6f3828903ce06b42b283c9010212ec1208235041631dc1e64091837e05540a9830102ea0134164834f06220b8412a808100c227c411c8133093a121c20480f502020aac117874b048500d601389ed13de00d203dc9f506ba27b445c80270082342468e842d051237ec6b68be90c0a084c361851d0522388406c807b0d3209844a78c770f96117409586ed06520cb46cb83dd01a60cf427c8d5909fe0b7c23a8a3b02fa06046f381b5060208541f48155025e1b0432484991c9e0b4c4f8407b8f960bac067802701b227bc17580bd08ba024451080d913da27d4020828906e20f541f384df01ba01ac19c8357081606fc0aa815305c201ec24a4091885a0a444f689f51172253c10a86c105d6009c4f7809118ee379c51080d900820a246fd8d970ce206741e784950ac2054c06b83cc85a7312c16940cf841e129406740bd93da27d4020856103720ca4196830107ba0f6c19c8355067a102a03dc0bd00f5102e2b2864d03d50bae4fa802713da27bc1758034812327b44fa80410512082c270826308a61174205856109360c043e589ed093603644fa832d06720cf404882e088a713d4270820b08c6288406c89ed13ea01041448291129e19c43e5819d079e01ac229849502a602b40e581e70aca15fc1e480810916090411a449b93ea0bac289449580d627b40ba8301009a0b2424a834f00c215941708155037d0b6630882d889070c0425343c993ea179c1e4442d804e27bc4f6858e879f0fcc19e886b10fe03721e6cc4b13e227d41ae8d1d07d227b445c8d09051235b45f4860504261b0c28e8e210c9607940ff81d51c9e356416943c98c5603721e3c6d10bb107fe6c08d830d3e0ec41d481fe878702541cc43bf8dc20e721dec66d124a197438784ce877711742194389875631021c2c3ab0a010cfe6c08d830b6e0c4a19bc2dd0663120c1c2432f9a263492189c8570b31096669d86c51ac108b62ef86c4815b27b413c817f0c9501ae1618355069d009e12c89ed015a27a40138313117221f443583f313e227bc6cb8dfb05220fa42e9832f045a09e472787c113ea1f2c68e8b5f054e27b4710817f04160a6413880c91bce01ac18081530662192a035c20b13da05fc14c82711c9e27d45108d1d0662192c0aa81530096013404f834f05c2024c0358388845b1f0468e8c4b13e227b42dc8b5f054e171c3608be918ee08b45fe86c509de17141d5827480d701ac1d0433197d21814109851d0d86171c3608c4509aa27c46258c590b62149c684852913ea0d7429789ed0b7235b40f481e517fa1a7c27783ab1882099c643829d072234a469f86bf0a6a14dc01785450b223864703862904fe363c6bc8d591ac909665f48b5f054e171c36089f1189627a401383130f8234744f680ad13de21f443585b91b2e096463b8bfd09de0eac620826719020a1c2e286c5045b2fa430282130a3a1b0c5af82a70b8e1b0462284d518b216c429387c11a1214a44fa835d0a5e31dc642829d072234a469f86bf0a6a37ec71083e90ba6393c6f3822c800b08fc002862e84b322e43e487c7081228841f9829104c6096419789ed02fe1f2c3e089f50b9609e43e385ad0846025c04a85d1040a) (q (ReplayFast.packedGroup 6 0x10ec37083f6808b1314022436d8f961a241b640f7851a1d4407b436d80ba0db44f883cf08d612444fa84030666065c225840b861a18d2201c6df0dc20fda1e7c4f306661b7c37083f687931d242f984d086db27c402e83f308d60d2c1b689f109e60ccc36f86e107ed0db63e089f5061a112c0cb83330dbe1b841fb40238602008c0c9860d02f10aae22a836c851f114414741fd885e07f422741ef83de0aaa1a6c19708050cf6279811913d221f40cb846b0f96112c3e089f5061a1a1c30e411989e602dc08c431793e21fd426740a9814602a41a6424581260b8206cc0d9068d08ee02b81748413225c18b41a980aa0d6c31a414d93d21d442bd82870ae504660cb8299096d03660468175033600b2057c74b09a1009e5f486050426002c4f6829113e2312c4f785b90232009c06c82090f96053461b8c4318b213541e48d970fea1fa43fb89f71c9e35b4235846f08c6388419e8dfb0f821f2433886df076a34744fa8d090dae17dc4a7825d06ba055c5fe8c05025e30fc2d88c55094a14bc6f383e911be165c4dc81a913da0a0c0578261079e16420d4c29d072234a411d895b12aa27b40d28c7702fe13840ef8b5f054e098428081a90a0508ee69f8d11094216320d4c4a9035211b2057c9f513da0a0c635826118c2318c12282a7047602bc0208b5e87930824431437998d60a720a6c2090fee04640a682050afe27c219ec7f707ed0b4e25d82d28673246c53c89168413129c013c0270fd2137a013c6db04120a4408c802708ba22e43fb8671129d082610484df10c50a2e076865d0945070639281c0841327b44f785b917d208245af82a7085e04bc4f88c4b0c0a084c6228c590b62002c26a84df0ff21b6c71082910232365c3fa87e90fe61fdc727820508de28846fd857f07d222e41bc87cb0f920fdc61b894f13ea342409584090cde17dc61f84a502ae237c6f38919122e26f416883f100d6018411f8565051602b463b42098db627bc45c84710b2a137c3fc8291023227c44f687e90fe61fdc102848513ea0f3c3e587c907ee010403984090bee082419e835706720d5420583c8856f35d468982b68b3307ac0dc4403880612da2cbc8bf0cde24622cac9f70fea04044f842b193d22d84158457f816a0fda151c3e91bce37ec15184991ada09fc23d8d8e88e709fc239452d9a7e1282223c50508fa12e2220c1d104c1046608c89f50f810d0e25c84470b2904661a184411c4231e44f989ed13de16e45f486050426002c26f87e90fea35b44fb8e4f17fa13d41668c051b2e09840978c410506311462d8639034a0a7426a83d7056a379c68e846f06ba34a46fd852d1a7e0fa425087c1023234242bf43438b2e137c43189ef08de365c26f87f50fd227bc4f68de718f216e45f48343085e04bc4f88c4b0c0a084c6228c590b6208bc1308283034a0f5c7278d6d0db6388400584d5056a37ec1f4835d0a5a16646888d090f8116663358d2b09421754151459793ea1f022cac47d0a09164e0f2864a8b232d7c153434393e60d0c14c41079526041c101458185e216022c6c255023115fe68882559a3a0d7412a407d80fa05d215bcd2504b1086615b82188afb1d2c3a043a98a060ea419445759b1603422b8c5c90871019605c80648adb0f5c694403b807606e22a1cd8d01a11236246807902e913b644f8008899f265c267422b89da08aa29ac1770af21964473452993e606340148a2f04d9149e21489970c9d137e36d84de89471b342c686f285ab10a44cb84a2855f0abc16a434393e60a9c2ed834316bd0a2e68e835d0515147603c80570801144e1058279078f012c1e34475872214dc694802f1a7e11d424c450b8c8a069227fc2e700c913f60e884ee89f734fc22d43db87b6358227cc8c50dbe194c33484c089c71b3433244df816211bc4f744d982fe09b222cc17f08b1129e22084a689af143c2cb44cf91761852029c05300dd046624e8118899b35ec6c744b9986e312c06744ab913a21aa11bc543046e179a079c0f301d2181a254cc6118c6091435444a7816211bc4f7400f8ea215d2006c011001e003215ac5270569088611082b4894b149c294436b844214a215bc36b056d0abe1b582ae89431afc29a449d8d7e359a22dc6bf1ac9086e10d86c28427084c361429d990e0a72227cc1b0d8110de4de89f0880b1144202441589f627ca1e1c3c313e50f36344850a874712e44fb41d383a627ca199c33313e50e0e25389f68627074c4f942f38fde1b1a143c61f13d106f60de89ec85030fcc02e834a835b234c20a40d78fee035a05ac8bf062502ce22d81ac805702d40154079816601e212ec45d086d092e36f88bf0cde15f210ac2d104b9062e0c583cc816302c43e04209851a0a0426840b1917202c2063c2f30939023e063807d811e01f20c0c8910ce904f60c0817d02e9033e301844e816327b44fa8383008202c41ea80cf027a117401389f513da0a2414883d50082253c33889f10f921f1c20482090b8210d422f40b1870627c468e89f506ba34245f486050426147436182150d82311426a813d13da01042508c37187e1a7429385290a5e27bc6f3828907d21f243e38d9717fa16e46fd802708f60a44710820916c20e8c1308283190e0a741c88d291a7e1afc29a80b10522009c09e82090f8e1f2420485c3113a21ac43f824b040a) (ReplayFast.packedGroup 6 0xf3e4ba8a02879b267c4d18a0287570a444a74187830e27a21c9c0cd13e61a241c989f087530b841a8439393e619543a880b913d10e2e2ce83f686a30d3c5108350870f257c15140fb8f960aac07d42bd857a19da1bacde71bde0dd21c0c18313d90dd66fd83e90a7d0db617d836c80a327bc14c805086db11ac2eb41db9476076a194c46f00ba0ca42fe423d900208f454f85f886cb0fc408a435387e60ffc510834e868b0d0c2b8850480e727d4054835500e508ae16f8344828f055c0a3822a807700ec0bc40d593de15940bc815f01a9063e17c818e869b13cc4f9818113e108ee03c823a86930a4410e83470653293c1a4404d85ca0132033c17f13dd00ce0338033073d085e28b89ef17fa301410b4325987e27c462d85b0862f27a42d4887d063106660cc86a4862b0b3c0304311854e145c602812f05050bfe224851a85a711dc1d4404982420122067cc4d019d07ee5bb812903f50ab61a48a55069d07de3fb855883e7303c60889ef03ee07ca089c0970c12044a14bc6e309650a1610685f4849f2d844f48b77025212e2122c2a70a2e301409784ef07560a0c61b8c4b0651003600687ca844b0d2c052834683df0b441a341398ede126a093c7990d05008e093841a801b00344f889f70fea0402006c9f1001a27a401184f30ea21a2432a402d86aa0c42011c9f1062a00344f482250ea20604016841308220fc402e8689088a195430e804b06ae16b40118244805b11ac18a800d13d201741f8818110fa1d44344895f05560c5c01681390caa1144293864f11720a6415184bb008a068c2d281a90c3a01ac2f38179083609cc31d81ee848b0fc42358689005a195430e838305320f1c1ac8045049d08964f8800d0ede27a43a886890e821b841b241818fea133a09bc3950a6d04964b681808233167420d402d841a1ba2011c38b070e19fa006c9f1062a003419280570232147403c83f90326083c09b84e507e2147408c805700ba0a3c23581a90c3a01ac092802d0dc61b3401182d2826f064c1f8805d08d61a24225861d026e199c21d82ad0dc61d4432782ff0102089430582e0824b0d641f8805d0bce0494142829703de0914311433d85c205e4161835286570b4448a43258496046411b83f6851f137414740d986aa0d6c06c42378ede08da18ac9f50f8100b621d82a10059063e0c78174846f1b8421d40d981b208da188c2c306a10bfe188831508bd09064d48240858b0b140bc42a38ae623b43458374852b27dc36c8324848325bc2f5400d93e20904006426b8ea21342006c00d0201090600687f513ed08f64fb86e305fd07ce0f98178833701541a54137854200b609b802c829b34fc22d8d1d1bce09546928d611af614f401782a2826f024c31140d9848208f40bc400d8f9604dc279800d0ea21a2415684d1150a27c2006c13701b2003209bc137052a053413589e908d6017404c8635061e066c4f84295826e0dc40a6826b13d21d443fc8689067a134420189f084d7017423580570a3a0c040c9840b0895089e1078160826f1f2c09b82270ea213cc34482ad09a22a144f84227826e0364006421783fa155c09740d993d227c403c805714be13cc02e846b0d0218d4046830b061e05d43448193041e199c22f80810c1a0b82006c05d0f3a11ac4fa896f10f200344f4832b03ba154c2d2859d0c6a12fc2bc829507f90036235800d00ba0fc4279807913e227d41e8843b0542188c04980d9032600b20f7c23703de179a0a1c6250ed212c209bc7cb042e04dc0a1846b00ba026c31a830f13e2066e209824b0ea211141fb819d0dc205d431986dc8273153413581390855061e2c183f50b4a106a0a1c137042e27a402b8079080104de10b88d30f3a27d44b78295026e1e7410b88d313ea25bc14a841301360174235862d10f20db403c817513e21ef40c3819b0996092c20484eb02ee02f41a684be826f27a43a8888d0aa612fc26d83cd028604dc32b822702f5085e3e582170ea2017423589f107020c5c1868634870327d43e043178d12112c0cb8654842f1f2c4f4800d062e085c02e846b098613141f88079029a015c340808d07260e040ba862303260a5c202844a829b27d43e040ff810203fa006c00d029a27c44f487f90ede0efc1b2c7510d121d0436f83f6852b196c49288ea829b27c400689e9029a13cc3a8876f0d120ab20a6c9f1001a05344f4879d04960a54469861706ca0efc1fb4295801a1dbc0a689e90ea21e7414a82d51172185a1b2c9e910fa080c40b8364879b27d41dc43658a8e0d921a6c3fd0c690a56106820b09a503de2048414801b03dc00689f10ede0c9c21a40f793ea1f02006c00d13e2092c10187c8801b03dc4f8824b0826297c1e7834d05420c5c23583cd086a0a6c14a800d00b610040ce83f6801b0a3c1748635001a120c2f34435849610ec37083f6863f131450040f788c60d344f880f7112e227c45c868904960a843ce83cd0a4e185c48f89210c4a1d0437083f681ef0d341e7846313e20ba4150879d08d621ac43f83cd12be1f244a187c70a4e239c204865708761af40bb819704ae16f421a844b063e03da231c34d054213cc21d89f10dbe1b841fb43cf8f8227d21a6c34d13e2092c3fb83f686db0db412589f086db27d43fb83b88123247c4908090869b0db452f809b08260d344f8876f0496))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0a689f7013a004409c808702d602444f88033090e058c4f7876b11a6097c12d825704a202dc087832b13d2078c10f816d0e8e27b40f6800702ce1c3438d8231009500ce12b825b00d205344fb80110272021c3b5816b012227c4066809d11a6097c12880b701920314087810d022227a420081b70e8e029c1cc839f13de078c195809f02da012c4f6807503da1594003803300da1c34119413984ae097c008814d13ee04e4195809d11a6246c207840d0095021e05b80cd013a053409c8011010e27dc4f480c9018a27c42b481cb06c61624337886b0f92080a0b3c09b004d058e20984110095021e12f82570655004609c809d04be095c128820708420d8c3e089f5018a021c03b842102c6059c20b87c113ea07c4008893d035907c60ba809f02220d22043c2070106021c4f881f10c96080612583f6836f1fe420f41b38ae60ce209cc0cd13e205344fb809d0272104c208804a827329e405b89e90f8227d42ed814d013a234c0348d6d04c61f1c3e48d1d078210241ae813913ee103c206804a8273145c109800b085a311426a8e2113d21f0468489f51b2e393c6f38139083e30dc10183250982356425281570a5e0e544f78261015a0ed4141869f074106ae06b839307ed05b64af8360812305b43138090829b06044f841018ff221f443540b590ee21aa04ec9ef013a06044f8409d816a1f2404e89ed020221f44f480b6820321ac10188b913e21b7c32b86510981027613187c113ea01a405a87c90f9634242ed8d971ada379c12f825b04a204041798e211ab227dc32784bd0976145c109800b0ff21fdc10184ad117227c4625867109f2194426284c70dbe08041d282b91bf6085c13085f7186e02b414883e9188a0a0c2808157064a18440d484d5053a192c25281eb013a0f8c01681b6820321ac43e89e9016d02d6061804c80d301a44f840b1820227da04ecd1d07ae34a429585e3072a116c6bc853d005e15146c7827f0c52381c70c844903660abc19882dd1c2a380c6f780711b160b9c6ba409988ba11544a74069879202c4131825b07c203346cb85db0fd202dc06480c513d22d7c1ff83f30f820ecc4fa8d0903421f2c0ba806905aa027404c89ef00ba0d1c12584de80d306ac72781a102ea0d743e5868f113a2ddc68e83f310fa04c428b821300161fa46ac84e70c8610e40018217188a135403482f313dd01a671089ef00ba0b2c12580b513da2fa40568c3700d207541928283003e129414e852f07220e546948c4b0a0206dc688814c85970b2c2fe43ff819a02dc4f4887d0fd221aa11ec23d13dd0b4e33082d287cb1a243a043e18dbe1b841fb43c993e202dc4f484f9076704c41fb423d88de087a058c0b113ee08f44f842fd85c211bc0cd82fc81630ecc1e487e9019203142b4840107c202c404d804b03420fdc09889f087c303341d987cb13de017402c83f3068e027c02581a107ee04c44f843c9819a0ecc4f788d304be095c4af86890f96016400683f3129e01741488347013e012c1e2c077043d0f063b785dc815b008400e89ed02aa159405643b5815a07a44f643b393d202da118c07504610ea64778a7711d50b9e68882e687430a7423a43938d1e02d20eac3f703aa1072195c2910ab90b9e12a8d6083c316e412241b7847e140a050c2e707510096050802502e9022619583488107022404181e0808f011c35681b6827327a43a5813901ae1a3c1fb438b852218d20f2c7cb061d06e64f6845503ca06e21bace0706e9023604689ec869727cc2798528859b084c10d86050a2e2fec1668be683c327bc0f08a2103c50c7e4f986890f8e1f241e442a58f8e1f2415283b5129d0c462dd85ed03e50c3e1f882cf0bf90bf62f2817885e700340e789ec820326c40808a8309650b4e103844c835726d43f688c1035503ae5b080eb16bd0ae621b84c706c50aae13c84ae8517130c18f402393d221f42ce802284d70f844f8421b8436303c109860517d22f9c5218c1082930b4c12241478292051a126c17f0a2508de15c8310842b09ac4f941ef82060a2a0f3c23713e502be05789f2839f0ba415541cb8ee613b20e3c76f09c503ce07e80f2836b26344fb41138542044a0b0c3f303dd056632a89f281830bf406041258eca0492098c7ef0dc904061f289f68197006c00b81f28167008400e81f2811b01042b0404d809a218c08089f0809b01341c989ed07821f044fa89ef01960ca41658493006a0582026c0cd13e627a41c989ed10b6218c1e583c10f9601343e087c90f8e27d44f789f10812032c249805d034205f41fb838b093e0bcc04b806b011a1f1c3e489f308121f044fa89e90e960afc05781d305be011c126893b12821bec37e8563122205642218214811b02cc01a81530bde0574046828d0c96072c0f38565038e0d2c02286f90c8d023618c8673026204b40bc404d811a03341c983c1078a01344f8408d8f8227d2026c9ef000227cc3e4840910b6218c3e5805d011a005400989e913da167431885d1012e01ac02682c907421e741a8882b06b60c3418783b3039e0b842b282df02aa0a340da408d821219c41da83f7051a17dc0ab8403011a0ffc2eb848b07f9100e00a801300990ffe046830f06a10ff62b389ec87f327b40bf835106ae0c34187859887eb27a43a882de852f0a5c4fb43c9879227ca1e8c58701a1) (ReplayFast.packedGroup 6 0x145a007c9f1035a003c3028213001600940d6807b13da15dc007860504262ddc0e881fd0386129462581b6804b30dc62184d5094a0c940fe82a716c200941098c3718860c940e88b770ede114c1f286df0dc20fda04ec9f1189611f4053407b835a003c3028213013a07f40e18c45094a1a7403d8c40813b07445bb876f054e2d84366857d0d1e02720d6c00f0c0a084c63c81ad06d5070e0058c4509a9003e0078517042627c462581ad094a085c0dbcc4518b216c2007c00f036e07445bb8be90d120a9c5b0875113e21dbc3a086df0dc20fda0dbc2cd036d003e0e882a716c22ddc5f489f717fa086c0db800f13e106de63c836b035b312c4f8800b0a46135423e8c37188505ae0068380819f11dc067415d82ae17a2067c447019d05464ac8480829f05440ae8413029d01f6123807c82cf0f7468e8506823327cc3448118816b225405a413f93da08e4216413b93e61024199413980ba0dca08cc67913e504064fb829515460c82070c007053d02966c0884f1b05027e4f7805d0899026e0ed821e80ef3474015852f0de20e42037cdfb0a8a0dd2034c17f04dd01361f682ca808f048430d403f86da0bec1f6805d014a0e32012c45303fa0a9c5af875113e602dc1f8802513ee18144f78bfd092e0174602812f007e07cc3e587c100d627d201fc2a716be047a012c605004a04bc5fe8c04804b07f41538b5f051a303c4f784530ea227cc03c80b7041609bc0e185fb038a0fc416487cb068d006e192822e800f00fc08c85db003627bc01280691ada097c128825704c6356417987c11a12001c4af80cd1c42365c68e804d1c9e06044f840078232096c1318069004a149c01f89ef05e61f046848e2100ee21f46ac88b90036176c0038d6d04be094412b8d1d008e365c3e4885d0f8e27c40c084091c9e013412583f7027e167405b83f5054501361ae821717fa086c6228c37064a002c26a84a50a5e0e5445c89ef1bce0984041808705060e82023c0250186013201fc9f50f81006e03b802504b6098c01f80770e96006c43e85a905be02da01fc9f512ba026a00dc26304b6009404f807704be094400d803f13e2168c07e845d0e96128c0ab804703be040201fc03f04a2097c00d845d00ee055c02381df10fa0afa01fc57304c6096c012809f117223a403b874b0b521e6425189f0803722e4131825b004a027c09d826304b6009404f80770e96097c128800704ae068c07e85a3003627bc09c808280370b840b3816b13de015400d81a30aca00fc03780e10c76216418c416b827227b20b3c1a305c227bc003817905860d4c3e5413b8ae60ea4476865d0f3205ea09cc65f094627c204fc4291332193a04dc9f50276149c3cd87f303ba026a03bc9e9016d00964f78263004a1f044fa8d0904ae01a409c8e4f0232097c12880771c42027c0618d970bb610b468e8d5904c2020c1ae8be90c0a084c0058c4509aa310434e84a50a5e0e544698de71ada021c29b802f093209fc6c78d7908b634fc694839104ce0a72041c9ed0106164a04fc0771c4200943e089f506ba04e472788d3023235646848be90c0a084c0058b5f054e10b462284d504c2310434e84a513ea379c0348d6d04be09441318d1d0a5e0e540568087050614dc14e83911a5234fc22d8d791b1e0acc24c827f1b2e0332043cd811b0616dc34f86130006021a03bc13913ee1044209804a804b003413189f112be1a2412588d304be096c1288257129e0fdc148819d004a0cac04f8077078d058e2388044827306044f8411993de0792087c40f044d027606b83f6805714ac68e8d28800300045bb81d1085a0984087400180022d84153842d04c2043a000c4530416043c13082a716be27c408c820d066604e4347809d000200d401583b6813b027410240ab858219dc0558302829b0a9c277413993da083434c833308a62ddc220810e82571d2c2d489a903dd047e0908093023d046610589f282233014097410f841631dc13a410d93d221f408c4075803e008403a410b9402249c19d41018d9227a206fc9151542244a06ac9f50f81029e62c8c6e800b0f4c002405180a2035204ec0df04060e7204dc1f70a69001e003818113e1024631b831080eb0f9c0504007800e27a405b400780ea001c4f782d10d021f044fa407593ee01d41b88100810f27b42db83ad067e159401f864b0992055c1dd407580ea0a4445c89f713de001c168826304b6094406680110d1e1f040b6825d08e20e0c3e589f500ba0fc4013834f061607241fc407593ee27bc00382d104c6096c03a864f095a130c26289f1019a032406280110342092c3e08175097a1f2c4fa82bb07e20fe203ac00705a2097c12b80750096004c01240758342004406640618fee0efa019cbfd13de27b45f481e0804b27bc1f8805d068e0f140124007813a234c0348d6d1bce098c12f825704a205344fb800716ee02dc06680c9018a27a45af84010ad21f044fa8033040e01dc012804b0602026c04f806d02da0ae44f6801101ca1a3c04c83f10c7e04ac1cc806102160752019c7c11a12074428b8213001637ec71089f113de2ff410b832b188a05b419c84d504c224944918c4108721a7414184a5053a0e443e08d0913ea365c1f4803307260042036c3f10691004643e87c9002100ce4f685b917d2393c12280ad1ab20b62008c20310d5)) (q (ReplayFast.packedGroup 6 0x3d608780f502e901a603489f28427017419484230589080613580ae83e335d415d825880bf356402f406984f201a20f6c4d913e5074e1058646838f0b241a4417b85020894244406f8532031403740fd8396002a010cb77000a30dc5af89e90dde008407e81a70a4a0cd2082c27d0bcd008661b86ef00420aec082823f0a9e09da002cc3716be05341c2800513d104e6182817a820707bc0ea40f196ee2d7c4f485a7020235d46b08103046e033a06bc3d3019d00161a280f1000902c66f88138812b0fa408f4005986e141400280ce809b013429989f080930fac024406393ee200446680b0809b013403189ed0b1d018e4f8809501ae018a038c29900e100263bb889f001106de05b826e82bb05740e241ad9c421122031c06307ed06ae70c843c8327379c2da4095812a27d43e04095809a27cc05b829903e202542c789ed032613cc0d5827b063906ae2fd82c900da22e40cc4193809a27cc05b82990645045e43d8761022d05de09d89f082bb155c088414f813a0862074cd7501d2096202fc4671b1a017a09cc2c71c11047e3148548821335ec6c841079af214ea080cd791b21002e00584d481df393c2a840d19c9e145204ece4f05c5025e1f982a108d1020e107814e80f70e5429c404d93e20e4c01880ef07ed00de4f4887d057d00c6018899d00f6234c3fa861513e100c64f880830aee01ec01b89f7009a025c208841300960a640cb846b05d207c41f8805d012602542008031043e0cf204bc083048227d2041c04d006e27b403d89f70822104c52f824c80f701ec006803680f700dc03d89ed01f501ee01b804d09e627dc36c810080e30fc402e811e80df02540f8404d93e2085c026800d006d013610980d100e2013401b89ed030627c44d489ed0d9a035c1c9807b00de0ccc0bb8619126e1e4c0ae407193ea1f02037c6cd0ede0a4a026c9f101a21f044fa81ad1a1231dc5f4860516ee064c0e4809d045e077408389ed18960d741f48de71b2e04a42dc8e4f1ada04242858bfd1a22077c2968083005e0954026827f0c5201bc03886f713da2ddc2dc8be918ee025c1758b61068504260c9838917fa13f2083c9f7006e03440db89f50f81034601b800d13e227a44f6803703061b3418982a1027207b41de8106806f06ac068803713e21f2c45c816d0f8227d400385770402075c0ce805d07e20a6408f810900d906ae068803713e227a40038689038e0fbc0eb82a100ba0fc421181f1012a257c45c821b02da1f2c1a38109844e0b242fd40d1863e00da057c5bb0c6e0ae2026cd6d0ab601346bc40839ada14ec6bc8d590465013602681e2806f00dc4f881aa80f71a441e1403780f6001c14c89ed02fe00dc4fb82ab17d218145bb81930392027400589f108fa312c29189ed0b7222e403d8bfd09fa0e2462a8295056a0b341ae83e91bce0a640bf80371c9e27dc7108d6d09ea094c6cb80831a3a01dc13380871bf61f04684867d0a5a14dc017854505fe3864703862904fe363c6bc8d5909f501ee4f8807b012f074c1f8805d135204ac45c82c10d9a02bc3488203054221f42d4874b0f8e04244998261087e1a2c04b817b0c460b7a03dc2cd18ee27b42dc8be9006e393c1ae82671bf62ff468e860516ee064c0e4809d045e0ac41c4850b0ada01ec03b852d13e20fa46f389e902522d846258e211ada0d0c689822d1a4a078c6bc853b0ab60acc2a282ff1c32381c31480d10dee0bac3e042cd93ea1f02160c6d50d1e02ba11bcb8b17120f4c320833e820f26a42d4874b015e21f418b868f0d220b7c1188145020e1baa03ac2c300e900de01b89f0837f1abc0df41039a260952010c021003e0412074c0e901da08da07ec0fd020608da15dc0170032041215cc62103e5028e05184de855b031c18442a785a206ca151c1671ac104be602812e853b22e41c3429593e211f41bc428381a6078a132c2650bf909d62b681e484673444119412d8712125201bc7f5006d0456049812d022908ce0ef823284e3153c0bc4267859e0fc41944265884a109c04d426398f2001c63b4261840a1cbc2e842179176085a12fc7f5131d097620489f083cb13ec2f081e481ff27a409080fe84b711ec6b68d7484af027461b832484a3001c1c741db9a22076a0ebc29903ad09264f984f50441091e6898456801325dc004424593da060c22a856e8473131c18a42378bfe0d744fa423383ca013668e8d24805b0b0c1564015805a05e2009c01500260bdc026423184060fea113c29103b2123a0e2c1c5089e2ff40a6422193e6033414c82648137026c4f7421f93de017414c81d8825f04bc2ab819284370a44235894e842f265c3fa861484271f2c187409f93de0a6404f40f5898e0b3c07a41fd800e09c20fbc14d070907c602e824883df312c1c241938326113c5fe84fc8037147c00d407b8016072426a809d00f507966a0845a83c7350424e41e19a821282015c3d70055077e1eb8d2a83bb0e4401541db872234aa0eacc6d0539069663681a483a3086c62141cb8426310a0e4c2131889002e109800a838b0a9c21741c3854e145a0c9c1d1085d01f6249807c8107020c4f74149846e05220a7c193029d067e3fa8036827304e44f7406980d227ca018c0c905ea067c01841b789e216020d6c00f1a121f0200dc4d5003501ee11782208037006c110402583a2) (q (ReplayFast.packedGroup 6 0x27c44f480030232004412587c904061f1c10e85dd0812001c1d883f10225004600189ef002201744f489f102320354009826707e214c4035806f01ca0a640648195009e1462008c00313de017406a83f100d6099c00989e913e2046414c88b900aa1a1400883f703ee24ec08681450c0204541708179033e0d4202ac00b00062ff45af89ef002608ac06a82671bf60d740e18c37039605741928c79045e006c03b8d1d1b2e35b44af8d5911721f041d58d09035219f434f84fb052a169c13f82db023d014609681a4803327bc4f489f1023221f429981ed09c213a400c86850d421a8c1ec83f68033002c4f489f1023209e44af88b900ce082c4f780d5129e0eac1c5831b06ae06bc0f584bb0115004e4f8853313d2000c08c820b13de22e406a824907d606640c88195043a0d241c582c900fa0b82001c9e910fa27c445c80d513da01444f78055137604c43f482ed0ce2000c06a800b13e214cc4f689ef00a227a402a887d05da004c6fd835d1ab234743e08d0916be070c61b81cb17d20714192845918ee08bc33e84fb08f616e45fe814d025a06942df8259099a03f4252852f00f6038c02e818100d601a4175850f0155000e1d984ab016a016427c866f0dbe226c00c811d0272000c051815906d202242cb40a38fd201740038299071e108c170817902f6028c1a8401980ba035400c80c5000e084a062c29f05420992034cbfd16ee2fa44f68c37029e032c1384013818e004c116803503dd01564f689ef0b7201444f8800b030203541ae8b5f038630dc0e58be9038a0c946ac80fd1ada01a46fd80551b2e1f0468484a51a3a14bc06280d506ba2d7c0e1800b186e072c5f481c5064a03f445c805100aa1f0468484a51a3a14bc4f78d9700d237ec6b689ed0b7227c40c08d5904f205fc5fe814d025a040c33e84fb0536379c043814a818b31dc1178bfd0cfa053427d812d034a0a6c1ed814880ab01444f780691bf635b44f685b913e2002c5af81c3186e072c5f481c5064a14cc6ac845918ee006c1178bfd029a04b40d2802b1a3a015413a81370b4e27c40c080d506ba35643e08d090b7e09646ba80ab8aea0b6c08f406984ce0352028c0d513da27a44f8853313e6082c0c5822913de01a4062805104d60392028c22913da002c4f9827913e214cc4f7822b041601a4062817f0b72365c5af81c3186e072c5f481c5064a31e4117801b01aa356445c8d6d04620fc40bf80d5031627c429980f508de043c0998569098e0ddc055809300a108c66fd8d1d00ee379c0438137005e2ff408f814d04fe04b42d381a504e903964f4887d0f920bb43e389f113760354129826101ca06842d081c702e908ae4f889b30fea265c2e78366845327b44f989f10a6611644f741ef818e043c009823705f905266b68d750292042423941499ada379c0a441e398ee06960f781a4836727bc02e85fd084e08f20d6c505056d067e00182a680ab0f9c4f888b901aa36046c185b70c221a7c42b82e105fa0284076805505a20e2c0d9413584fe067a01bcb5f17fa0572005c00b13d206b43a585a9006e21f43f48317135204d4183812b13e106b6005803113dd067e16d80e682d3312c2c540b18a8a09fc058414b805e169c13f811f9bce0fa408f80b18d1a03bc15c809d043102560588de707d2025415c82b10359045e12382a28017002c08b89e90ebe16a445c89a912be197c476895f117227a443e841b05be061c14e8977028a253c34281f6801726a44f9819f13ee08a427a89e90b52002c1188696801727cc4f789ed033e27dc114822b13e211f406a835d16ee26a445c8de709ea365c5fe8b5f17d205340ae81c3039216e40f1800b18f208bc15a8d5913d235b462581690cf600ac68e82670ada07946fd829b005e052412c85bf065e34241a1895d02961a2c21c422b93de27cc45c83e91bce067c4fb822909ea365c5fe8b5f17d205340ae81c3039227b42dc81e3001631e411782b502fe27a46ac80d50a6235b468e807704ce0d746fd87c11a1219f427d829b005e15140778219013a0ae4346827f015a09e404385a68453067c4fb89ed13de27cc0bf829904d9078613b866303c1067e0cf89f0844727a443e822b021906b61558e15055a08620c9ce150575053e4f78bfd029d039e196854b01de086404e81930359038e4f9813107ee038c073868f0275053e2dc84b8829335d4084827f04521a3408f80d10572053a067c149019e344c111417b87e605ea0aec1c302ba27ba097c9ef004a04ba0d6ce1b03590aee70d843c81a3386406842b99c3206b2158cdef0aa9077e68981de855b388419b40ef9c4203ba155ce210a21041e296810683c30784083429b872a041a14ac52d0a6d0a4e0f08536850314b429c427783c214e20f1c3890d39059e0b381e284e7059c6b140d381a6358a078c0f101a9045e4b1811684270a64109426f880e0bca135c87d021e01a4176804b0f960b2a134c9e910fa1fa416f864284c307dc118c83100b107de3e4887d07ee167411841b593de2ff42dc81f681af27dc4d888bb132e1fb40da40cb96ee032c06b422193e613dc11042558b7227b2022c29b0089094e41f883b10d508061d782008483031c03e4237811e05d2116c10f0559089e1bd837d13e617ec124421b8dce27ca10bc9f3009609a200cc01700320bf2082c2730209) (ReplayFast.packedGroup 6 0xfc0c6803513ee27c44d984f701861b2c46084b280d327bc01f807700d227dc03c407780d227dc278803f0182100407d406980d227c201dc2890306106401d40698fea01a201fc00101ae00d4278803e80df09ec3334069932e26cc037400993de16e44f680690122248c0f980091172257c033800304f618dc0d181270d2a10cc21489f702ae074a034c0b3003e0b0c3e587c113ea0b841a883f08033048400c404593ee08341b789b313e100b613d81b68013065c2dc89ed1822303c0fa81f900ee00243fc87f50fd227dc000820b1172003423085f5039a02fc05d82a9074610a425e8127051602441f1835f0059002600488b9000203540cb85b913da11ac17489f113760a6402e83f105a601f2004c9f100ee16e44f68069008a002446089f680d301a4460804480d327dc105800d0be90116022800913ee26cc2598366808b01dc2dc89ed00d2082c00685f48013001c05d80bf08d601dc0cb85b913da18dc6088c0f03ea07e4059820b008a100423081cd0f8227d414782e90c6a257c1ab82e10bce0a2c0d184bb001101a64fb89b300d101f611281b3023a0242034c4b300d20a1203bc4f30a6627c2037c6e30b9d016e61b805a806b00d43e0832713e901660968058806b000c278803f00de27bc1058035044101be00184f1007e065c4f7406993ee26cc14b4067806e00a2031c9f51a120d74007852e80b7016412a8102808f02dc0234059986e0de4100810280ab023417740538172011a025c14313e500fe4f789f3006b000c06a82f1007e0fb400682f302d618744f684110826031c01a849302ea0c2427f808f0aca11e2014c053000601544f984f301aa27bc02c81cf00521044209804a80b327b44d489e90b521d7c000887d0fd20b7c079829c809b1a34026405593d21d2c00085a9135209a409589f080a7018c000404d81a216d40c9804c809f01ec266802f04fe151434680ef0572013604e8218804716fc6b68022806f01344f74023804603b401b403d8fd212aa01ccd970a5e09d414d85a7007100c60918030807300bc05840379ada35642d3810103e20cfa018c03d06b6014a011cd59046616fc6ac85a7020203a40a0402189fa014200cc0b703ad004e266825b021100262a084b4800b09e40c681fd06fd0006000853313e10006001800109e627cc4f7800d1bce27bc06a8003000227b423582e906ba13cc63b8b5f038627cc0188c3703962fa40e2801b064a08bc03b8d1d030616e422a824507d213c46cb834d09ba13946b6830f0d0201746fd82c30c6a08fc1ac800517fa0534028856d052a00bc2a28c4b036a141419782830b4e09fc34680d1043202740d58e150b6a036c6ba8d5904b100065af81c30012082c4f989ef006230dc0e58c4b13e231dc00180d5041e084417783e91bce35b40c08d1d06ba11ac13782f302d600340d48dfb080227b45f48001027e016c0da803904ae006c2c5863503aa06e401583550ada1a7c11f82950a0a0cbc14185a7056615146ac80d504b235d42ba868d01a20abc04e81ab1c2a16d406d8d97018d002e4f98061040a0cca004c9f10006035417483f1001227bc133868108d6187400682d105920b0c0d4835706b227cc10b819705320114041841304361484169817904fa04141d380d9051612ec085864f1366037a004c0090006251a004cd6d16be2fa40e281c30392000c4f6834b13de00c461b80d50d020b240e78413049a31dc00d8325045e01dc6ac8d1d0b722ff40a6805104ea0a6c16182671bf622e4122816b13e2060422a835d07d2379c36b8419010e05e42d382b30a8a09046cb827f0d1a0344157809d035638542da80db1aea09642df8d090f8100164f681ff048605540de40038f96000c29989f08007000c0d389f101aa27a4002818113de00245f480ad18ee2ff400980e30f8234240058c37006e02cc5af814d00a235640e181cb064a08bc68e827508f603541ae85bf04b2133400d802b00f627c41338c4b1bf60084287857505b6047a009c003000a356406a81a70012002c4f7835d0a4a02b463b8c3717d22d7c4f88bfd029a02cc62583850a0a00dc0288d1d065e09640e181cb064a08bc0ef81e51ada35d4084801b00560a6c1338dfb0302004c16d811e801327a443e89f111721a243a8824b02da05443e4820307ee07dc3e38977021a167411185dd02ca056c3b483cc800b002c06a800313de002468e8d5918f22d7c0e18c3703962ff40ae8325045e1494625858b0cf609d41ae801b00ee11ec2b6828113d227c4011804f0a622ddc6cb82671bf602cc02c8be7000a0cbc12c84cd04fe0b6c08f400993de002c4f980d5000602b44f88023009e365c6b68c7916be070c61b81cb17fa0574192822f003601dc6ac8d1d0a4a312c2c5867b04ea0a6c1338dfb00ba0a6405980671b2e356463c8b5f0386002c61b81cb17fa0574192822f000614942c5867b04ea03541ae80b3034e002400c85a717ce04d40a6805480cf01645f380f104fe0b6c08f405993de27cc06a8003015a017414c801880ab036c1c281ac809f01744f980d5000602b414c820b117213d412480cd044e058c0cc81bb070604141c5402393661fd44cb85cf06cd004e6ac85430a1a0bac3e0400993d204944af89f1001236046c180a508620504429828700461d741e782a4802321f43f4886a8007)))) (q (q (ReplayFast.packedGroup 6 0xb400783f1038e0662008c01113e6082c4f785f5016d00464f9820b13de00244f48001000621f40cb846b05d20d2c14c805d013e14844f68207051a004409288b913e20fcc0b0889b030e26ec0d98914802b27d422a800d002a27d41748072802b27b42b2803a802711ac000807900ba0fc417c818f05920d1a007c9f3041601e4055400b97fa04bc4f68be90015002601a89f30012001a005c9ef17fa16e4010400993de00d44f9803f001a27b2003c0070f8227d2003c9ef003a002c4f88077000e005434480170f96099c6fd88b9003205440b687f70dc202f4057800901220054344800313e2006403788b902da25dc37087f702a2257c3b7800f0bb2079c3a0803500fa24844d7899f010a10cc47785f110360702004cd1d0f82342401b8c3717fa00241928be716ee13f402c867d025a0174001812912ee018c344835d000e06a403683f10c6a01ac62582c905c208fc04e85bf01160a0c00f8c770232056421d804b010e2d843a982a105d6119431180d3072e004c16b8d6d0aea017c041401f8bf6087a00bc7cb012201dc001800713e2007400a801f004a149401b8bfd06ba347461b87c10032342403187f70dc2005c45c816d12ee1b84344815112be1dbc0f38741006a1aac03e89210865005e5bb805d025e312c192858b06f219f401382a103b205fc63b81190cf62d846ac82750b7e07ec00b8028804f10ec2b5821e803f0d5402e801d0c69005600189ed051200740038027034205f40a980ad011a1f0417081790f921f2c0548203002a007c06e402780160b944f68007004d00a6684805d00ee14946f385b9186e15ac1508c4b01360e140af85051bf60bac1398d5900260acc0348088804b06a40bc401f80060f5443f886a802b0fcc0528014803b1f2c00e829113da22e40b6401d8522001c45c816d004d002e4f8819d001627b400cc24b07ed002e3e3819d07ee067410289f1012201dc001807f0422092c45c86df0bee051c214800a802f01ec3318106800f001c4f68689000627bc3e487c713e2006420480f708760a84090809300ba0d92004cbe70c0a27b40e2811116c2002408c40078f8227d4001800700820a241ea8052801f1f243e3804502ed001e3e089f51a12003c00b835d1a3a14bc1f489f1003a1a243478691000e080c1df83f6803b000c00b89ef003227c419986df0dc20fda00cc0b700e1005e3e089f5000600a404883af1a1216dc0498121002e312c00e87f9003230dc5bb80250396029c6b6800f1bf60fa44f78bfd1a3a1614097835d04c6162c117867b1bce00e200ec7c113ea000c14489f101020104058812101262ddc43587c70f920fcc20489ef04a201741f48bfd012e04bc21d8be91bce013a00cc3f10471005e0018041051200cc1ea805280171f044fa83e91bce114c5f48d1d00c60d74684800b006227c400b8671009e018400340178f8227d400189ef00ce002c01883af003e007400b87c90f8e0fa46f38037186e114c1928be91a3a16e45fe804916ee0064021803309fa312c63b80a31bf635b41c2803c800f27bc01b8067186e114c1928be917fa2d840a685b9025a016c2db8d970006379c68e80410512099c07f8dfb1ab2001c0f18046809f27bc03383af003e007400b8037186e0c9468e85b913ea2ff40018b770032099c01984fd189631dc6fd8d6d025a0e1404e803d845e00f2024c9ef13e21024001876f0276038403840318f96009e4f780030f8227d445c80410512024402e807907e201ac2b2803102f202b40aa8185027a0ff416483490131002e4f787c10122000c4fa89f1006a0f540208289004e013c00187c70f920f2c20480f900160122027c3710f96000c032402793de1f04048800313ea22e43e5807501820104144856500f200c404a8179004e02b40be804e812b01d42b283e70f3a06fc09e82c9014205541a8830d07f9022e14181e0809f175c03c8692808f16fc12c8275009d010e13389ee807b34240078d970d3e08fc28281dd03b616fc0b38293011500e66ac8038806700cc02e89ee8067011c6ac83af051202040908077007a312c61b8b77004a072c05387c713e21f2420487e90f823474031835d1a120104058886b05da16dc0948d970126046c1cd809704c603ac070843b045e27bc5fe894717d200cc33e85b91bce053c0218509019e08cc08b84d70a1e07840098575005e0252023c289010204843e389f10f9210243f48041016221ac22f804707661a3c4f7829f00ba024c04b40b190fe21f422f403d8a6200f431e40ad93da05542c940ab8bf600b2045c02f011502961ad819a8117173404540a38c0a044463b87c70f9219ec028858b09fa313409d8b76813b19ec1ef8c7700120e12041c2db010502462af834113e1023e4f6828902a6062201ec87f07aa00f2046c28903d208d2025c17302de012a022c20b008900ee01d89ec80ab294402a404784f6011a016c02d13e5020e04180e680b7019c02d4059986e0162045c54501160ae40468218806f2ff40338c3703a100a601b8028811b020c04e404d81060132027c083009d00e604180388117020c07740898106047a043cc7713e627b45f38689042a105412740839182265c04189f080fb18943a2807c810726cc1b3825e80fb05c41044077806e00a2034c50f07a100fe03489f3006a27dc3fa806913e6) (ReplayFast.packedGroup 3 0x16fc141802304fe0c3c0048de71b2e37ec1f48545009a036c6ba8d5904b1004e3e089f48023000c003800d13dd002e001800713de0044001800713de060c00784f318ee297c0008077186e01e400580570026000c4f7800d000d004e2298245011e015411d8301057a08fc0b4867a802300344f6400b93de000c003800d13ea27bc2dc8003000e003c2798c7717fa01dc61b8be908a6002c4f8805116ee05345b08061002606841dc400f801e27d43e0400f800627bc003800d000227b40b582f3011e0ba4208848c8007000c4fa87c0800727cc00884f3000627bc00789ed0b1d003e4f9801109e622e4001820b13de)) (q (ReplayFast.packedGroup 2 0x19fc49e87c70f92003c0008207084e11fa007c09b0542097414f400b93de000c0048007001a27b4235800100660052000c00900ee004400089ed0026000c00389ef0306115400784dd09ca0a2405681ff0f96002c61b803709e631dc229801b064a08bc0158d6d1bce365c68e835d0ada1f0414a8d09005e) (q (ReplayFast.packedGroup 1 0x43e089f48003000c4f78007001a27b4000820b09e60a6400240018012000c4f78007001a27b43e08001001627a4235894700ba1fa40d8887d05da) (ReplayFast.packedGroup 0 0x9f10a66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a008204800000040000400000000000010009080000060000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a008204800000040000400000000000010009080000060000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a008204800000040000400000000000010009080000060000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 54, 79, 84, 87, 100, 154, 174, 203, 206, 213, 219, 229, 231, 235, 250] 0x40008a008204800000040000400000000000010009080000060000080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)
