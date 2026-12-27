import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a631c61883)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca1d436865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16629451883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19a2744688b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19e334658c3)) (.fork (leaf 0xba16c2a84d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x5702e)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021f43d85d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x11d80a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba35462855)) (.fork (leaf 0x1d21a433865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de39c678af)) (.fork (leaf 0x16626c49883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21642a849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x110a1f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10d1df)) (.fork (leaf 0x1ea1d432855) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb5563234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e234466851)) (.fork (leaf 0xde19c31827) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd4da2246)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3346284d)) (.fork (leaf 0xbe16c2781f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f899) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19224444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11f88e)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1be33c4f88f)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba24c)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0xc21642b819) (leaf 0x129822))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021c428831) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb155b2b4)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c234467891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19e2444788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd159b244)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1121cb)) (.fork (leaf 0x1ba1742a84d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x610a212422843084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3a473867)) (.fork (leaf 0x12622c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x11e88c)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a432829) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd219c32863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12689c)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a232463889)) (.fork (leaf 0xf617c2d84b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023c470881)) (.fork (leaf 0x17e2844f88f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e42c839) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb956b236)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16228448889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd85a9248)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e32c4784f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728a9)) (.fork (leaf 0x13623c45883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x120890)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c578a7)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422644b889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xe35bf37c)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21642b855) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e2744d81b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba3546685d)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x13783e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac678cb)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233c66851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x4207c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcf597242)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d63346588b)) (.fork (leaf 0xba16c2681d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x6d05a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2022043f861) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc05792f0)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2b45588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c4768d1)) (.fork (leaf 0x16a2744a893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdcdb2362)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c63847)) (.fork (leaf 0xf617c2e85b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x202384688a1)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11b806)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce19c31847) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3946686d)) (.fork (leaf 0x16224447889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xd65a5348)) (leaf 0x1101b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c6588f)) (.fork (leaf 0x10aa13) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x19222424809)) (.fork (leaf 0x14227c48821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x11e23445883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1c23646b859)) (.fork (leaf 0xe21b42682d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17e2dc4f897)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19e324638c3)) (.fork (leaf 0xf21642b819) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x112a23)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d432855) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb355f2bc)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c48851)) (.fork (leaf 0x1ce1dc34867) (leaf 0x105603262))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19a32c4684d)) (.fork (leaf 0xc217c2b84f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f89d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x18624c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc3d802fe)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d61ec3786b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b232462889)) (.fork (leaf 0xf616c2581b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3b472865)) (.fork (leaf 0xf61ac2d83b) (leaf 0x125643274))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbc5712e0)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba35469855)) (.fork (leaf 0xe21a433865) (leaf 0x133836))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xea1942a845)) (.fork (leaf 0x1622a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16625449883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12581a)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd219431845) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227448821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c64869)) (.fork (leaf 0x19626c45883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xcb58f240)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de3ac578ab)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe45c1380)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21642b855) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ca1d432825) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x13e25c0f817)) (.fork (leaf 0x16629c51883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19e3346588b)) (.fork (leaf 0xba16c2a81d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x6704e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3544a855)) (.fork (leaf 0xe21a432829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x114a27)) (.fork (leaf 0x1a62cc49883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdc5b1360)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023f4768dd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023846f8d9)) (.fork (leaf 0xf21dc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb6565234)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x12223c46889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd5da4246)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3344684d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19226444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc6d8623e)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21b43284d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17a2d44e895)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12781e)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21642b849) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21d432835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb255d2b8)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e234467891)) (.fork (leaf 0x1ce1a433863) (leaf 0x131832))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd1d9c336)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19a32c6284d)) (.fork (leaf 0xc217c2d857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e899) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x18622c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc357f23c)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b235c69857)) (.fork (leaf 0x1d61b435863) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2744a815) (leaf 0x144681286))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xdf5b724c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d232463889)) (.fork (leaf 0xf616c2984b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x720d412815) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xba56d236)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ce19c23827) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba15426845)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1a22c448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd95ab248)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xce19431843) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844e891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0x19623c45883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xca58d240)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23646a859)) (.fork (leaf 0x1da1b42682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b21642b855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762744d88b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c437851) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e2344678c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2744680d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc214427849) (leaf 0x122894)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ba1742d81d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x79072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x2022043c871) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc157b2f4)) (leaf 0x17a2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21e434865) (leaf 0x10e615428))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762b4558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2744c895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdd5b3364)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1111c7)) (.fork (leaf 0xf61742d84b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023f470881)) (.fork (leaf 0x14227c4d897) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x106a0b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8569236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16224446889) (leaf 0x141852))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x124898)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e32c6384f)) (.fork (leaf 0x1021842c821) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f821) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15623445883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc8589310)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b43282d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2ec4f89b)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16e27c4b817) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe2dbe37a)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1b21642b819) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1d42a835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb4561234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c234466891)) (.fork (leaf 0x1ce1a433847) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x123896)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da3446688d)) (.fork (leaf 0xbe16c2b81f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x13224444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc4d82302)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10f195) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b924c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d234464889)) (.fork (leaf 0xc21742d855) (leaf 0x12c828))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x4e01c)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da39452865)) (.fork (leaf 0x1021f43d875) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xbd5732e4)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa34c4a855)) (.fork (leaf 0xd219c32849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xde19c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de3ac678af)) (.fork (leaf 0x16625c49883) (leaf 0x142854))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdb5af24a)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea19431825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844e821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13a2444688b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x121812)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1b22844c889) (leaf 0x1458da))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1288a0)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a632c61883)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e2744d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23746689d)) (.fork (leaf 0xde19c2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de39c678c7)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ca1d432845) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbe15c0f817)) (.fork (leaf 0x15629c51883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13a2344580d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcdd94242)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1742d855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x5b036)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13b846))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11d88a)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21a432849) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba16c2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a626c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdc5b124a)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1b21642a849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1141df)) (.fork (leaf 0x1ea1d432835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb5d64234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x107607262))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd55a3246)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3746684d)) (.fork (leaf 0xbe15c2781f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12222408809)) (.fork (leaf 0x14227c4c821) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc658523e)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de33c5788f)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe0dba372)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1b21842c857) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6789f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x10c147) (leaf 0xb1d5c2b6)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234467851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd1d9c244)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a23346588d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x14622c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc2d7e23c)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023c440871)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdedb624c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b232463889)) (.fork (leaf 0xf617c2d81b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x20238460881)) (.fork (leaf 0x14227c4781f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3a472865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a844))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb9d6c236)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x10d1d3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x20230440841)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a228448889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd8daa248)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd619c32863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x15623c45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc9d8c240)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1b42682d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c5b8a7)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722644b889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe3dc024e)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca334628c3)) (.fork (leaf 0xb215c2a819) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762744d893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x10a16f) (leaf 0x1378be))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c2344678c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2744680d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x122814)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x2022043e879) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a432829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d62bc568ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1aa2744a893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdd5b324a)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xf61742d853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023fc70881)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb7d68236)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x102151) (leaf 0x124818)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021842f851) (leaf 0x12f82e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f821) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13623445883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc7d8830e)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1b43284d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x14227c4e89b)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689288))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b21e42c857) (leaf 0xeadce252))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2744681d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d432835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11a804)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c2344668c9)) (.fork (leaf 0xd219c23827) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe214426849) (leaf 0x123816)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1da374688cd)) (.fork (leaf 0xbe16c2b84f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f89d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee39c63867)) (.fork (leaf 0x18628c41803) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc4581300)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d61ec35863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10e195) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdfdb836e)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d232462889)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x87)) (.fork (leaf 0x13e26c4781f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da39462865)) (.fork (leaf 0x102a03) (leaf 0x125643484))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xbcd722e2)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22a453889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a625449883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12589a)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea19431845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xba1540e815)) (.fork (leaf 0x1822844e821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c54869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcbd9031e)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646a859)) (.fork (leaf 0xe21bc2782f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722844c889) (leaf 0x14585a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x128820)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1aa324628c3)) (.fork (leaf 0xb215c2a849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3ac668cb)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c66891)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xee15c1b817)) (.fork (leaf 0x1662ac51883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2744888d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xced96242)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x6a054)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043f879) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21c434865) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c4768e9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xdcdb224a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x105159) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023846f8d1)) (.fork (leaf 0xee19c2b837) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb6d66234)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ae35469893)) (.fork (leaf 0xce18c23827) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da394668ad)) (.fork (leaf 0x14224447889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd5da4346)) (leaf 0x3703e0600b91682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1be17c2b81f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1922a444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc758723e)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b43282d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba3544e895)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12789e)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca35462845)) (.fork (leaf 0x1b21642b849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2744a81d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d42a835) (leaf 0x138840))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e234467851)) (.fork (leaf 0xde1a433847) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xda19416825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x140850))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd259d338)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ba3346584d)) (.fork (leaf 0xc217c2d84f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e891) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de39c63867)) (.fork (leaf 0x14624c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc357f2fc)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c69857)) (.fork (leaf 0x1d61b43584b) (leaf 0x110619430))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xdf5b736c)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a232462889)) (.fork (leaf 0xf616c2981b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x85)) (.fork (leaf 0x17e2844f81f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbbd702de)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235469855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xda19426845)) (.fork (leaf 0x1131a7) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x340580a012223846010) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd9dac248)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xce19431823) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a473869)) (.fork (leaf 0x15626c45883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcad8e240)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac568ab)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722644a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe45c124e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0xc21642b849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c437831) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb0d5a2b2)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15e2444788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd0d9a244)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xba1542681d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2102202402803004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x2022043c861) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11e80c)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a432849) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x20238440861)) (.fork (leaf 0x1d62b4558a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1aa2744c895) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12681c)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0xf617c2d853) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023e470881)) (.fork (leaf 0x17e2844f897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43a859) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb8d6a236)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce1bc33847) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1722d41c835)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a224446889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd7da8248)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c6584f)) (.fork (leaf 0x10218428821) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e899) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x19623445883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x120810)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c4c859)) (.fork (leaf 0xda1942682d) (leaf 0x114621440))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da394568a5)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe35bf24e)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc21642a849) (leaf 0x12a824))) (.fork (.fork (leaf 0x760d419813) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0xea1942a835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb4d62234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466851)) (.fork (leaf 0xde19c31847) (leaf 0x106605262))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xde19c17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15e27c4780f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd45a1246)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3446684d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f899) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15224444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11f80e)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e2644b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b9370)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d236464889)) (.fork (leaf 0xc21742d84d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x4f01e)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021f43d86d) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbdd742e6)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd219c32829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdbdb024a)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xca18c22825) (leaf 0x130830))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xea1541a815)) (.fork (leaf 0x14e29451883) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x10e1e9)) (.fork (leaf 0x15a2744688b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x121892)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ba354668c5)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x10e1f5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe5dc4250)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4276413895ea13728fc052846302254266520870f15c61c3284bc3bd20614256352870ca1270c341ba50918cca199c52c508f949620444b78942a11b3cbc818508b822e28fa844cd431a8a421e414830f14894216692903f1a4d420e0f28a40a10328fc522804506fa3c3408b507f947e044c77f8118a0fb26d44d98a41009e2912784c3551e120d727d0cb8b171a416e2ea8091148d41562f680a91485415e608903d182541966178c3120c31ac4520817b0d66290a82ecc1f1532308282ccc4b03463132833cc3d208a30fa83ccbfd17f62f3c5488bd0a0e72f940808be6a0f741ec5fb8be517ce41b483d907120c62fdc8398ba5176a2f1c83d906320de2fdc8398bf917ba2f7c5e78bd117862ecc83c8ba2a0db2ee45468bbaa0e72f9c5f28b9b150a2e7283dd07b20e6418c5db9071175241b45cc90691712419c82c905d20c2419482b90551dba3b6c58c5055a0aa2c9a82bd057166941968328b3ea0c341845a6505da0ba2d7282cd05916d9419e8338b7aa0e7418c838906f20d241ac5e58bcd17722eec5da8ba5174e2e6c5ce8b9517062dd4839905f20b62d545ab8b51168a3e845a1507396ca2d7c5b0810b20e541ee831907120de2f845f18bcf17a241dc5e38bb5174e41e65c98b8b14fa2e3283bcbd1179e2ee45458bbaa0eb41d45a09039168541d682d8b44a0e718e451f50639756410c5d65071a0de41b45cb506fa0de41c4831905f20b62d9c5b48b6116aa2d5c5a88b451f3e2d0a838d06b16ed41be8348b84a0db41b4835906716f141b68348b86a0d72dbc8208b70a0d32df481d8b7ea0cf41648318b6aa0b3417482c8b5aa0bb418482e8b4aa0c341948308b3ca0cb41948338edb1db22c5a833d0551649419682b8b32a0c7416482f8b58a0b3417482c8b48a0bb418482e8b3aa0c341848318ed91dae2c52831d0551645418682b8b30a0bf416482d8b46a0b3417482c8b38a0bb417482f8ed71daa2c4a82fd0551641417682b8b2ea0b7416459b905b20ba3b4c7688b0ea0bb415458e505ba0ae2caa82cd05920b63b547698b10a0b7415458f5059965a415e51c8b28a0ab28d458d505380122b64005505180122b5c005504f80122b54005504d80122b4c005504b80122b3c005504980122acc0055047800a29a40035045800a299c0035043800a29940035041800a298c003503f80022984001503d8002297c001503b8002297400150398002296c0015037947628dc52a5035947228d45295033946e28ec5285031946a28e4527502f801628cc004502d801628c4004502b801628bc0045029801628b40045027801628ac0045025944a002a811ca230015408650d800aa03f272c005501d9392002a80dc9c700154066494800aa02f249c0055015924a002a809c83f000d404641e8006a01f20ec003500d9072001a805c837000d402641a8006a00f20cc00350059062001a801c82f000d400640180029fff20040014ffd8ffe000a7fdc7fd00053fe63fd80029fef1fe40014ff58d82001a7f9c6bf000d3fc635e80069fdf1aec0034fed8d72001a7f5c68700053fa634280029fcf1a0c0014fe58d02000a7f1c67f00053f862ff80069fbf17f40034fdd8bf6001a7edc5f9000d3f662fb80069faf17d40034fd58be6001a7e9c5f1000d3f462f780069f9f17140014fcd8b86000a7e5c5c100053f262df80029f8f16f40014fc58b76000a7e1c5b900053f062da80069f7f16cc0034fbd8b62001a7ddc5af000d3ee62d680069f6f16ac0034fb58b52001a7d9c5a7000d3ec62d280069f5f15e40014fad8aee000a7d5c57500053ea62b980029f4f15c40014fa58ade000a7d1c56d00053e862b580029f3f15a40014f9d800e159c0024f9b800e15940024f99800e158c0024f97800e15840024f95800e157c0024f93800e15740024f918006156c0004f8f800615640004f8d8006155c0004f8b800615540004f898006154c0004f87800615440004f858012153c0054f83801215340054f818012152c0054f7f801215240054f7d8012151c0054f7b8a8a00227bcc54300113dde2a080089eeb14fc0044f738a7a00227b8c53100113dbe29780089edb14440044f6b8a1e00227b4c50d00113d9e23780089ecb11b40044f6388d600227b0c32300093d7e19080049ebb0c7c0024f5b863a00127acc31b00093d5e18c80049eab0c5c0024f53862a00127a8c2e500013d3e17180009e9b0b840004f4b85ba00227a4c2db00113d1e16c80089e8b063c0024f43831a00127a0c18b00093cfe0c480049e7b061c0024f3b830a001279cc18300093cde0c080049e6b05fc0024f3382fa0012798c15300013cbe0a880009e5b053c0004f2b829a0002794c14b00013c9e0a480009e4b02f40024f2381760012790c0b900093c7e05b80049e3b02d40024f1b8166001278cc0b100093c5e05780049e2b02b40024f1381560012788c07500013c3e03880049e1b01bc0024f0b80da0012784c06b00093c1e03480049e0b019c0024f0380ca0012780c06300093bfe03080049dfb017c0024efb804e000277cc02500013bde0028023000d3bd60028021000d3bce002801f000d3bc6002801d000d3bbe002801b000d3bb60028019000d3bae000801700053ba6000801500053b9e000801300053b96000801100053b8e000800f00053b86000800d0005) (ReplayFast.packedGroup 6 0x27ac39b89d6a4e31a94385526f920a23fc52c526d8f221e3c8825265a07e0cbc932526b912a2962934ca4510e621f42ca925b206e223452c525b9116496a933c99f1309499617782e6a4c7262c5848984a4c317343b4525f92f2259a8dbca3d089611048db9102a4bb39742638e5ea4b7224481b525993362622805ca4b2022402c4a052578c0a15fc2bd52559156172c2e352538c5e440a928d06120aa1de412c524f8c061814819524d908626644c4524ba23240ca924c5cf207622ac2ef916aa48f180c8fc4fc194821c247f68fc1206d491652392411616233a921ca4b12862c044a25241918e291a91fc21514ad3fb652091d91fda1c2291ec3a7073a40d291dca410fde1aa48ec523989ea3c2291bca4304c2096404e903504ea09c452b5235806e0e9c1ab52339486149c91692319486479c917c09d206948b6521817123d148ae6f38de9232e23ec5235025947a1f4c8129142a453084c0de5227949a274458589d6a12f0eec84b522584c6290a911cf131e2e090a910c98515f2263290fd2151495487652290e1206a0114898521b949a28344e84f5587ee3d541fe52198892292290bca4508c6012c1ba521593da2932909ca3f0c963f4c908c657206d483e10c821b2061482e1ae8f09149612442448f5f241548364f489d8a4173cfc81a52098a722922903c449214a48163138a3ca40729fc123520184d2057c12451ff8a2e09b412251fd82ee09628fdc21b00ed47e6425884d2065474e8e98051148147de25e84bf206947d606580cf206147ce522837b06fe29d48be8a3ea3e3291c4668b01119d3f4e51f864b1fa6191a8f7d0e106ad47b64648a46a3d724fc52551e984d209828f3c25904be3cdc8f2c26b2069478e4d0899b1346292c17c8354a3c3022c07951df9cba25cc72f51dd91ee23f481b51db848629e412351d98e0a29028ebca4b097e058424751d58dde070c55281bca3a7014c2d18a44a3a30c1420b83f8a39f19ec33e8a58a39b172c31051cb8e5e1cc452c51c99e6a40d28e3d17912cd4716753852b1d51458e74f8ea122c627c452351c38e1a2b7c38551c191de23ac81b51bf908e26128dec51f07bd46ee54e81eaa2b726cc8ad51b9a29627428dbc5cf148d46d61bc8a44a367321464d51b1999e09bc66851af8cb2196c8bc51ad8bc21e128cfc6ad233d46ae5708650a353046c51f51a791a2291a7f2cfc31fca40ca8d2ca430fde179c3a39156a2a728148a94fdd947a3f747ec861ea347133452b51a19482452454f910ea33f283c8cec961160625928cdc6ab12bd464e44d9192a3333a2c8268e8ca32f379c2068de8a32b397472f897912f640da8c9c65b1255464608e8a3ea31f28fc5408116a0ab029c82a8a3ea31b36ec6e7518b8d9626f44218988a31338948258e26a30f26f44c751819d5646028c2ca3f059e045a8c1c789148545868b08eb4a30345847595169a2d2291a8bfc96d12d629628bec91d08ca29128bdc6c50d56447a8bcca07140229628bad1750c9945de51e87c90c0e188a8bacadf0c9d45ce50786a712bd45c650387ed145145be368898aa2db24742ce9154a2af455c521516b8c06171a8b4c3e315720f928b3c7150e3229628b2ce5d0982397a8b1ce9f0a423a828b0ceaf209e3ac28afc6af12bd45568aa8a3ea2bb14e4524515b9342210c4c651598e961d248195157941e1abc3bf514b915e452a8aac64715d619228a9ca0b14b145463a387452065450e8a18a3ca29f3f34819514d8d96263a8a5c8ad206545260f78a40a28f1c1457a8706a28b220c4428a58a2871884575861ea2831f5c88a50998dd2426289fca031412296289ec48d1572123a89dc3ad087544e68009032a26f290c3a18a0f0efd44d629c913393421b2c4de8843130d44c6522912d157a0de2897c539136a262a896c37d148944ae8278532a2530b3c1515127865a0c9c8185125811e175c5235123949612242488f3f097a40d2890ca4314221dfa88fd03d0e7e1a44344511d949a1cfc4f789d2a237290c0b68262a23329043558704a22f40f434886cf0d11445610b82a2a227102c2039034a2231b1487e510f83d22902886c877160621ea885c9ef13e60f7a884ca3d01160aac07b5107949a2bec4ec5105910e220481b51038c4a28f2880c8e311ca40da87fc629147943f63558688a1c717342e890e3148d43ee520870f15e21c2287cc121024640d287bcaaf0ed143d6409896f128143ce45188a7206543c652182631542097a877c449147943b643c8a44a01b291c464900d119943ae51e90e7089e40c41768354a1d30edc1da9030a1cf28f422790e5810203ca871ca3d089e023c07950e187060e2481a50df9d9e3b7a842d0851a6143768428d2ea1b7421469650d9a10a34aa86bd0851a51419e8338c48a1ab419c62350d3a0ce3112868d0671885433e8338c40a0cb419461d50cda0ca30e2865d065186d43268328c34a18f41946195057a0ae3072862d0571835430e82b8c18a183415c60b50bfa0ae305285ed07b181942ee8318bb4a173418c5d950b7a0c62ec285ad063175d42ce8378b92a0d341a45c150b1a0d22e02835d06b16e9417e8358b72a0eb2d9483a905f16ad42be83a8b52a15b28ec41550ab946e1762854ca390621429e51c8056a14b112c52450a385fa205c52550a193de174c3b4509f941a)) (q (ReplayFast.packedGroup 6 0x40f40d2817502a9414e8298a28a39b28f430591cca2d740ec8b5516da2da28fa8a0c7c9228145c68299170a77b14e44c553bb932a26b44c453b98556445287ed03d21f9444681e9110a76f0ff455f83fea4fb035c81d80a10762087c93e53b588022a0c1fd53b3947a188c57390fe9eb3292c7ac8f5f09194ec682284bf02de07cc0b08190a75f070454a81c2a75b1fd482989c3123628a28c7d18f235144f689e8a4aa757410c05f53a98e1229029d3c78714854e963c18a42a7471e1452153a18f02290a9cfd0490fed4e763858a40a7371c34520539987be291a9cbd03f1009413682689cca72b25045255393a09e28729c8c87314894e3e07b8a3ca71b10ec524538b8c4228f29c4c61f14794e1e3118a3ca70b410c3005383919e291a9c0c8cb148d4dfe8308a3b0d694df681f82e6a6f723345235379a08216da9bbd04b125544368868a44a6eb21f4522537390ea29129b8c87714894dbe2448a4aa6db40f40aa536b87ba291a9b4c3e1148d4d9e1f18a46a6cb0f9c5235363a09611c29b0c3e5148d4d7e82286c2a6bb40ec03b535b81e228f29acc0fb14794d5e0798a3ca6ab03d451e535381f228f29a8d03900514d3e0f58a40a69b411c192534b8922292a9a4c48714954d1e2468a4aa68b122c5255343891e292a9a0d04503214cfe8268512a67b079c520533ba08201ca99cd03d0d114cde12e8a42a66b097c521533384b6290a998d04905bd4cbe1308a42a65b0ddc522532b928a292a994c947149541468288a26a64f0dfc522532586ea2912991c9d514994c864eb8a4ca63f414c514531d93a2293298dc9d914994c664e98a4ca62f045451f5315822628fa989c64d147d4c4681d85c6a61b194451f530f8c8e28fa94cc64f147d41b63248a3ea5db192c51f50c3a1864bb46028c0717fa2fec83c906d25da301483c8bfb17fa301c32e8a3f17ce2fac5ea9299177203845dd506d947a04a45f28beb17aa4a64834cbb91776035452452eda5da41a45f38be520da41a45f2930f25da4c3494c8bd7177a42d49418fa12162417c94b90af169e29bc5a8530fa0d22f949768a3d17a22f549869298a0db2f3c5ea906d25314c365dc80c9177547066f391c11bd14c2e5268a0f0e86489a984c0dd01b240c2983ca3d0f8e174c8815177947a16248bb5305948205b40f99148a60728fc16a804902254c0663f871b19014bfe1d6911307d14bf608c8a3ea12b29043899094a5f7290487d8fed0e2e40da97cc8f311f2296297bca4506ea0de418092f59e1a40d2979c9b525e3262c5838982a52f4a5c5b15069a0d22fba8b1d1631d494bbe8b18ea2a5db41a45f84fa19f422e3a941d283173d4bae0fd872b14814ba64d6898aa5cf00dc7878356a54f0cc419a8329254e260a972ca43014a0b5494352e38e0e2902970c0e3043e4b4a96fca45135e263480e90eca5bb091454d8248a5b713fc27b8a56a5b33a044db8e82a5af058c7a28246a5ab365c1c58d98a5a740ec1db927ca5a3333c3ca8cd0a59f379c4738de8a59b333c3cb8cd0a59741fc81a52c986aa3d641ab52c78e52084c81b904720694b1668590751a114b0e66e8cdf199e33446618ab119754b066cb88891b314afe47a8a58a57b1dfc5214f2786ba29b41ac4f299e523c9c84152bb85f2291a95cd1d30b4228fa95bc99b24c54ad652391132567291c1d6844107cd4ac60f68a40a55f05dc0ba8a430fca2902956c9e713c22962955ca4b13de27cc52382f909114876522832908c24872954c9bd23f2260a953c9bd14894a9652582f90a3e1222951ca4b05ea12f424652a18ba6175c51e80fb14da03da94fca43014a4a762939286a243290c2f59120a5371b3c3699032a0eb0b341698a430fe628fa85eca410d5e4762839c16723b541de0b382b5037d418e21188e7148d41c61bd8a44a0df1b843719032a0f740e42bd50b98dba1b5c81950bb9e623d3c818505794861a9c3c78782a0cb28fc8458a830239419e204840514ad41766cb83971b314a5694a905d20ce41948628c2d20ae42ec85c907b20de41c48318c0d17f6303c5dc907720e62eec5dc8bfd17f62e2c5c680e70c2a28f2839cb93174e41cc5dd8bb917fa2fec5cd8b9d01fe18b451f5073976a2e8c5d98bc917ba41cc5f950b9a1722f0c85e907917b142ee85e907921762f745fa907b181d417682c8c56a52b31a4633929520ba316294ad0c51852433486a906ba0b23152862d0c520d641a45fa929521762f7a835cc0b20d22fbc5f28be718122ff45498bfaa0d34a545ed8bd920ee4a6685b8bbea52b42dc85c8bc4a16f42dc94a929920d241ac94b9074a5333e845c85295a5062e8294bd297252a28fc5af85a116c14a5e5229297252a28fc5b0859f16bd4a5e5208b6100aa2d7a94acb5f23a62d82949cd1720923462948cd51208e354a947cd5f1ac20cd4524528da51a28fc70d84671c314a3670c917d1c354a2e73b84f51cf1458e8b18ea1242a3a7a8b1ca4b22c62932859cebf20a23b02944cec720a63b2285dd0b9179242ec9419071174942e685c92891f4242ca944d28317453e865c58fa1147a02345c6528784b2290a942cccf050e3342941cb9b20aa2e72940cbfb17fa19e43399036a4ff290c35787e5226d49f60418076a4f7291c1d782ed07cd49e652081e51e6a07a293bd03724eb410c81a5273949a) (q (ReplayFast.packedGroup 6 0x2a5c0e354b1948e0bdc2039364a95f4b24a3281c0a4a728f42e5925322d552b62f086550ca552ae2c0907aa953290c134816d28f9529e2c293b2a94b4154052930ea9473f4c9768fbf291152869c89371200a3f027f0cfdf1fc24e7aa4fc47708ea40c29e2c3bd019a4f12a4ec6db137a260aa4dc357156e0d6aa4cca4304d6027499b5497a06e441440f9374a92b4cac80791eaa9271f14a48c6d10f81523e2f08791291b460c57993a2a91707f41019112a91325bc4b89036a90f27ac98c5485a0b628f2a41c1f7290300dc9d7547f94fe4d82a3eca43265e2a1c91251bb948246ec8875215a42a4c628f0ca3d056a4782a3dca4728da51940439168a8f3292c0b284ef05f24a945689348a8ef41542f483faa8eb0bb49be5473805a03440cb9350a8e305840e2546f80625182a36c1f303ee444aa35c17326d951a6277816528cf06f455181bea8cb07cc0fb9034a8c7022c9cc546185f213bc1aa545f8da2268493153c5814601fc9e25215a42a1484525545d806e07dc0e1545b8da24adaa2cc2b528af05640df5455949a27a498c54538c1e4c42a28c4531212291aa27c08b148d51364109396a897088c0ac8240a8933ff44af54479ffe257aa22cdf31bea465c6ed94439b7a371a9acca3d26b229ec9aa54419c7e394aa1fce3f1c9d3e867198e111f4150f66f58dfea877370c6ee54399b86375aa1bcd9d1b6550d69478d86a86735c46c352919ae23632949d293252150c666a8ce8a7b3335467753e1a7ae32fa86bcca9197d434e6548cc4a17f42fc64d5059a0b231da86ccc5d18ed4f9682c8c70a7cf317463853e9a7c64fa46f653e3a7c64f9c6ec53e3a7c64f946e253e3a58a4f8c6da52c5a1124b146cf5089a51e42246c4528fa51e436486990d71a754a3e9478d72a1b34f7c86c93e11a014f7e9ee93df19d54f769ed93dd19ad4f6e9eb93db19814f5e9eb93d919554f5e85f93d7193942fe86390bf190d431e82c90c718e54166867905918bd50be7718ee12072012c8938028a327240c8259192a85b45f448f542ba076032c040822700ed49de1d3888f11320e7493b52c78e42082c9635429938a1adaa13ca191059509651087a8a847287c4ff5421943e25faa0fca1f0bb5458e16b805ca16711a402d528b8a5a109a85bc53b0755433686690b6a50743345f592832516300a867d0cd219e42cc5f65199a332458a946d28d22c54fb68cc93eca83b4a349f6541b9cb639aaa0cce591cd5505e72d8e68a82b396473454139c72392aa08ce391c91503e704905ea81b37946fc540b9bc637e2a04cde51bed501e6f18df6a80b36ec6e854039b2636a2a00cd951b514ffe6c98daaa7fb36546d553fba18235f2842ccf521094fe667b9084a7ef333467053f5999633829f9cccd19c543166518cb4a52b4a5464950c3a52a324285bcbeb219d433686690b7178143365de8bd6a1bf3adc86f50d59d6e3aea9f8d3f118f541ae9f88c78a52b4fc494a8c7ca1a3434463053f1a7e241ac86a90cd2186431461553f1a1a231929f7d0d118c5437e75c90dea2c33ab48b051639d3a458a9f6ce9b22c54bbe74c92eea7d73a5c97751999cea4662946ce7323314a5e7389296a15f39bc857505f9c2e417a858ce15216146267099189251a387a8c4d1891c554fa66ea93e79b824f966d893e39b364b166c29089a51e35ba860cd412181432669f90c8a19734f486552919a72434a947d0d7251e4a4469b90891a8d4a469488d54a51f4a3c6b150859a0e421286ecd0521b9436e68190daa52733fc86c50d7a7c2435c9498cfd258a3432949d2931a354f8667393df99a64f7665e93db994e4f6664c93d7990642fe63790c7a0b2316a867cc01250541669459059219e431c6118bff217d416682c8c4ea5172fa4859cbbd17a542d65a890b4a5132d3c85a50dfa1be4a248598ec4a5134a2476650dfa1be4a2c8598ec2a5174a247655199a3323a249458e7ea33346647495297a52e3a1c9458e7ca52f466474850afa15e3a149458e7aa15f4664747505fa0be4a34711505fa31238ba858d0b1251a3882858d1891c593e867d0928d1c393e868c48e28a18343047d090891a9d3e869488d5ca1834a3c6b550c9a19243048448d4ca1834a446ad50c9a51e35a2865d0cb219242246a550c9a5223562865d28f1acd434e86990cb21123522865d2911aad434e9478d64a10b421486992c51a29434e9498d22a1bb437486992c51a25434e9498d20a1b7436c86992c51a21434e9498d1ea1b3436486992c51a1d434e9498d1ca1a3434486990c3184e432a868d05918a54a0e94190d1219243046125283a0b2314285ad0b525063e84858905f215e4a5a9eac58b007628f29e9c6950e7e4ce2935ce0f214a38328bed17d08ce28fa934c78d148a1e443c9878f24d2207c81b859510ee496c93553d19e0a048c7868133147a0d5c8528624a3df06b40d78f4123dd495e94d91f92066166c92b51e7a3ce290a8fdd03b013e47ea9e7c2a902ca091a95fcde71bd248ac95f525f903e497a938ca410e2649c29e6d03b00fe01da9e5d03d08ee056c0aa5201a076030404f8076a55727ac9555255a0764952901c26902be480c90053c9a072495a914c03724514f1e81d80a300ed4f1681d91faa41b483452651e9948605b48f453c3a09623cc49553c1a07602041d88076a77f) (ReplayFast.packedGroup 6 0x431e85a9289218d433e85a9289219d433685a928921994f5e85a928927ae3312862d0c32189507696c941ca3334b648cc53eda5b24fb294bd2d9252d504e7189412a82338c4a0850b1a4d642c282fd26b1c16417ab16ce311c6958ae7188e36ac53182c3069032ac4f243c828562582ee4db2b11c2c927715886818909706160fdab0fc7c72c0d3c1e0df8f07038958760d281a72061586e52382f908820eb49cc5619951e0a8ab0bc6050dba41eab0aca472066580440491eca957181436e94aaac271b7c95456098afe160c2709608ac2346c466e560f9322265c52c560da06e522440f8962ac17574c9b18a56ac1306840df56078fd21b6c3e056059046547ab01d38115fe4deab00c8a9115640caaffca3f018e4bf2afed5ef1eb640d2afdc039056a51a2afcca47075a444c8b455f79b2e49dc6cc55f5805e4d5aaf9ca450b3a27049c855f1999e0a1466855ef8822106452b55ed871200d41ad55eb865e0ccc81855e9948e022c28f936aabcf29343a18a11263957963a18a429f6f290452289bd1f6e5382af1ca43141e1abc9d355e197fa19745fd506997722eec8348609147941e65238dbf232e41e2aefca430a4e05e499955dda0aa179c521852b2669576e29c8a48abb3522499555d7a3be3992aead289216a431c8d990bf260231b2ae9c385070e295aae8d0e106064c9aae7c08b011a47b29a9ca3d26aa29e49a955cd810a09ac12455c982ca5722ae5ca3d0072113c8f055278a3e549aae4c03909de0722ae3c7370e7a290c11482c70545571652292d51b4944ee52484452275570e718926b1c7a292c6c18a451aee362c6d38db91b96377c6f98e05216238dc72295bf1c8238d48c48e011bde376c6e38db72b834b546d055bfa5b2395caad941b27da4a5caded16127d64604ad855b9ab7256ee8378982ab7321044229032ab6f2684a7955b59086262294ac9991319430e85a90c3252a55046355295a0d64a5285acc1f02ce3082944d289007a42d2ad9d571147956c675e90dea9b3536452355af818a067cacb55ada6023162acac19f2b2956ae52385d111fa4902ad4cfcd1f924c3aad3c04100564d42a38c1f328e15696522888729c1568eaa194b12069568650789daab3f0c1420393b4ab3b2ff40948bfaaacb55944b2559b901647aaa78d4f11481566681986ad222d565e0259595805a4d42ac9ca4d14224c8aac8cae5270d537e52185e129bd563e32c865b14b1536ea6d8a3ca147291c85185d323d9563657391a6a0b7416c2e99168a42728fc81b8595242552865228a41137a167485c94a0ab1728fc32a85e126255626015803f26a1561e2f3916aab0b28f43e885892285560e4d0914cab03209c4b4557f935255f62788a4aaaf728f432c87cd21fd55e63e687d3228955ce1789572aaef29144de859d272155d6520804d1482140c0bc81a72105541e81990b90d3e541aab9c30926f955c6228890d148d55be51f85952ad155b60189350aad73efc7dd9388aad328fc2f59154a28f451c5205567904640caa7dc09729f55596804895eaac7198432f8a58aac3290c50794bea403020490055239412548aaafc713206d557638a93a8aab7399473391651c9a3942aacc333065e546aaabc807272d55561d38352aa4f022ca935553999e1e6c6685283a60231b49f350799b8e46b66ed8deea4db290c882926d23594336866907925055546199832f2a31553e19f8341037d5536944803b2169552e6d095499aea362aaa3cc7f0e5a3202aa2c1952a7942863e890a0a71f4e3c7829356aa87291c043840b22d1550663f81fb190154fe6f3841d1bd154f681a94652a7700cca5954efa9de2912a9cc527061a0fdc5668402aa6f290435289651fe64e6aa9ace411ca154ce51f9531814a4c52a88d51114813ed652090bd0d5e3ed2a97cc7f0e523202a96ccc32a5732946565529a10e1002a93c16504813f46667879d19a147766f391dd1bd13f5e7eb8fd126f5549609f9034aa4726e48295521934226127edd1a71fb647b2a8fc809272d547619c83372061546e11282272061546610e821f2061462e4d0918aaa2f31fc3908c80a9db12eca765515999e1e9466855138d164ce2a88c6af136a42f47dacfb5273554063c69500aa1f29148be845d26e254362ce8a3ea97f290c3c794bea24b44942e99356aa172ff45fd813d028640d2a84d3392065540ea818a3eaa0f40cc3469338aa0b40dc880881d11c1540e1679314aa031e4c52c54ff9b9653f66ef8df2a9f701e49ae4fb79f2e3e4c7db8fc0a9f334cca628d34a9ef0134a3954f5932a267c52c54f3a5362612a78c9b5217953be41389b326e9418e8319034a9db12e452b54eb8f2240daa74c7912709539e1648a3ea9cb1b143649032a9c732b466154e1948a165c4de90eca9bf1e449d14ff1a3d63fc499454dd9fea3fbc9d354db8b0e195c90254d9a20240dc4079382a9af28fc32a85e326255356523881513f647b2a69c5e92621534651e85d30fa24e2aa67c7c92969487e291921ea99b4b94a65906112bd532e521852702f24b92a64ca3f01be0b2498a51b7912e224c52c548fa91e290a877d0ef089219548db54c7819a034481854c5a1460bec52354c3935e26444c654c1a66e2a7499a54bf8d4e4e9aa5ec9b9263d52ee4d794b993262632a5bc7c5296b1b1c3e054b38382)))) (q (q (ReplayFast.packedGroup 6 0x26d42838a40aedb03843048a3eaed703843098a3ea92f525c522572f9f2a5cbabb4cf9123f253149cb5583936a560abb3ca4d0442595aaecd5d91495587e303961eaecb116c5245573866e0ed4ab95463948e147ca3156bd93765af2b48d21f2d215a6e90f969aad47487cb5155c9856a5722acbc0c32b2d58164209604aec7292422d83292719547e423951eaa1f116ca8757618c0e1f7432c92ecaebf29344f489d2a1eb43d45255109947a1114884575da43e27f2a55c849295556667c89598aeb7223c91e8899217d59d62689674ac07580c5235595819e5652bacc22701c60ef49e35523922a548a932c47507760c2c93250aba90a42aa86cd3ef21b15d5e1d78402aeab28fc04c92fcae3f5c7c5215753a0c21abc91282c914855d46506931aae9f13ac2728a56ae9b1cf498c574b9f4a40caba4c9e914995d1e3f28743299d5d1670290b0ae8716748ec5741948226d47f6572fae5e292ab9fc04d26a15cf615682a514ad5cee81990b90d521cd4b965737ae6e2932b9cc9e926355cde45289ef0e6e564ab9ac0e520614f562c493d506a95cce4528a4cae63034c07e572fa9121a6c9ca572d8d2a4ce2a55c59929555cae52182c702e64892b94d2112409585e2cc9616ae4f559481b5725aba60d72b90ca41148a5c84abb572392024ddab90c82129415c7e16490f0ae3b27e4828571bab3240cab66d6cd14955c662be907aae2f038c9ae55999f1a3e2439a9598ae2b28fc97e8a7323515c4e9359410ae2335b46ba570fadd65bbc52b570da18e58bc8d9954118d54ae695c859f1481464651f92fd14ea4642b85cf131e2e0912b84cdef2e0f58b47009188a9833bd47768a4323ca0264a6051cb98fe472c6405705825e197451f5703947e013c8c25701a982290ab7fcf1f1e4a0912b7ecf1b1e420912b7dcef51dda290c16491e6adf328f48818adb2409557e38b955eadef1f9c3e056f59dea3bcc5fe8bfb2a1604bc51e95e1147d575e5258e3b1c82395ca0d941d22c256c48c093eb2bae4a5ab71cf1b2dc55bce3f38a3eade327dc82856ef9b2e0e946cc56ed901a4e5ab75cd990742365ab74cd97158e3662a1ed43d1f415b9e8ef8e512dcb38f472056e39e42090a9b8c59d26e15b863708982adbf210cabf898cadbb071c53881c4adb7110452356d9825219cc51e56d78dae26d44c556d5947e0b2497e509d93664272b69c19d033e40c2b68c9b52d9f42e44c156cd8d3a266c8f556cb9eba40d278ec2411e3a091ab64ca4319724b44b63ccc319b14dae51e8bd126d55b169d28ae9274d5b0e79193b6ad8300ccb5fc1f703915af63fa9052a3cb09a48f252cd999e3344966879f14b14b0e66f92c31972330ab5dd48912c941c65229071157646d2b5cc51726cd45d68ba8a3ead6f283490656b594860b241368525014a4cd2b59d03123ea4d42b58d5531fa240da8feca430a4e47f2b57c15903915ab61508ce4a347397472f925d23455aae15781c0ad530d6455a8356ad4f08341088a56ad4b02849ae5675899e40d44bc9674ad4727bcb4856a1a5924b9c81a569f9cca381472a90b12d3b58ac722569b93d25a42b4ccab526cd5a4e52382f72d255a5e98a8a89262d4ed684393b4ad2b0ff455d83faad27291c9b28a7b26d154a64129528ad23291c227808b26cd5a3e3f392bcad075a0c525568da10e0c34b45c96715e22582b44c0a507f95a1e022918ea90b0234a4256858e7a27bc4ed5683a72a2bbc994568191fa5224b3fd041082e40d2b3ec039037d59ee47b9036acf34154052927eacef05741205675a08240dab39cf5b1eba3c9ab38c825272d59be521932f15024cda9a7ca41269e29cc958566d82b259ae15a8240acd308341089066accf26844c75663a0ea1f94b318a42accb270484f559b9496566c8195663814a4a1ab30ca0d13b5597e0b381c2acbb029498b565b82c212fc2495659a6ce4d9404182ed2061513e8458f152629453eb2a907f1eaa40d2800cfaf2002453a9a9cd81148a36846d192c11ada50caa28d45105564d4c07e8907289d595e507931cacab28fc090809b25f9594e9ab8f1b26a9557652087e32ab9594663f8c810416084c81a564f88c649ee05283f6a8ff0ebc176947f24f5484632a9210ac9b27ac88582f91495592e0df8f3b0381592651f92ed15d24a62b23c2411e7a0912b22c2f306b9590e2ce92ecac8304940938a56ac7f0ebc1859474a96f1fa4a5b53c181464f0295cc05525722912b1ec2f5269158ee0b29639806258de0cf81bea81f293450789d0a6d74334867959d17c94a36523928d26d557a6523808b2bd2147c946cac9273142fe8229036a7cb240c4878a58a147291c4f790a2ab1b291cac69380aa9b42d46358a3d2a9a2f449f28a41236656b485f50d1a16a31b45208c592a82434463a8c88a5b34b64946526ba4d6503a7d0ce3124d63e82857d2d9215d46269359188a7df42d49f75293a9f24a4a947d0b529f24a249478d8ca19753e486553dda16a4a249ee8ceea19353e486453fba9f24fea835d0b520d558d685a90d0a0b34a2485a9058a7e342d49f85089a16a53e49449088a86b4a2485a94f928694f8685a928927c14f6e85a928927b54f8e94494f9216a4f8a962d289216a53e49628db2ac674a2485a93e4a7bf42d494493deac634a2485a93dd19d158be85a9289217d) (q (ReplayFast.packedGroup 6 0x371cc53988f1b6d631e04292dcb18729241d698c308822924c508fcf200a627c9c68335136a5b44ab28f9110365d8cc6358a188ba628451f58c7948a4aa48fc86fd21d9631601b83892d51630e5478a48b143116cc50859d14893f3e7e7931ab183117451f58bfad3a3952c5ec6db25e562ee525896f265162d622798b4b163480cc5858b9a8624a4aa15c0a3076250aac5bc03d271562d601a835eb16750e4a1e58b1a3ca40d40448248b15f0ffc5438400a00b4014808968ab15b0be49a458ab860e4c92c54d0692ca25bd4b8655c781a6065415795c6b14f32948d88cad2d8d62960b298a2a00f401c809968ab1470ad4ae658a1a2fa116c52289c1103e5a2c8089372b13f2924562938cabd3113caf4589d82c2070ac4dca4908c26266063938cadb75e4445296db2719625e27d978cb12b41a451f8be52bc2431a912d1e52449624e83490cf26d541a65dc8bbb20d2038451f5891995e330cc05500fa006403cb45588f99da368486d9548afdf0294bf7588dac5a363a920ca3d0ba64902c45c847109240cac44d4850481621e81880a307ed621652589992651620e52186af136a5592c40d0e104f6574a867d0cf219a57845f3587f8bd62382c3eca49151e4e32c3dc6e1267161e64b18b0512c961de0b3816523d557a652382f92bd161d652582f525462a6c9a55873a40a440cb7c803d057206fabc6c43f2f1958de0169636a17f105c47b90beb09b28fc164984ca4f7149c93d5871861a149cb27586f8816026c9db586d9b2e48f46cc586ba1b6336467658699b2e5d6c6cc58679e163c0498b5865875e40c2c31cf2d250d6186b838e40b0bf0fdc56483f8a22b0aa488a5843b0864c72c2ed1132b3e0ff404d9034b0b71abc4b458598592615e10b9618b0ab0aa45258165279e3c1c0e28f1d1e8247dcb1e9034b0a74e6478f9364b0a31a8cc27c72125c5611652385d330894f2e0bb93caa1b74fc486d5293a7e24a4a86ed3f121b94fe69f893f8a10b4fc48425089a7e24222a1ad3f128694b169f892c4b09b28fc22e83ad014a4edc83f9112b097292c28f816526922b449b75849941e5e62c23d51d2d65611652389ef23d9610e57d931ab0832774ac7583f948e40d488982f326c160f634d9210b07747f41128a42b073487c98d58378a4e02741fd50bfa17e40d2c1ac6db0fd24ea2c19c3af30630bfc9be582f889e291ac16c9b3131960ae79a8f33038960a60698a3cb04f03740249350b04b00cc10996aab04728fcc10c0a52da95b3e4de96ceb03f100478c83f6b03b14a4990581b947e013ca81581982ca0aa4a8c80830481605e30387c70f8160567c88f8d14821674bd25813a59e374aa95ccdd25864b44a9558118a3e0902c07d21f13d609027f6ca410b3a1fa47f6580d9b2e22646cc580ba3623362c04c7ef0d5e1e2ac03ce611cc6477c71e943eaceb397472f897b2ce959864f49660b00b3e5c7cd94d8b007165c38b93a8a0e75fa48395801a08e40dabffc08501f95ff652182c92ff74cd479b9286aff309a412357f7848e090c15c948527155fd679f934aafe717a498757f18b325e22bc7ca4711c65e3abf7c2c9250d5fb67c48f8d0d8a1a4c3549508afd73c8499a56fb81325beabf4c26d04ce295abf3c09923215f962778a4aafc7418488b57e1948609a40b8966eafbf1cfc3a09032afbb2914281804f26495f6e3569338ab431cdcad057d9aede134c4c557d7af224c72bead21f26415f4ea3e826924615f46052845d07ed4f0e33893c2af9f19bc33a9194a7e333ec15c8cf8a827504c9f897cd18e94fc69f88c8caf9b31fc6408c6d155631aabe5cdaf2f2236b2b3ace5d2cea397abb7d76f2f9326cc52257c7a43e27a49b357c58cc619a481b57c385ee4d227f5cfcb1fd640cabe0d21f26415efe556823eaf7b28f41559652a1cb28f481894c721c94d6e043935b1e464d82bddc60f0c2240cabdcca45009e118499257b783f207d452b57b5a2b2276ab85d03523ca0224b7fd6fd2dfe5c2c9d557b3931a2bdc4c157b1947e117483f57af88820be478457ad99124c04bd5cc5921b23224645954118d64f9abd4c95d1c9954365209075059254349d457a7a14a4deabd2ca4121724762bd1ca410b3a5e22bd0d075058e4e8aa48c7e70c0e5242bcfd06f0fce5e7630387c0a3a737bc6f892cf1ba650e28a6c9bd22994ae695c91d3147d5e6ea4290feaf331abc4da895eaf2f28fc3f0865926195e5683e9082af27022c1205791877e2922bc7c8132b194f267c593c8af1b111c52b56edac025bb2bc5c16326915e1ebc38a3caf1329043f790bcaf0f173c32a9204aad328fc48b9568af0b091c53f8248af07022481a578183fe081488953c9a5364f22bbfcccf05023342bbeca4726c229fc9b2577b93d25dd2a79c99b29e54fce4fa9392a7ef4fdc9f98ccf19a2331c65d8ab119715de652589eb23d55dde7728eeb212e0c1c22d83f6aeeb293498c8afd26354efe0ae93bea19728fc5f29069219958ae525917f14b227d49ca52cb947e425c22e8f55259549ae935962aa0bf417cb155411a0be504286dd0db219541ae8358c8ca8274fc4647562bac56504a860d62b1c8d46268c48deb1c05432686494f9218235fabb9d0c91af558b68648d78a3134624b1650b19c0e42c2b9ac0e32e695dc68cb8a4723ba1c9c39192beaedf) (ReplayFast.packedGroup 6 0x2bac48b93e30c065c829f1c5e320d9561e8a89586af975f2c9f18dd3259e50f2cc0d4a9246165fe04c9034b2fb280498d597b842e5d9c521597995be49c2bf7d7ef148565de6e998b2b2eb365c8db8d98aaaf206caab5257a4ae40cab33c8432ccd52463a19490a4af40e492b59738d524ce2cb8d3d5271549069208a4aa5f7425452090370b264beacb7c81f111e4dcaa50d043291161e6352897b30f1484e5799212b2bb31accae8a40a47745f45228a3f148242e42ce87ef22da48ec2f091f92941655e7a99956b2db5ec4cb5cf5523cd552e6c18a451ada4b54aa559698dae1aa4b965905904e6412cb3c345275d6576b19995ca89b2034a2654d58ba65352c9ad9351489659648d891322fd658ea9f903532c3379c20b8de8b2bf2664421898eacc32294b30595da36656b483455c19b0629146bb8d8b2b814c7e48c931ea4273e5c7cd919cab17562c909595b9f2e484ab3fcde71bd254fcb3f91dcb2b3172cac359579eba0fe2caac81523d957665258f951f321a6caec59539496204cc5d5951901a208c9cb594f9e6a59baca6c41d2069652e295920cb29320348f65947afd251f2ca2d0091f41650e3908729206d535e51f87e929ad65067cd8f9924224c34570958ab27f333cbd68cd0ae331644837971920654676a448967233a207c3539036b26b47e4c9a593da422440ac9dca1521394ea67d98fbd275164e6353919caa631174a98593782e24d02c54c165315164d65228a410b3a245c7e99720b20f629cc839102b267244c52c59318fa61f3452c592f8e6e283c991592dadf248142c681beb233646481b55d78e7e1d04b0a53e9a86a50da85acde7082637a2944c97512ee2962a7cca410b3a48ea7d0ca4521da2b849ba53f1911e40dab86d1971b793efe7df94e0b00f39347289806a7d74fac8c058a9a43e27a49b7588fb11e62a2834d88f20d25c32be5d7cb20d2623c9f88fa129f24a2485a93e91bfd47168e295d6ab7f4714adf55c3a38a5f2cae1554da0d2623caa655d5b11e41a4aea5437af9650da947d88f20d24fc494753dda0d2623c9ee5405af9650128c6d7cb231941668349058a86b41a4c479434a7c341a4c4793e0a7b741a4c4793daa7c75f2cc47906927e24f8ab19d0692c654f7e834988f27bd58c6834988f2c6158be834988f2c5d431e83490c6a19b41a486651b3b11e46ca9ebd88f20d24f5a862d88f2189430ec4790c3194632da8b0d1c522c146068e29180b2575f2c6db5929b11e3282c93d88f193d6496be58db8b247025c03d9716b24341849cd591fa43e4c62c8ec35d1e123d7c8f258b7856207d40e251878db626644219186b237646cc5b835cb237241c2c6938aa9ab241ca6a5919948a207ca4b8ae121d946ae8d59312b22f291448b859b272164564138966b227181c908862ab2231664bd258b7aae262dab92d78d2e4953ae3c794eab21f40c4984990d806250bac85c099262d64262e987c70c0e484487f9307007a641eab88354a6db056c9b65905942a5e62c81c031304d56f6162812b2ea94b1648b9576a9af28fc303891729ae484a844d88f2f9641a484494372b624b129f6d1c527da56f2c80d1b119714abe9579662b1ff412452b58fd9482164c3949834b1f7059c9ca58f999b6329486b58f7b1e2603ac7ac99b0da22612c79c4f5038159f627a899b2cf963c64f4808b148d63be34a9778b1db29042ce89bd27514f669ec90dab1d741848ec58e98072637ac73c7492fad639652689eb2e99638e27a932ab1c32b041a958df82b6637627781beb0230574c0858db93322612c6cc7e70e66524ac6bcf231e1a5b2ac6ad0e12935634e7a08248b1a3498c52258cf82d6055c9b658cd89de0d4ac65c1653021579629395e5149956c66c096e91b0547168e28ea7142e3aa28e2d1c514854b0e66492c2af0326848b7548ba9165e0483358a7a2062b7487f5051949a4c848289178af5b0a141409034a19f1b7c0cd8a40b11f32541108c96ac23290c65d8cc72c21630ec618a4ca4834d2c54d9346b1074184a3e58a1a3ca4b727e7cf0b2069630ec618a47263622a45248fcf314214e4b6858619bde6182c50d31b2f2229244da95651fd2630c52396010dba4a9c7e791f9148a4dacc458d6d1b063a544528dd331425f2c3578cbb1b7a37f48028d99200e37a4c418221192a403c7548f9b1f2e465472692411f9e26d4ab28fe9311635b48fc8d83148a630c523931b2c023e948008a490dba3a544528dd32f22628435790611b7a40146cc90071bd2620c7548f9b1f2e465472690470a7241a4be58cbb0442325439e8ca5218a46c49fa8a49254e4dac9f79413194232c46638cdd27f24feca01918d280e37f4736898b09ea623cb5687af05260a64c3e829f28fa11248f28a3d179e4ecc8678a3f17ca578482c97ad193e629c67990dd2c5a363c6d28db91b96377c6f9974520be5054a0e91612b6246049f598cb252d490667293bd0a7261f47368449214a4904c4758cb9cca3954b4e8e3b1c7a266c0b28f06a19f02940228133023d4dae83490cb31924dac5e790ceb1932924224989ab11f329486291b127ea42149fd9403231a501c9f79413194232c46638cdd19e24374b168d8f1b4a36e46e58ddf1be65d1482f9415283a4584ad8918127d64a5c7328e552d3a430471e9707133637bcbd58ddb193e))) (q (ReplayFast.packedGroup 6 0x6af68d990d2b577435ccdf91b2a8634f848d89430ae3b1f4cb8e5ab98b324762d5bc9e526356ad6a979274b55729148fc9aaab5674a5c9775997925a665ad58c4f52fb16abe50a88252f316ab62f49174b557291441392c4b553685cc3e5aa785320a7494354ffb24a53fcba258ffa35a42c285ad0b531fe4afad52c1c514d6070a868d0d1324d54e622d9538af575eacc935aa3a52268bac95cda332556a864cc86e131162632d4fc2af033a63a2ca6da7f19b13dbe224835e9ee73dcc7b78a56a3a34744ca65a47b48e1002d4eca49075a6a6e220938cac4f26743e99626b53340c4d4bd5eb2ad96a5627782af349663a4af559d9a422493c902554baa966762d49c305206948ee2f3923ab33b0c34cce5a5f94821fbcd2f5a91947e1fbc8b65a8f8b264c328c0cbfd02662fea977d199215e458497790d52302437ac86c0db32196a36b539034b517174447e9602b513059c0de5a8797fa2fec335866d22f1668e5fd813533456a16a4794bf206d6a0e98c89ef1499415e5749056b5033ef47d992e2b45368a451f5a7fa5a232eac47d88f252549d672e8e5f232a13442679274b4fb411cbe25a7ba966071c0b391eaafe75fcc51f5a79806e6332d3bc96f103e259ac4cc45d31315a2622e9688ad2f029416a9696b4eb00c41ac59a79f3a3e5c7cd960cb017602c521541b9caa56fca0d8e411c7a477ccd35a21931668844c15269a1823952a80d501122649a2d39c88f073a4a4ccdf988fb3f650c2cc7c735331d68f65e78c59347a46cc823988eb4e335b45228d8325aa6622d36da6d148969bea8b95f6a7e3365c6cc980d27e169b685c95f3904657cad35d08730bd69a61948a44b4cf1c949cf5a1b98b22904636954134354d4e15798dcadd364acb749352b38b28fc052845d0a4e29141869777310e4c240258339338a463ad32cd8b345d698e1649114b4c363e48d88cd8b4bf1aa4c0a5a5d9bce37a4d2dc4130836295ac6ec03931b956561d690670801432e8659893219a2f3c5f381112b29565e86598932b2e2f3aca2d011328956be19c95aeb4b3411481a5a5785024d02d2ad0b925e1694e16082a2b4a313bcb1c5a4f99e24372a40d5c32902658ad26ce5d12e6397a85fc41d217d692e01c9984b49341bc4c55a47b03e691678796cab4873224c935a25b44a0d528eac20b23a9690685c898ab47f13d44c55a3d979e28f462c91b320d2545c9405a3b833a4f2ac43d097310d68e61c19644b46f0b24151577baef62932d1ac09b083a0fe2cd5d9ab25255f96bf29854b4674b1c6405a31813a0992d0fda17343d68be6d0992ab45b29344f78741263168ae01c96aab4530b5484d5a27949a283c8a89226b44b0d841a95a23a1225222d10da1709ea687ecc28a48b43b0e64bf45a1ba7ce46cad0cc08b25fd685e19a8a48b353371c6ed5623818a588aae1cde71bd2658c20d84132d4d57061c1934cab8b38f4ae299251b96374c6ef940d2e263934ae095c33256379c6f4953f335223f4b3a59939086664ad0acaad26654b96521821902e64b92d09d9951cbd684698496a4b41f090c54a8244b41b13d49215a0bae6a0564ce45a09a36632bad03c2b9290a450a854d087215168167aa91e4b40728fc5f295e127ad680649d893923d967fe3f49742b3fb085c9e759fba366435acfcc3ad33ef444c91759f5a35e4ecacf9cf39266d67c622d845d148a5e8c51f59ef9bce37a4a9f90beb397290452187e50db6672c4c159ed86a20d3c0e059418bc26502cf5d0af33d34bbc8c05437a86661a4a1b59e79aee362a85fc8fd217d492e52090b9249567961d6987cb1d763ac99b59e3a1ae62e2cf0d7071aea37bccefcd8b33bb376ccedcda133b364ac6e359d7849a093c1fb59d589de0d440df59d39b2e0e446cc59d1ab8264aacaac9e932a9673e92490369faf28fc32a8fd72619621640a9884b39b58641109226b397290c5268a4130923ff450786af244e45443a38fab2f49672615481952db9671e2798a56b38b44b4c6b83f8b3872914180838322596706c9f90472d6166ae65c8a43179e28f451f8be533565784b18943125a23292cdfcc7f190259448219942b1f332bcc7c563b855258eac7cccb92d92330cc7c59a99ba63734cd459bd9bb65c22917c40107fa0c0491759bb93d2276acdccced21b566de81a90e1269966d68d98caf198566ce03d935cb363028c9e38f5500f640d2cd7c03707120d62cd6c0a52ff966ae5e78a3d147e2f94af093e0b353377ca0694452e265d14a0a969d1caa669e732929727d96696cca9348b34704dc52b5303814a4c0acd0d3b3235e563c4ef931ab33f085c28a826d279d4df6183937cae4b0ca4b92599db03e4382ccdd54b32555c9e1ae8a7106b54f7e9ef9292aa6f54dcb93599981b2028498a5997925e469a7a6cf4d241d665626784d12069664e4d99294b32339744b98e5eacc741d43f2966314862ab40529332b007600c520570da026469a8e9cdc91bb6474cb868deeb31f1ab4b96507baf7640cc2cd907aaa4b04e4a92598d8da2599acc5c68d0d4261eaa17c02f285d5fce0529696a6a300bc9a85435a86a4b54a1b5935947e290452299350b3a245cbf95685941a5a12cc4d433286d661e4049670b30b11241aa58a9b152292acc1d697147d5d3652689ef2e995c868fc9916a7c729045228a3f0b3a) (q (ReplayFast.packedGroup 6 0x6bccce9905d327e62e2dbccbfd0cd62feadbbd06112bd6dd622d804f014a0b54984811eb663293439e89ef2631688e9768fd334455bfe8f296ff20695c1651f970536616dce4119768b6e32834913506da5322bb4836579d8f925e72db7c2d514856db602391b4b6d7292cdb4c99b23d56d9e09d814120696d96984938cb6c75c1ccee8deead6f293445296b6ae735ce45265b6194ae5fa41598244b6bf3cfc11f5b5d84e2574adadd03521c2011c1c05b59a7262962dabcf391e864d3adaac28304fe40d2da9d54134856d2e51f804f05aa6d2ada8c8a114b15bfe04296feb69f62e4d385a2392d625b4d1156c7995a5b1ccdc5283a1b2690c9419926b5a328fc93c9ad0b69b292c0b191db1e8a4d0abf3ca3f02425f9ada1c2693685544e3509512b69728fc23197f2b69348c4da3c047071241c2da2d77726116d0e0b191daad6307f41019034b01b27ec34a972d0ba61f1c83090f7265d4ffe6c08a4528064ffc6cb8d99301a363c447962d2d625eb666c90dcb0031e6cc0097acb683685c866989317ca2f3c063845d24324e32d9fd06f25e16cf627a898cb677259c5798962ad1f290c50a968eb5c758b4d7154ffad3a363ca7f5b3984f24d02d9bc7b113056cd63df8982b66728f42c38657270d6cc60999034b65f00e42249354a91b52345215b2d8a3e6862d95ca4d0e86283c9905b299dde3bb4778953cb64f3694c924fa39f466762d92c84325296c8ec5c92d135b16c8627a91eab63b6b649f09b1cb63f4b046b65b1da5a262e2d8dc1f32db96c661539470b62f21944c65b1385526c4aae2d5c514955fc6bf88a40b62b14e45245565902a219ac84d90914793f5619b937c9f6b290c5078a410d5e455caf18fb51faa5592d89c16503896c467e895f134656c3e82394eaa16b37a420d90b4b61b3e4c8ee5b0b88925d8ad3ac32d34e96c2640f8968b60f283c91352c590424b12b52d0972d496c1601c819d28b16c0e0ce9096a9bb29146c192d534c966cecd99030b15327a4c54556592ca5594a6e9036b3bf35d4cef50df920e61128b0d16121bd46a604d91a8b603174c51e5aff8e524b8aa9dd9632b8654ea987c5e7261d668ecd18bfcb4ff4f64d3f93dc9edf00e47b75afda10e209cbe85a8d882e6a32a4bca45220a525c2ca910ca16337bc8585afb858e615a8e9d1d321616be63e19102b57329043f49ab8b5ef5dcc6c754ff9b4a53fad7acdf1216150168248a58b47b32e45218ca518d631645e7989327ce28f45209a3d21ae5012d79cd83148a35dc6c592d5345d54de3479338a4ff29043f48a4324fe1abc7da8a0f0bc254dacd3c6af2ac964565069914a427484ccd35af185aa6bbe052845d32d569ce6b69a2f3256365c6cc9a7328656bb62e591eca7534ea481b5aebad9266e2d74cbfd2f8a2fead73c71d0e3e2962d47ca3f14824ea4d475405b172554caf8940517fa2fec9408133208e64fad72d0cd27cd6b8e6c79ae19b4a64a2ac3ca41109647e44389586a87f00e42249356a15f41d4b0c59e98e66605aab4ca3f0b3a1fbcab45a8d883a104cd4651999c86394473392972332458486f99e9215e398473191651c7650facf9ca4335be4794cf99034b5bf3d8418083f8b4c3329465690d334c16b766f08df2b5b731fc1078c80a5df39849775ad9994a4f6cc5c99012c616876bf4839f34396206c4082792ba53d8e21f938d1ec65c9ad6bc4292e4d501662c98b92c623f44d19da3318fd561e35497a4b28731fcca18c80a6bf1a6c9af57198c1a3e1cb8c535b947a4d6c5235941b28228fa7c7cf8f1f0e561ac0ccee91dc26062b76cf8b1f225bb2a48c7c92921662e39c998aafdb3e443a297eca19314e452453bf88ee08749df53f9a7f24322842d08521914fee9fc93faa1ab42149fd5161a2c24352c92d92528096b56c928dccb25364946e5506ba0d664a2a09d4133251437667990dcb24f322cc934feb942e14ac521592db25a28f2cecd9d9147968662229a18afa75f4c52155d795f6575aa83d7df2a0d6aded5b8a4cb5176a2c5235955b2aa291acccd999147d687e4219a1eb31b26cccc6592fb25e2932a26c8a32899639ec738a4ca58b4b1452258059f3a6012c1ad83514814f267c393c8ae5f3e64b97550d858e5432bb4cf8f2ed151fea3f8a46b1f3685c42759698e6a65a2a17c0c3285d5356a6a8a46b14f629c51e53c392024f0ac19c2e930655f6627a97d8aae711d4ab9551f9152547abb0d761147d429e95c90a6a15b421c856594db29a63e28e9d1d320f16246c4898f89f5b3eb47f55293846e0992c86c19f321950c6a189292aa175c1ca1d8deeabff28fcb2095fead0f28fc0919686ad1f1ab4b475a7d97fa2fecd3e950aa5134a2472f508b808a04cc845568f948617acb475ad3913a4ddad68d0f92115640e1999902a3f7020c8fd593b8d5a64eaaaac0372aa96b3e06c99b3812666cab78c90b2de1642e0cb8193206158c6b189292b207065cc81591bb23628f29d5c0892755684ed098e5cae0b28fcb82990ab59b1f94d65c7330f81659e1a19966b237646c1ac5ac999b24f62aded5bd147d6536ca69890b58f3eec9d95a1db43a479286dcfbb21fd4f769ee90dab58b292c4cc881523d5615e1549856ae4329144139720b587178c9c253d38d564f4ad60d88b330e40cad5fc7f5263d5c76483899d2e39) (ReplayFast.packedGroup 6 0x5f0c5255b7fb6fe2902d3fda7f27b95c1632e9704b20f641c51e579f8e865e7a83dd06f20f558beb1793d6ae7f3b94b9f5be9ac5e6fa2c89cf9532256e36dc68a48b5e76bcc52256a59dc25a92ac3c86f2b0d3d8e7b18a48ae333e2cb8c508d84364232d7cdaf91479601e39e961eae433e1cb905c0db81a291add4ca0d37514ce63a49338b7b76f6c5205bab8f926eaadebc9b337ad674ece98a44b73b6e7452554cf8c0e533ad97db2f14796cf62719b3cb68f6d1c522543fa87e28f286fd0df148d65becb78a44a3334664c0359e98fce67a2d1fc4e3347d661e4519986ad0b2294b425c59aede1422e2bca4d26422c3498c5c5593b22932e02da1738096fb636a9beca0db41b451f54f7867253dab78c7d52de160063ce9800b8a722a4b02562793ce589a831d0631bcd6fd6dfa9b52a5074a0cbd55c51888251ba9b8d37114895a660449698aea35d4452651b99f163e445268a0d2371713e7788eed2ca1713677b8ef32ca1712e29383f8b893290c9079224b88f41840ea939cb88b217c6b65c438d964962bdac03928b14d7683a87e7250d70ee0519c3b26b962b652382f3080e5df2955d21f13de4aac5238ad13159621652598db252a27a437198851292252cb7697b4b5f31964d7c54b9935a52e2c96d103057264b2981d303147d71060218123023d657e4d9995eb87f487c4f598f12cd970f688998aeb8770f3c1fe508d81464b4a77dc3370672546c19b951d2da64f2a7a7cf4f1df64232e1cd4c5269170de9938f03264970d651f80a52f614a965258165254970ce01b9c32b0c7518452550b59bce264485a52a589de4a92a07ca4d22a2503ae0cdc19148d3cc67989862b8670e24a4d584193c66102e18d76f131570be8709c2cb7136e245265c2d948a44b453b93269f8328fc8aa85e31f81548e3f59522b857614c81a5c2983f64ac29bcc88726f14cce221843d2f6d3c667928f192665709e13481f326815f0ecca97c32069709613493b0af7f059428f97bf3195418e6f4953f20c5551e83096baabab2f4451e8be5147e46ccaea8c7f1902551cde59a7cb8470aa4c62970ab84314e45245c1f8e7a27ac9905645948e0bccb229c1d9eba5df2e0dca4705f2518ae0cc2ed2731705e023910eb82b291c22280812731645e4269916ae4329144d99720b6cb29242309b64b6ff46ec958804736fd704e4d997b2b8232a8c99e5c0faed64e32e06c0892fbb102c9b3532d948a140c027932d2fb9702ec299a4526c97026525869d13d65252912d2251485701e4f59322b80b421c4369324adcb3a5486096b72dca56fae01c089341d54863689520a81b3784a069713282a50748b093eb252e399472a969d2e8a70068cb8df2b7ff487c9905bfd842e0aa490151f3948a45f48f98a77225955f64d5957cb7f74ecc87f9387290a56cc9cc546b842e06940ae946ab7f35ff481a5bf793324882dfada4326025eaa8cdc9b523356fce47488ed14b169e61c49a78b7e3421c41383fab7df3d4cb2253398d9a4ce2df6c74921f96fae525903505ea448adf4d3d733716f9e6f89706b7cb52149cc53179e0a3bf498b5be3b43a3c9adf0c39520e1646e793991aa3933c3c8e45a1d84d209acd0e839b074640d2defc38d2fd15e4e15a9792b7bb1a74bbc5a8d88366a32dedc1f302da4ac28d4ca3f024246a2905d85324156ace15a91e52dfe057c8ed58079c9a390c72898071cce6acadecc1d1039e4c92debca452ede41f4992932d95824cb2deac2b9055e4e2ade9cf231e2a0ff2893d031224e5cfeb0e973eb6fb29040ca9b7cad33291cb4c9368b6a74fbc5208c6d18ea6d4ade8ccad2c223324a955bcfa0c21abc9435bcd9de63bb404d911307f96f2e38d820114816f262e9890711a56f1e17c83e8b78b425c93d5bc3a3ee64de81a91e5326d6f0627889a103896efe3a19b06a0f747e483d5885b10a292aca6ca3d0072594ca5753d7b1264fbc63a9a43195e4f5cca693dcb77b0c2c93d53eda52e4fb2c0dca3f08c2037cc0d5bbb948605b413482c726656ee64a88e4ca80b07dc0199a7ab4b723d4d2d88fb28096ede85a8de6a9ff3994b1694ff1ca96ed642e9386b2273e5c2c39912b4ff4f6cd3f5631997658c2944d2891cb96ece48b85e311c16ec603f966aab671134ad95baf81064d72dd6cf451e724ccab2bca4d0e86595a9a7cf331e764d3add5c2b902ca06fadd4ca0f1fd6290c0528f549f9f52ccb258fcea76b0f041e593b5374f0ff48be9390b74b3cd47a09332b13b444ca36989cb7472914413891727216e8629a853714ad640650785e10f156d669569b58a7bb624c9f78c7534864f9c8d99a61194a4f6c9ee990127b16e7e7768eef1de24872dcec163097e4d12dcdca4d13d24c62dccc51522556e5e4368966b69352a4ce99b48a53b290c0bc929cb6a3227cda85b95b6865bfaa67c7e9299d59ae0b2966ab6e36dc45265ac182ba476a879d0f335816e4ed389438afeb5fd49b75b91a36a3d4c9925acb8fce6b2adc7c7e70e865e72dc6c449298e5d8adc5d79131356e268ac93189fab0eec7ea5b87947a0ad4a1f59d38706674a82eca4b13364172dc2d18d280d5bc64d296f0b1030e0c1c49880b70701fc8185b818a722922dbfc16d20696df6bdb92b0b6f747941c997e8a0bb292c34c897124856206daa9880b3a70c049935af3b45e))))) (q (q (q (ReplayFast.packedGroup 6 0x74767f59d1ca2ff45fc8e35401b42e13d426b9220b1df63bc5255bf3b7e6379ad2bc1f302be695a9fed3fd280256c46c75643ac8628faeaac16137815e8e4e097a2baa7624c9f3580bb01666e2ea8cc813a99753e115822f037d6966b7a918134b24a02af9d5f31489753663a9a42a61f28fcbdd930f206566b6cd68a42a5eb1dcc3ba91d8b107451c85e9882b073022cc1c8244a213147cda154b58fca52d28d3d1a7214a4422e9cca451dea3bdce9c57c986025f229aad35525924bd2ea5d94d0326065c87558ebae0263aada0db4114916e6615e82cb14ad3e0e7c197e93731608651f845d30413f3e9aa96531f9d61d6c3a91e49feb292c34d8ff50f461e84b07932aba93331c66e5d47a3026702792c7e30fea2962c70c99931c1678ecae99e2b4cb29146c092c134c93c5e78b8f2507f9591e1e49646ba8b70f46de5d419fd67502ea1cc7f19021c943958a58ba8326d44b25d3f937a5d0ae9ec459080a62bae9ddd0b256970f61d69c3cb3a7116cce95d3988b670bae9bd06f39e574d63dd874b0e9273cae99cca523624f7acadcf9332b574c62e9862ab41b54fccb099ef28ca00dcb6e81c102ce6832e97c6e1331e6032a13d42710a174b67f59226b2b73e54cad582b9e7a60aca3e53dd98da290462c93dcb8e3411481a9113060262bce3886a7148574ae3a19320ba53487cc789398b913128ce445d27a2f229644ee89daba4b65bc908585b936a616ac1ed60f3079748ea449b3ab447688c51f5d21933645bae8fd8ad33014d7651f92ed253241549ae5d1d941e5fbae8ddc0f347e06fae8cda170656260a8fed1fd2c416076af2981cb01f25c43528962a11f292c408908f3176059cc075d17875a0efcbbd8a46ba2b0c1ca3a5d139fd64c82e5ac16d03e672d2a4bca451086525aac5c96f12e2562ac70c03909ea6382e88c04703ee07c2e87c03703ee070279ecf3d1e820712e86dc8714995a0ec7d9683265213d4a335cdf8f8e737ab7dd6fb14853f8e7f19394b1c36384e7f5c23888268e4e1155378d4254dadb6ca4521c2140cdb695d0ba173bdc779815f28ca6722d61c5cf358574260fb99c8ba0f1ec49785d05a0c272d2e81c4f51336520ae61c38339857406b0792e8b9ff13d401c8354b9fb622cdfb5313947e196c4889312b9f74ae4bb7870321054f664c19ce72ede420a9f0d3e123624f62cc7c6e1331d73e61799726a63f284c3f689b1263d60f652589fb32a660f49215cf7b9422932bcad76f2f29446e134911ab7e76fcc6f45cf587060e24b8553ddaa824f72d30da61312267a465d5cf3a3f27242e78c1651e0d5fe60b197f8b3f3116ccfc5c2f948a0ca4e1757c19fd65f02e77c161269173b6368979cb9d7487cbba5ce982ca6372e71c4ef39c5739e36d9ce5936a260ae71d47128da444c01b94b2ae875d0c5205ce1a43e4c62e6fc5cd314d7376a7a916eb9b741f48da5cd989ea137c4c554d3915e534ae6bd21f38ad7356227803928c141469569050b20f703cc835c17948207dce0b5cd385f24aca7eac2f11fa9734652383ad29616b0e32a88e5358560c61759830ad7f00dcb5f5ccfa98a0be4994562582ba58929d4cfed27517336bb789b320e1732e843830d30915f7652380872fb9732681a946500665aaaa72d4e532e5731ea6282f914967316a449394b9870bcc1ad5cc18a4e5882e2dc03138b65a840e055e9abd2291ae5fc7e920ea1f9484d8a42b237059c34898dcb6033c9cd80991ab97b0aa4a335cbb81464a72e5cc2c7253972de52087170b1e4e72c8cca410b261c5c87d526d8bca239447054bf948a523ca5f926d32315cfe067802f2e7d72d652092b114ee4522b7bc7432ded3ce679c933cb9671b2ce58c9b5131572be36581a30da2290416382a2b95b1b2c8978a48a5eb594c97a949aa0c70654d1551c1a38241048315cab94921174d4e572391e25c8ae54ca47088a57e2e53c2c92fe57296e508a4cb94714e45245b9b949a22a4dcd5ca193d6715adfccee72d496f367f58a0f37526f34dfc53a794861ab4bed875d274d727e0f981610391727629c8a48b937290c0529224b933487c9905109a7025634a429356b05360a488455d1aba240d2e4bca41136a4252e4ac9b33229724ee2695f6b92326cc4c15c8f948e0eb4e065a15b42a4a1ae46cf8b1f0e56ee4d995bab917088498e5c898956420adeedbdd1495721e506975115f64c72e42c2ab2a320a8ae41c37306e24c52e40d707232e37ba9d5c09d275571fe5539622a89b212ca2659bb914a66eae3ed06102f24af2e3dc9b3148955964838589134e5592e3cdbd3206971debe79288b8eb149cc435119948216744e091189ec33d6c7b09348b8e729141809c2d1eba71c6c5783ff148641543f39136a2e326fc8b852539156494ae37cf911f1a059ca845c6d8b92629ae35c3312f5d45c648d9170b81f00f487f58c18c0e6304e07512b84da13248955527856a549ad52c16103e66a92e34d5892061719e52696012e997196526914b2435718e10b82ab2b9971861869c4ab8bf4294c3e5c5daf4e53141aa5c5b8062592ad74cf9b1f325674d748a3ea69f16243e4862aa9cf4ae42ce94e726296d5edab934f2691708edfe9c22a0d741ac63f94132c6a31645548c80a7af291c1d988b0b6936d24522580d8e726032d78daf1148566c610d99b0af87) (ReplayFast.packedGroup 6 0x67cacb5da19dc20cb4ed090d52e7e31ac5208ce527f62924ecf80d1089200bc81c8c752b5e067c51f8be52b2e6fd46599bd12c224b0c6528caf3ade57d4bde954d148e6ba4d1991b327ce3164ed1c6c7149a5d348179600badf1cccb0f5da194920cb4ed09d9f21864fdc6598ee51dc253dceb296d33add76867728ee127de5b4cacb5d9fa0d653dc6355d9d9972290c86193f527ee4b446528cb0bb3729148fc89b31305766690f9c54bb2f0e2c99355c3ab86081c1049a5cb0cf3fac9905317a62e619c0de5d95a9f640d2b18c3332c61764e0c981732291446652086d52231691e7a99a46a23329043f49118ad9b07849925b2393664a52a1fc2af287d4f6e9ed9b22b68340f4b005631888a0cbc01c90e4a3f70edc8fd595785ea655c1ac56658d565992bcad1f7332a725299ed07d2ede290499e8aa32f294aee5259791114a4aec9055c3fb1e270fcc179030b6476c8cb185793af260ad40af903521f26d029ccca47089e59349cc94c505f25b32ec8c99525d13ce608281031e7243e2bbcca4b13325de2d85db0b1491763e5248329395576367a291dabaf775ecb835693ad26291aec5daa521f17626d0b9caaad27101cb495a29947e013cd145d879e2e40d2ec2c3011eb60fe28a7ca43147e029416499ad229d4f06524845b22764f04a8e5d83948e0eb4c565d8180fa02541db82272e2d75fe77a8eed05564794042821725b95f9e51f80c505925f9aebec7cf273d5e8ebd18a40baf7374c83c51399f8a44e2a47ca430e661f9ca4756e9aa822902a6ed4dd2dd268ba9d5c26b08164eaaebcc221042e564c5215d77948a0e3c99359b3a12e66caebaca3f01366f4cb8a5433947e029423191911e467182c95da2f325656c4a195c1b948e113ce0d582fb05e7062eb9c2ef26dd75c61a4834b28cd449e8188031224d6e1e51e807f370d65663a39958badf565cbd55d6dafbe2932c3fca1530fd41364b5904ca37b291c04191bcbad745f4c3e5145a36e4514b5455f5947a022c22782ab2be968467748ee734216ab6d568a3ea797546c9e59030bad31d243f4979ca3ff022c8ff5d679422454498e5591ab2248128f6cbfd17f65bd4b6c9868b5a726b44c9898eba031f0ce8091c6a7cb28fc22e92fca05f1aa488f4f73a7324d847b28f72a057685c9c6502da05a40ac813902f27ca6b4ab36c79b04de290adfccde711ea37a2ad0c44114917046e089082abc712ac94354ad894652b2b20cd83148a4b54a0154ad89524c92af7c2152bdd736ebec9cdaa3df47bc0de5201948651f48f29617871e6f7aea8c1e13909424e522845b21253e3e4558f8ea1971abc38852c5a3f24b12da0c03301f9454e8a98a4cad4b29348a9d15325062924b5287c9368243428c1c30707fd6d0629c97913682739ab52d6a522a65e449418a490a72460c52386f1368222a4455929b13095a96b52903b2506624c5e78a49219643345f280c708ba44ec15c84450116031c01c9731065e0ccc08496d33909460eb1a9283219a2f94524853908ba454cbc89893179e031c222913b342e460c5259c1b115222ac94d86f1342e26128c1c99b2442460c6369d50ad4b4a0cc498bcf0c3629248a990d12f2214e486596a5219a2f9429a8537088a585cb1a82b9240240fca568c6b18ea690c63f8c81389a085401c9640a403031c22e913b342e5b3c52283372401432e941915321a2292429c8a472d4b22ac454979136825b42900d2010fde42e40639033207a1aa4a569d3f148a56bca8c903100fe5a92900ca432c4651669e296d2ac2f6d04b0b54ad818e0b3c0ca99033909454e524853922a64a0c8668be531262f3c52480c72c6a0ae4cbd94ad28b27594894961d034a01fcb5251b5af723d4c8da5459a95a2924cbd9153250643345f29893179e031cb1a82b921a240546358c75348631fca2c84452402290c8658a430fde1cdcaf195a0a197549c0458a4b2eea63dc0d581b72c320424b985459b1262f3c30e8617219a2f9415c9459033e586419990caa8b351643aa87632631516652380c728b26fe4b69903130b259b4521921f2ee9480606382c92402067c1515201818e0b24151819d2da643a4900545981de01fcb69903130b240f4a2c8a4309ea3e3cbbd8a4b23da622c91054ad94924a0cc498bcf219a2f9415c87c90f621ebc868829f018e73a45259455148e4a9ce5555e38eb2578ac54ca47248a4deca6298a8a02b06548945153a506624c5e78a49219a2f940638449065e454c5249283219a11745f2515387764e328f6c449353e00e427795eb06aa5184a6282ef148e47b4b699d5aa8a71d2ca2957ff82425ffa8c1c6ed0dca2612a6fca430bc21fbc39b94eb29be4e148c191530df640543f794acbacb290463593013a99758ede89a4ebac314e45245cb594820654e5a56b99fd64c72b20ca4701165cc487c964108425ae2eafcff31fde4e7294cc65b12264a62eaec48109066612dd9c8e5376567fecff8a40bab727a4e748a4abab3057c79e8246baaf487cd955b77a226290ccfb8feb36ed5c2e7768ef52e15683677e8f0103815a66889969920696576cae90d6ad03292c6f38de92a7e658cb409041341967b6bdb99ec9e2f290c04e8f17266942b6e5a8a40b6ef290c91798af150e421c1809b772449509e1838f51315d63e6c7c94272159471e3e187cb14b1)) (q (ReplayFast.packedGroup 6 0x2f9ca558c592c6a00e40629015054631ac0848c7528a2690c63f8c8125d6566c83b8767067e0d3c07e808b1f1e5852acdcc7f19021c94a8b952f2b36525430185c932864844a6f52b794966a7c2779ce92c761b7cb52524d937a49329f3c539149175a65249cab08ba291c9c6979135053e3ec498bd1219a2f9c2e48f8f3956291ae3fd20919ca3164b1a9413296a35b4da58cb3210a693cec780c505924ee4e3f86df25e55a9652492f1254e26f4522936b2f2243a4eceda83148d565e6599610a41352d46b692090db64bca8a7c463229d52d6a5a8c592c6a504cacb94b518b258d4a099d9d21aa4fec67296a5296a7674eb490d4ad4b32946589bd121a25eac866989317ce2f44b528607149a1d0cb035597aa9a43549fd95972c22339462c9635282632cc86897ab219a624c5f38bd1300e2932acbcca5196276a2eb4cce5055e0a7ce748a4b149a27acd955d9da96a3164b1a941321866d2cece93f721a25eac65890cd194a2f94eb49597033e06749f35d69a19a2f9cc498bd10e66587aa5ad4b5149156be5218cbb23624fd2a5ad4b52b5e41ac636941327de624c5e88c6b219a2f9c5f28a4d018a0abceb4906b18d6504c9f790cd17ca7694224803918da5544a8c8539226a26f43659a3f06aa0bbc95b8a4abad314e480a86c73ad2533c3a592a8a96b56bc86194b52b5e3294a5b8ca52b5e454c86a93fb19ca1f1494190c92ded4a0e65c952b21921b4452682a125064fbcdfa9b53359a40bc5e895cb2b3a768c52354b7aa9a43549fd8ce53b5232cc52694b7219a624c5f38be517a20314e538a4931ea1cf4a678a411486085c4f7974d244e715cd7854b599624fdc86a93fb19ca6f445249da9149a52d4a4880d3089228fc5f390cd27de6d4ceb286c700720abc0ca9c9d28b6462c52584ef254e5ffcae49c9f2d41769e4269da6ba7f74fc5205da5805e069c850c333304d52d60699da92b964c2c5235c41a19a4fbad78d7911fd611745219af1018e029416a9c40a267291c8749c1ab94f14e452454b794864fbc1559b533aca52dce5385391491729e51f819528b6292cae481cf394d52de0ca80390d8e1cf4a6794b72ed67274524945b2266112452584ef254e727c9aa5283a19a624c5f399e917a176866599da0adef454c86a8ce52b5e5bdc8a990d525063392b7bca3f149a329436887330f8a516cb7b8a4b0c2257a49139c670ef6445aed0ccaf25854a0e062930b31eb291caf49d8931ea292ae53dca708ba29228a9c2ab194a56bcda59d9d042e454c526873314924a0ced087330f8a52d48178bd131262f449809a4301a64fbcae5959d3b46291a941db53219a624c5f38bd10fce73b28a9d15325060314acb9caf149a42840d381a527cd4a0e10b82ab17ca43349f79d65058e0654b0c8a48bb4f166c9e453e794924f1422e9097089257acc3e50a18e6e2904eb289bd27de4334c498be717a21fbcba198ed0ee21bbc37590a11312762452351538a722922817c7c50e6652d4368860b205e4aa2ed0c539149156bead796352826430ced09153148a768415095af2c6a504c9f395af148a76845269da7250658d4a099b4b27f632ccb0882a13b494f9e5208c6d27ce292419482a1250643349b58be52f2211848d953e7b69632cc9fd92c33b1e584465793e714920ca4dc7936aa7cf4f9cd0d9a290da2292419499e9371657528a9cca519624fdc9fd9bd125064334c498be717a2454c3038a4d3b521d0ca48960721a176a65218cbb23627522dc5db8f3191769e866989317ce601c5e85d8f948632e49689d48badf0bd47935da1ab5e58d4a098a453b42339486a9b4b250643345f295973ade0674524909726d575be1948a48ab5f2914ad78329149156be62c8a452b5e4fbca0990c33ade763c8649da6bb1f759465993f727f65844de88ca5149a0a8462c9d8f149211243998a4137161ccc62c87c53b4652d2dc5ca3f37166a0aec7ca472b96763ca488a3eaa9b32ec52190c323624fd2da5d0c319664fdaed1c6113b456ba62779c9ebb4f75bc52282a12b5e4fbca0990c33b4e6ba4ad79b533ade29345229b4b149214dc29a8449032a553415098072b96291caa9974cbb4f32cc9fb93fb2c226e3cd855da5b6166e3ebc89656aaa75e44d855ae9ab5e6d4cdfa9d6f149a316436882a127de504c5218cb93b3a4fecd748c590da22914aa998c92f22595ad74ccdd198e32c465287c5359a6ba451f9b8f0c22572c8179c67148d6ba652298c92f22595aaa9d77f2aa628fc5f29b8f34fa2f4482c552b9966331ca95559d947e2f9cace9058badf56bc9f794132186316467290d53b3a4fdc6599d65032a6bec5245d15875e7452acbcce53b3e4352ad7d5af18da41ac8618a49148a43345f2936b149a5e442309597018a624c5e88be7055e3164eb79491148632ec8d893f527f633746638cb1194a6cc4d7451b3b6626ba6d4e8a46ab5f292452290cd17ca14e49b58a4d2f2214dc29a84492b2e624c5e88be7055e316436595af194a4314eb79b8f148632ec8d893f527f633746638cb120d631acaa6cc590d9600e4e5892f32afa266c1ab8a4b070a5724ccf97b6badf0314672962321aa76748358c6b32f644a2ad7ca4d2f220314c038ce521aa767c8358c6b32f644a2ecfc0c53b3a0b249dc5597bb420674524909726d576861969da127de) (q (ReplayFast.packedGroup 6 0x2a3cc3e9843264244ecad98fcd2272279c4f08a3d2b0a5be48e79702acbb28fc16a965ca66326844c28849342e46fc4c59cb31482456c5228f8f0a6e14d45479a2714860b1c10b933122b2489c7f58a0d12aa116cd149bdf2f926604900830138e605ccdbf9324a66326848df89851092689ce598a4120a2290adbfc04d212d5f265218217058e52a4522845b20e270b402697c9060e660481a91e5150e5cac818807b2eb16f7e521821714820b1ca548a4508b614d429b8eed1de2011ce1b907125ee0c1c1ca8f0f07266f7cdbf82912c3a4cc40519ba10a4a5c029b5c307385941460ca9afab3a7291419499d29f1f5dbc27e898aaa5707dc0f999f8bb4b291c1d695a2b5e3519420784152f6d728602791d8b573290436c9ab8b6f76f7c1ca91e4b7bf6f7cdbd555fa5f2557ad30d3e12c2175a6162827301324cd2cf4dd5333f53c6e65c99faa963291c1d695f929623c6c81a578185ea57029a2d343156e4d12ecfca43197646c4b64ccc32f5943368669a43324e5f34d725779b88231d4c939d653ac73164d7256e9a1b2682462c93012dd143168629d62a26b434c9f093f72c2244d2de6ca0d37994166e209058b253369cc945ad59b4e6b52c92cda732494ff66d29ad4aee75dcc9fe5891aee63642b16d62d27f97686b168d90a1bb336c86e59b999b666e2835d06b196154868358cb2a18741ac8615413a82632c29f0d4131965434ea0990c2a0d341a486950d7a0d2435a86cd069195d624ec4990d8a7df624c9f750cda19a43627c1ca411f123e447c689b5249566ce98499b29efb3df47c15699ad32291ae64c195399158beb1793e0aba3574452258f99ffa63e2eb3dd6714994f2eb6993cab90f721c5265c6f9f1271ba955d2ab149569feb179a7ea67b26d499e5299a53228fab8fca43014a5c7ab85cef32e1573fe4cc9cfea237446c5215c1fb83e2932e94c9e93a51737ee6f8a3cac4b0864b12512b8a2a44aab9fc32d2e7d686e3a297daae333e24b8c51fb81b247ea8d5d1ab147d610ec218a4ca05b19dc8165a11877a6842cacc8ab32b1553683a9055021e4c32ac8d59114796d2e4239986ae433e24b9053a99fa64ea2da9c0d314915e7632e9730a41343249048c6d20d62904a5a8d6d2f3a2f44c499b533696553439e9a1b1492034cbce844900725534a5a8d6d23c2291ca2f95212e9a2914bc8845b2055686ed0d9da127f24374c4895fb1976292cbbc86e10dc65b240698a48aef32664931977914895b26ae58a472b2f5804d41554da41231b4835979d17a2624cda98cb3369629046729085349e763c0ca9afb14915e769048c6d20d62904bce87370e7a55346729085349e565cda990cd17ca0654b64579da41231b48358a412f3a4344da59d9f032a5e04cf48a49018e4824520979d0892767ca5a8d6d055e0654eb49ce9149567a651f8be533d24334acb9a1b27f2698486e56c98e7a1cdcb118a42bad3636cd0b9d68bb3f4824bce8a4103365e04ecf92092f3a29040cd97812d92292452095fb149627ac10b9ca113d66caae50dca1383e6bc498c5d9f948657ec52589eb36555b26904979d1482066cbc08c6d20d64344da594b51ada589c51f8be50c0e4334d0d9da1195e4fe486e98912d921edc65d95fb1496707cbbc8a050efa282c52291ab1086530cac7578198da41ac8688cb3369633948429a4f3b42763cd0d90cd2c462f92bced20918da41ac520979d03461b446728a492f025e7490481a30da229246728c6d20d6290406282cf3b3e4214d279da52a561b440d19622aa57290c65c952b36a6721481f832f1f1e4a6abc0c0d317ca4334da99b4b19664214d279d8f058e4ee2bced79d241252d46b69781342e210c42a8a4514924144da9936b2f220eb486f50519492034c672920918da41ac5209b4b19664214d279d8f058e06549dc5781a96a35b44d08984ad2f1174b4b51b5948a0ca4849579da96a35b4bce94b51ada48245208a3f059e46d2bced79d0fda1f7430387d113424ba44c2978110ae414452494850ba61724523988b075a445c9cc8955393141469a7865b20a146d651f80c51482517cbc0952114922914bb79a1708c2013c8da829f35a1758e9fb9d62a41348245f290cd14925eace3f93ef28261cdc39e954d19ca4214d2795972b8e7592e3fdc7f2aa629240699b0b14920ca40698acb353a7672aa9ca4901a61124bc89762af5771fc52480d324122f9486693ef282652d46b697ab3696554c52480d3147e1cf47b78a49053e13bc157803901a64d4ca59964b02ce587a7b7ca4b13d63dbcd85555399ca4214d2795970e6e5de45259a9f09de58ec89989ef2aa64c62bbcc7371492034c22489eb26325e44bb14f6faf224c62b0fc73d00720ca4224961f365e594c78590e1206a3dbc17a94c52ef171fe5248a4538fe2914a5a8d6d2192462a9f3c843293971fe15794b51ada14e442189bd37ee4bc452586df39d144d6d279084bac7758c8425209a4120314a5a8d6d1492112429c9135148a1b2c4d08329130a46fc42497df3ad14826a5a8d6d055e4824e3f97ab27ce0b2490482af018a52d46b68a490a72085c15186df25e54f9e521873727ce4adcbd58a4327ce1cdccb486df033e0674b52596994861cdc01c80c532d2753c19f834f3ad165a61579ce92f56290ccb4899913d6624c5e89627219a) (ReplayFast.packedGroup 6 0x67ecc5c8d81148a66248f69088b6a335dc94855c5aca268228afca0f22bd6d7e8be9372b0cb0ec4c324f459e8a6d7aa1fd43f1479590e86b99fb2dea68caa43d487149965fe521997f24494ea651f859d2752590adbcc90732a94fc69f892d51489472ed9395b132494b3681a90e125ed7596c499d6518b14bde22492f6a4df5ee45245c0384d6700abbccc6b2ef164a6d7099292b6356c46c55687947e1184b4351939b7a230c6df5cf1855273c283fca3f014a41fa816ca3f0096426aecbdac92a9175be1c19d6eb75f028c1d89baea2830274292827726696bb652388ab35d9403e1c182f506b1401e803900f27055c169e29030a85f29141c28459264d609ed1f96a8a3c328f422291e0b0eb09ac8fb9874b7571384dd55b7585720ad49c555dfa8ca40d478293aea997290c05294cb155a577adc0da13025a468ab95d86b3335649e8fc97b2ad735ae4110992707760ef4b0e80df055244a2c93c3ad148e5ae41108a4d077a0eec9859927054214e4e9a8435148602940278463224e670cb9581593a124792c93d927075a291c16796b90442293498594a914861d243a583bb009e118c3689b81065273ccdba83ad148e0b3c98594a914864b940b983f128fa09ace175b75a12e4c24dba98272136118c01e942f338628f4b82860722824ecac93c3bd0776642ab5cca4d2fae283c1df96b925ca643484b574f881e5d3ac49d8933486649cbe69d52b7d7217c7d051d7a3ae6faae08dc11148172becfd9ac8b30f13bc9d75513947e4d5c07e86070cba46aa97bc03529353f6629c915b9cda456c4d08a451b0672cc5208c6d1fb2068c36986d10d9e33945478e9525ee3294835951322b62a3cbdc8a44aa27291c6de960132f6544c63a99870da21b3c369960132f6068c4d09cb3148229141639caf27720ae451e8589120e765c51e89070b12172c8a19a28bb2f622c81997b31012547cbb78867210e0ca422d9d96b30f290c65c8a0f2eea689cbbd9ab713be211ccc388092a3e5ecca5c908712ae5dbc4d8845b205a20245228589120e464a816ca3d17a20aac8948a3f17ca46fc8628cad37a2330cd279641231a40b447f926f259a472c6fe9b7930d658ccd7b95c4a05b291422d86e723262912ae2d9fb317257128c9c8670652765a810d8b92ca267ea9d2dabd30d666e4babd1b11e35518e2229462a4036ff465c5513b8824fbc5f28bcf056a4052855c2a9202a4ba651f8be525d16f7e8a59750a5d35784b1951bfaa82690aa0dd0c12836471297bcfd90d9e1b4c97b97df15f6211cbd991bf148e456c5228a8f2f7146feb00951f12a64c6a7bbd14b3a194cc622d8ef1060270f297bcfd9151e456c52286cf0da6565cbdc8a46a4f3685cc3e5703aede291422d8a8f148228fcc0d9703009e0284887927925ee3c2c21694b0af73116c1949a9ca55b4ab48bc93209f1f5504cfd4fd9951e456c522845b1fb226844c29a17131672cc5208f8f2f72456c522845b13422614d0b9331148e0eb49c695b31eee44ec51e8fd9141a262c4d88849237e4ba4e598a411f1e14dcdef90ab05721f543e79513058e423410b91412c3a0c1c9939325386e074c900915139327194d0d816704825e141e4825104a65d5aa89ca0d148a26847c78a4322a217aceb39c573932719446b88d52a26686c3568167274a4084ac78a59232640b49bb903736a21e748389c2d048e01341839518a1576f7c4d091bf130a21249988a47342e456c522845b227628f429b8589075a4e3421e95b31eee3f645069cb314823e3c8a190ab2662291c4d08985342e456c522845b227628f42c483ad271a56cc8a1948537be46fc4248fd9141a262c4d892e939665efc52050ab948645442f59d6738ae719445795130d5a448485593a50fc217748108fdd284a1e9c142828104fa0a1c52b9d77206a011cdf057b9947e5ee483e82cf07ea4c52ebbdd7714895efe51e82a920a25efc8ac9177264261045255bdf934246fc4c288492662291cd0b915b148a116c89d8a3d0b120eb49c695b31fb272cc5208f8f2fbe6f7cac287d138ae719452182c70eca70a488f4fd9a662291c4d08985342e72cc520915b148a3e3c22d83ad1fb22a3cd14913b271a28f4ad98589058e4eacac287d10b92622c88f869138514eae7ec89a1396629044c2915b148a2a3cd149331148e685c22d913b147a0b1c2c483ad271a56cc7c782172756290451e8a453452181c82853aba756423416383ad148a116c8a096472c3a0f541e3942726f94eae8a19387290a19749d582a9032a4144c65908f382e71c49085c29a0c21bd40ca9c28baef0c04ebb5647842e423416383ad148a116c15c91412c3a0c1ce1b9c3d2c8e62ba7ecca4337be283c4d08985109246fc8a89331148e0eb48ad8a4508b6685c974898b396629047c785370a6a2a3cc3e931d264244ecad9843d147a16247ec93d71f9a3f129ebca3d0b12290c507884922a2622c9eb9a1b0d5a22cc3499423283e42ac8a187d52eba4084b624fd9947e49f497b50ab948642ac2f08fd927493f1651e8a43141e26c4520903b1f923f14b7c938b0faa4bdcac7904f20425e849d2906136f94bde522845b148228fcc0d97032f7241f4167809b060e4bdcb0e9278b7bf283c4d08985109246fc8a89331148e0eb48ad8a4508b6262c4d89a1725d272cc520971b2b32)))) (q (q (ReplayFast.packedGroup 6 0xb3c5219185289e6cace0b97a1291a44dc3af90611f666c3c8a45531948a54c452353f5a1864fd49fd9403231a501cb898bcf3666754c8ca9a09282a330c9f697ad29fd4d3ed5e9584a46f28fc22e9532ac1b293490d8843115e5832787d92b1b8d46fe63a91beb7cb2194df24f63a0de1f02b06d1b92b756396c728a471492629c95c8a4d0e7a27bc985941f2632290c454906f302e7292a99ca3f05aa54cae14ccbb3852290a7f7c8271366259c7f7909cba1f0ca41c492f6b1cb6394e87860b0e76292422098a70f8e2934b2b9b2b11565e4490f89eb0f82524c52581a905f24d941499ce2b1cb290ce87860b0e763e1c81d8f8d14921104c5387c7058e0eb452687c12926719c0d48539053a14d41498537151e49bc52289b331ca06a41d6844105f2738cbbe58e594966394e0f89eb1f923fac5008a07288e28fc8d585950caa196c32c94892c1e26349959ccf2bb2685c0b3960d24223d8cb9396dd20c2411c78781f9246d511ee559d1d02e657aae87dd0f14921104526965736564c2cbc8921f13d6292c17c93652a6229144d994470c0e28fc3df989ea88f2934d9589eb1496283cb2b8733314e1f1c95c94930f821bfc83781a9288e4184e71946d05164522a98c2a124dd4986a759260ba1f290c52492b93a1e5dac3038a3f05aa54c2e87ca4314921104c5387c72572293439e82c729261f047d486ff0dc206a4bae9305075a0a741498a8f24de29144d991f9367a743c9a79c1f1fd6747a9a7d113075a110452582f92ef9644e3d09d7cba636e4496897acb7236824ecf58a78f6a75eadf2ca4710c6110417c9be52715721e5269c87213e3f9c8a553c18dc27192e08c4b3095a7042930d261206d3e7ed179ad4b8d771ace3d97aeb9f70edc9e55927866271ead71c86935c5447e88f9926a21f5ebcb659726a81b6bdc9d551399aea64a2c06c9b3324d70a6d049c28afc76824d5e4fb191724c1ab64ccad2d913ece7d98fb0baf70654ebd97e315da18c452498e5077e41d43f38643301a291c220913920ea75ecbf18aed0c621f9c321980d0e02293452498e5077e291ca0692b90b36443c0fb89eb3a26110414e9d1ea273291422d832930f9443e4d9907515da443c8a484d920c21edc3e38983347e5cb4149913939f60702e8ddcfb275d5036a069d1b1489603652689eb3a262924c7283bf0f8e174c92a88a920de0a8414e980d38ce3e7c2cd90ff36162912e7dc039381d5f8eebd8a49257229344f59b2b394a290ab8edc7b395575ee3db9d7b149a589c524971d148e0eb4bf187e7148618c457687dd0fda292c38090750f8e4ae41508539053a14dc14f8535260a4bc4bb789b3135a73ec8878a45255a05cc0fc81f503ee51b422d93c12096295cc53914120b640d42169b90ae3b5f8c322863115da1f743f69d7b149629243e385d32e3a241ce98930732264d3c7cf803d149a6cc4a0f975d02ca22a437082af0a72519cd9f84f5135a261495688532e455f8e52687b72fc55e8651f9aa502465e82bf1d2b90e022924ebd97e320ea292ce528a43141e7264b8188430a727242b81c539053e5c0c97857e3a616729452157a1947e031ce5480ed20c975eeebd97a1148a18c45769d1aa09f13bc149829f26a6703c0df5d1b94920ca422d82a124de291cd4183bf30fa6c2cab89306af432934ebd859b0e021f9c521863115da292c5249075257213bcbd08a4b1366746c3e3904f053a565cbf1947cba37746c3709c66af43291cbd08a4705f2110427789b30f8e1b4429c829f38f63f14982979b006e5684a30579bb4965e6cafc57a18f6e0be422083ad0f8e14e4149829f38f6738cd25835520b6703ab91d75d27865c8ccc59036ba3705942e987c705260a7c9a99d1aa09f174c4f790f70d22565aebdca493af6291419492b9147e29241509ca53956290c9858a46af83291c98299f92f824ad2ebddd7b14995b16822986cbaf728fc5258a493af6292495c9ca4baf7290c50797d739324c2c523961b08820be49b2989f0da2066c11d9ce2b13f292422e82a13b12627ce485ca5947e117405294c8a837066c0cc9c90a81b576ca2d5929b12264a2e98c9073a61700674a8dbf148e371c6f09c01281a5d1471e905f28367294ebd575d949a5804d985d97b3f6765aa0fc8ab36616fee0779bfaa84726ccb705b0fb61e5192d71c8711b323604d714fb19f6243fad8bc859362d3f16379916e9f9b4c14889532d948a0c34231932ca7af12bc25a9c10b8e329040ca946d2341705e82a9502b8f7685c1949c7b1305423e1508ce4a3d33fac8f49230a6fb433c26e8982ac8f135427a9262a0ff41fc51f80df149141fe51f82c920fd3c067808f0b231d3bf677e8f05231d724e86b98b91ada6624e499088b78f147cde3557faafe13849104fd7a01a3f5c81b552d948632e439b952ca35b5c1c6e991acb11f290c65d91b1311d5f3ebe791950cee4a229d5d2d535c15b1e8d896c6b853330cac2d1b130d545de65293a4afd728fc52180992fd55fce51f845d2fe54c5617c835ea0fb4b3c6e98ddab7c30ee45245d77a0ea1f9499a5425a2260eb420155ef98fe3204d6d95ef2ca171b63e39c6ca32307dc023933abb1f763c6529bd0bb4335d4ed05d318f8e74c2e50d2b939415faebf591909fbb290c87091412ba55efea988a3ea8c7518c5235071baa6) (q (ReplayFast.packedGroup 6 0x4ae4e7682c7260a46849eb81f71f4e291c1d69c71306e57a2e76ca490e7a75ecc0b81a939da728cc0392b914864c2c52398e536561104525921f05f24accba6828b38e161761d6845d30b957a652384413b0640d2ba6ca4705f20eb4e71977c9f4f1f1c39e9d7b302e1b847d396012e994a3614f928d2a6628f452498d914860b1c06995e928e66364521873d13de744c36880d3257216742cd9c912432565cd418537053a14d488b97912056418422a914921064cbc7b597e8a8e771ec52255e9948e57a4194845b227557a651e928d148a516caf48a4ab8f7034cd9897913615636639e80d331b2283c98595990c1e5f5c523980d088a5d8c5225ca9948e022ce54528d947a0abc51e80391492112495c928d38f651ccca68a4721ce064cb4f90e5291e291422d8307264a5dbcd5892f13449439eca68a4714924a34e3d953321ce28f401c844925721cf4c6f8a4b13d6744ca9580390b2a26cc931995f347e73fcb3e94af02ce731aa95ca452a56070427a97d9396246eaa47c03913667244d1f9a1eb29b06545248a3d251a71ec224994d148a116cd98979130f93dd651e803908920bbc0b094c726a96536524928d38f628f422489b325e268fc150994ca51b54cc52490e7147a00e422492b90e7a066c36d928d148e637c52589eb3a263dd495c8a4903364a34c6f8a4b23be38ec52391971b7e523c7268bd127de3164c4993e12a821b6c6369d5334124b0ca9990e7147a48246e999931ada6394e0f8cbb372237f4b16918d280e5c4ca0a93ed1be6377cd719139305a530c4cb9a8701a60a74a15944731b93dd6522845b065254ac8dd96dd03825dbc7bc84fb02ce13d47ba9b3d23d6531442a835b2bda0d8cbe082c32b2963765f2962eb1bf291c1d68a3d00721124c6f9b2935d26374a3d96312b4651cc23e983321c94a3637186e12eb9523e0cd8a492572523c9468a4b26b62544e0f535ba57229240cd948f251a292c4f58a47075a54cc8738a3d00721124b4194c526b6572c01c9683298a292c2248439086673fc99581672dba07dc0f9946531d30c14e1e528d948e28f401c926531be637494694c708fa63a2a47c6e30dc25d72873ca3d055e439c5218a0f0fce523c51e92b90e7a46d42ca9a85208e0abc95c91b513664c2c5238a0f147a00e4ec581970336064ce3d80d325e268fc8755d8b8e7a5f5c51e80390892762c52589eb29127264bee94652dba07040b398e2a1cf290c9858a47141e523c51e80390892439c521930b0e7a283cbeb8a3d0072112495c819b33861b8c0cd86e114861f9c2ca89b3350a5234823947b1495670e522845b0652670ca3d98e51495439ee3d80d321ce16544d9919d25e2618a873d26f148951eea3d94b2ad3f28f422482ed21c94fb67368e9527da37f4b4f51b5948a140c8da58e9947a00e4c7490e72c7d4a3651e84ef354a291c17c9265088a0eb494696932b467054ec5945d01d2056cd4c5d8ba4ca3f3e51e8449007213bcc7494c71f9d54ce95c873d147e54ccec586d12d2e28f4ebd949314925dac7b1971d148d762ea998a3f25721cf4ec59d7b0f8e728c0ca8a4908ba037c91b8a43141e6cac9d392b92a66762c5248a3f01be48dc5219ca32f2211749858a4730de065436d9c11059e28fae08d1a13822567ca3253a7a74e0b3c3e0950320024154e3e93d8ad2f1b44bc88a3f14921174b4b80c714864c2c52384452276627c1948a44bb1754ccbc88a3f257228f4524845d2d2e031c521930b148e11148159d8b130a724427a8a452352292cc6d832900720abcea551a9ad2e290c9858a47147e031c22e9791088a40ace488a4513065dbc4c284f539ce283c39e97d52d26629cc6d82cf147e117406391a928ca6664cc1906535a243e479c990b02c20bc49a45d8b947a5a5c521930b148e28fc063845d2f2211148158a0f0336762ce0f8a4abb1728f4b4b8a43141e1cf4e4c930b147e031c22e9ce72d260b3c8329d8b35a154cea998a48bb17762cbb79496aa6728fc22e92b901be54ccb2b8a42a92f13d44c6566d99a259b46675cdf9dee3bd4c364f939f263e549f84f9d9f363e749f854bf9dda3bbcc36544f8e7a22a4455960120de5cb2d9adae1363e44e2e63d043398d54c6526873d39ed63965268a0f383d62ce5238dbf232e62caab3d2c928c958fe51e963128e658fc818548da42653ac3f38733291e5234e9185e72acd41364d6899120994616e269a7cb14f00e422782f939aa2b04c664fa79f523e9c3e05ca3a572728cc53976b0c0e2924985923714853d8e52689ef365672945215697ad2e28fae33d423391a719ac53dca3314e1f1c526941f36621cf44548f62b947728c8c298e52a6226cc4219b34a30b292429c98a731ca293439e8a492a62663442189b333265b7c52591850b2a513ca5f8a47314e639452687c70e7a1f047d48a491b7e465c74a95310dc26634aa086ff18da43449e08dd313665b7ccc98a4b230a2b846fe944f2c4e210ca5c9171382e737c22283ad2a8606a495c82c7260a732428f9692b9bf663462c963527c22f3cea99a0925863604cc98e3d1366210c4c68e6d258239343e39cdf38da525cadc951510464dd48b99c4510b632ec9fa54bf9486283ca5f5c17949a196c32c92aca89f291c150926ea30b1f1c526873d314e0a843e081a90dfe4ae451f923708ba) (ReplayFast.packedGroup 6 0x208c876885b376969aea578a45203a29241d694730c0e45c4cc584ef222e1f1ca9982f92b4269acdc8921f13ce278488592b3256a5214c4e9045381e563ce769210b72354cca578a45203a2924a3986072b4269accc591172e9a3164b1a90d3179e624c9f093f72a82739c6369d5334124b0c6b693fb27ae0b1c1d695e1136660b46df919709de1f1c6c0873d1cda374ce899b2b264232ecdc88dfd2c5a62348c69407250e029404e8be5342658bc6ba9b351b16468482281f302c2070c01e9be525be405c2e69869345e700472695e920b5405ee8d9025235d468617c851f25694a1e1d69ba7222605b41479286b7cb181c3e3881f10464844add85c93a356e9edd38a44b4d70be452284ef13665ebca2e9555065e0ccc0ad90ed2062208c81d95baa03b29144d996e1305a662ca57911728e61f1ca99901d14920eb4d35921f148a217cdf290ed104658a2d35ca45136654cc51f982d27ae029439e9d1310be69aa80ed3d7331652bca99873d05f2407490f8a492c364acc11d9ce2a03b0be451f80a505aa29144d996e1305a7244e7384ef3a266364d95932134d6281c5008a49203a11748d09afd08820ff49c89017285a24844919421285255548899045375a4dfc4b18933202225f2cc5d4af148a13bc88b94730f8e4f5c39e89ef0ba62924cc59a1710865ebceba844128c200f48a188b92631662ee338a44a95f29142778c592c6a434c88b8bcf31264f849fb94730f8e55046c093d70e7a39b46e98a471b7a4c2c4f785d302ca32ecb089d13295e210c425884d1bfa35b4a2e93fb3aea601caf0860718da0b1cea99b912c5a62348c68e953662507cbae979120de662cc8498173a16658c81a95f7280e0274d708ddf1be65d1482f95bf289e4184d0a55bf9c7a5a74adf8e412e0e37bc6ed8dc7345e362c6ba962f17ca18dc82759098c0e210cd0b84ef0f8e1cf482382f532126c04cc58f531eba47e4a3b9254baeb1cf44f79d1314924c2c51f82d5014a1174d9897911eaa0a84eba903502da6852a57ca4738ce2912e54ca4538ce291a88bd53327ae445c5229ca91eea292442194af36be26cc525884b09ea69244f59a3f075a4864d0b873d263273263db972dbad656a2e54d117148a26cc9eb95330e7a72a452589eb3a266364b96911714922914e649c6714897326c16803909ea1114ec19465275d72a6522982d222e72a452483ad088a550c27a9aa5055e7324d9482f73659445e52289b3148e445c425953d02ca4d4aa9ed53d09ea507cd245117948e719c5225ca9b8ce2912a39c195147a2914a398a4b332600e44f5873d27ae744c4d99533395263642279117342e212ca5784f5347e5764d249b5f147e4fb43078ef3013a102cdf883fd22fa4dcc93b835b399e1edca5153ed948a28f4e54911718b258d45e8989327c25504a398a4b332626cca9993d7295e68fc36d8c6d3aa6682496184f513d657646fe9a17232e00e49048d6d0e7a38ec6c08dd327da2914a398a4b332626cca9993d7147a72a488b94af347e1b84426975ca7db36fcd959b912c5a62348c694072e264fb40f99083055e28f2841c15f038d6266c4c8a48b6bf29240639d88a7db4c846df8a451496664c22798d9232e477c71d89b31ba661b4d708ddf1be65d14b4e941727da3934ddc895b399e5c9c93b9d6b26e552bed0b873d149627acc6c80393a2629144d99a1f2d525314b9794af1de60274205927736bd52be01c844f342e0abca5751178e7a51cc52589eb395263649eb9d13148a26cca99972d147a51cc5259ca9222e719c52251179b7e3164b1a8bd131264f84aa09ce718da754cd0492c3148a26cccc99b3d232e48246b689eb1c763604a99873d1ba66cacdc88dfd2c5a62348c694072e26445c0f99a2aa22f4c846df8a451366292ccc99b3d089e465c01c91df1c76374cc369ae11bbe37ccba2969d282e4fb4726895b21da48f41a982f339915cb604e840b374f6fc4dd35ca9947a2914a3989b3148e72a4425953d09ea507cd24553d948a1cf452589eb148e489c01c9a1f298a54f4370972d1fc7253c7f1553d948a2134bae8a46b6bf6fc4daf83fcb953291ce338a44a8e728f45229473148e3dd4a0d8a3d28e6292452383ad088a550c2779aa539523bc4e644f75b42e210ce6a5a6ba21a43b48be9a6aa8e729142778a3d13662924a39819b0326506c9789a17349600e41578f7528cd51ce51e8a49148a13bca398ef52a7a685c4219a4b05de0abc7e7553db8ce2912a39ca4509de28f4d528a4928e6685c4219a4b05ea0abca9e5473b8ce2912c67d8af276e0c2c182849f092e028c81a903102ae633c1259340abd3709488952b18caa177c83651a1875a029422e93b728da149cbe882d502f21b6c0cd91a12562010c28084f9093e61749d8827120ce146427682f92cb5559eab393aeb06f48648155c7188b644ea9ebd3d70542290c985926f148d6366df09318a7af290c522930b1366291c9eb97b331b228f4a488a3f054276229ebca43141e1cf4c729b2b2fae292c90f93d6b1b329244d997b32616291c06998d91f4f762451f53d794920654521930b148e0be422093650526738ae76c81f25bd728e66190d9230a6822d3dc3bf2ee963cec799a7abaf735dc6c594dca51b0abc01c9ae8a7d36c7c9f45533aa664a34524873d3af6605c0d49ca3300e))) (q (ReplayFast.packedGroup 6 0x2922ad7d473148d543ea87938ca187430cad754cb855e6ca2db7db6f29956426440881921d96d76dae90e0a3230c34e3a54459ba65112c33c1f730cd71eeae9949ab0cf6bc491757719aea56c2a22d4452b62377adfccdd32816501c6ef91971b7a44e2ad8d3fd2b626b527e7ca3d007213bc7e7832908924b22a99d533149948ae9159bf92ee1688e5fe867917f56596cb29a22a15b1b6c4de8982aa03540452251e3855e59f2bdcc449313172968f69b1caee36b9cbb85985865e66129ebcd81148a6bdcd9a5533aa6629249eb83ad08b60ca4220987ca7af1cf49eb9533394a5ee48f187c7032a181c1639807215a291c2e98a493952116c98589ef30ce0ca4e3d9d3930fa429414e910322863c5c32e803d21c2464481a5c7b949254cc1948a473952116c224987cb30b00e427782ef3309478e5239533149272a451e845b06521124c3e5d39860274e2bdcc2a134517296a999ca514920a84bdc5ca5948e72949eb953323c671ec30387c70e7a489c4d999090da276448b78fc5133e67d2c84c73d27ae54cc52391e338f60b1cc038195215a72945249ca908b627bce89930b321271ec39e93d7058e27bce899c67109a0a74e979596b213292c277816528ba642452386e10dc65d72c84dc9132120a74ec35ca5aa662924e5480d3361571eea998a4938f628f28f1c2a1345151ce1df9454aa674f5ca99873d148a26cca3987c50da2516cec897b322de292c5249a17133e0b1c8f194730da24f5c52289b3058e45bc4cf9d912a661cf49138a071402729439e89ef244e28045039d13148a2924e54930b13665ecc4269a1722de1b443e280d3243262649c68a3f22fa507cbae911f0d220a4c14e906112b251f4928937321ee41b495090190cd653d2e52ca3d0ba672943039817235e1f74b7c890139b972965248a3f394a010ceba51e3948e0be41d6844123c600f4a5798c10542762451f9761053a45c49569c1725325b8490f9bfb22155b864d99d13263249447e4911ea95f2914a2d8a4b1492291c1d69c1b147951ce0ca9473148a26cc9eb95330e7a52bc52589eb3a265b84d0b884b109a662c8b898070c0e0b1c98398d92b42673c7e691170b9274dc8379a490d2a54244cb89913ad6418414e9c1726b9445ea578e3b148a5b846fe9307232e374ca9993d728e6445cd0b8a4b3326662c30395a1339e60f46df8c59179e624caa0963527c2601c6369d5334124b0c4f5873d3a260b1cc6c8fcd340674c46b68d81311a2f94af0884b109a663c65d962f366a377c6f997452d3a35d46c590d327ee4fecb16918d280e5c4c3e389b31cda6eec82a809d2ace374ce07865530d268bc83c97071d2a4712ab3d56709ea68fcd249cc922d56eeea998a4528e652bc52596e1342e212c42693d73326662c39e89eb260e636430395a13a26601c16399cf1f9a663c88b87c713666eec88983fd37e245f49b992b1295e292c4f5873d27ae744c98398d9339e51cc52299932dc2662c1639533342e212c42695a1300e3f34cc79bbb22260fecdf7930f842e479acc7d98f261d4ac627a8a712bb2692493b92b106b65314e6798bb2912484486d4fcd9492029422e9d8907fa04347e6583d8e7a292c4f5860722e2489c500983d1f624c62ce7d4af1c762914b708dfd260e465c6e989b328e6292ccc9884b109a4f5ccc599cf1b7e360462c963521a6445c5e7989327c24fdc6b69541300e31b4ea99a0925864feca5f9403231a501cb89873d2a6627acc6c80371e32292406f9d889e33680ce98988d35c2377c6f997452d3a2f9477695a12bc2685c7369567347e1b849878cbb2c5e35d46c59a2f20f25c1c74a91c4a61f1f9ceb5930ea60f4f5ca398a45295e292cb70998b0c0e0b1c8b88a49109a212cd0b89eb222e1f1c4d995330e7a291c9138a01339e72a49838a49148e72a498589eb0e7a744c052845d37760ff47aa90351e324184a279318a60f60f49d99307120255c448597612c1e45e4aec9a4932a6492481b8fbb1f724132bb0dd6b2ec160f652586550cae196c32c9489307972a61df9b30b39f292c4f5873d208207dc01b93af09ea5764d249953339d662e524884d342e27ac39e8a3f08ba662c51f80a505aa27ac39e9d1326166cc4e54944eb317291cc6c844130f972a68309a14adc32914a578a4b13d61cf49eb9d1328e626cca999ce7305a5b84a619b3d132e72a48b88a49058e719c52398d92b42662c52289b3367a07dc01b93aeb317662c8228ef703e64c14ded9be5272245f4e8d816d13d61cf4e8980a531ca6a9ae8ddd1b095e75ac19783332152458c8535d1bb0be100482a840d382e244c303917114961f1c39e9d1b261a17243ee9d373a4e65948bc8ffb36b21d6cb155ca9948a52bc52589b313d61cf49eb9d132a6628fc0529ca931b26e9c80e89b3367a520a80ed113014a27ac39e9d1331ca6eea8b1d1630625662e5239113374e0274ec19034a95f445ca3987c7148a4f5c27794af33164074d0b884314920eb4bd79c5105f211041ae835531820b1cba6901d295e0a84ec4574d947e601cba681bb34d671b41d68a451de63bdc0b6930537b6429c7b48059216642dc285975b07523dfc2028455319e7162e36c2f90a3e4ad2d35c6550b9a641a80ed11728e61f1c52289b32a661cf4c1696e1203a45c43039a6b29762674e0b9c6d3a6e) (q (ReplayFast.packedGroup 6 0x46c410b908d34e6371c6ed97092d4e1b7cb699a3f05da5392b53c21705525a9c0b28e3b1c8270829f1d3e3326970868ef9315b6f6735e8609cd6ad4f5e14b6e98b104da5a9a84cca410dbe1b5cc2b9075326953961aa8f0929c94d3ed889d2f269e56b483456698552291c524844101be59a44de91b924fa0eb4e559551065e5004af596d302b23cf6bc28f07037e3cf4889833b2ef953960d898b0a373266c365898aacd314e4524523b947e290452289bd24766a429f4cd81148a4fa48445005a3be5a7293fc6c70e921d2c9545695948e292c28f92a502ca5a5411082a91e3a13bc17c934925ae60645208a4524fe26f45248441200a00dcb34918b0d9671aab34dcf1037a1b7c7a792f12d41401652382f925696ab65228a3f0b3a26f4b328a0d104e245cd559373355a4014908527f8a7229229f3d1511eeb208c4e0915ead2b5a545478a48ad475a8c9f55d2fab0a6c42b4aca4d1496291c17c851f148a2f3c9f78ca5282675946358a412d2a26f4e978c5928f213bcea98f7527ce1b6ca4e9a17149272acbd78a3f256a6ff493f4f75948e292c28f94791cda29146569bd119ca4314d279afb0552291c525851f28f23934277816505f238f45248dfd088214d429b92b3391e760caf793a51eea684c01b966903796beed7d91b91f0e2134b68574794821b2c4de87e52e8e182c954916f29ca1aa484c5d2f94825a54522918b0d96292c52382f90a3e74bc10b9c913966685c524957d0a6a110429b835d343a4f3ad7dd66538c974beb4a8a410d96291c5228a4339224454d0b9cab147d5a5629c8a48a86f5c24df3953f286e50e28deca47076e46f288aca410d5e27042ce87ef228d6bfe520859735fd4666a0c9198b097462c1548a4b02ca210c4de851f25e613bcc2590cf222a3c1c164824f049a4794be18a3f1ec27254524859d075a5a52c25ca4b02ca4bc4b6f90cf30963c1ce975b119972330c521986b36224e92eb2d3ef3ac96ca6c3491412e1d3dd66df8a4729963dd2b08d5212c216b2ed659b29032a6bec5245aa59cda4a54d524f75a7ae4634e5a528da1724bcad94ca49149a290cd948737141e5f5c0699b0aad23179c8d55b29948a290cd948a4d39ba00e44d98a4d141e1cdc523844f264249ccbeb921f2d22593452583cb09de4a347ba93153816418ce1097b2ab4722a485c5aa59c7a72d2d94ca49149a290c5079273149613bc39b9321243e737452397d7055e06542229b29148a26ccd0b9816b6536ca4d5295a2b1836a7caf554af87324d32e5acdd3232e72d2ebaca47010e102c9b05cdd8e6e283c91355e3894a578aae2d3d735c26bace6f95c4adf34a6c9315667a536599ac5ac3893169605e29c97b2a033034ca8c9031212e53eac8bca4522962364c8b52a1a8020d4ab5eca092d796da6a6282f914961a744f59b68b96b501ce5a5417a83a505a836d3eb22c1432e4d9859d21721fbc865511fb7f25c4a977d8bf1cca4a5ca0497092e2639048608e5125dd507e3f0939eafb703148945091a12240dab06ce6d252d56c6cf794fcae234ff4b8895b0b93b6c9c8e59711a5825c42bddc41f0842295ab47c2f507363c9ae5ad7133969475e52584ef23ad5a1e51f80c72d0d452616a81f7008626cc9be9148a7475024d6e94112745735ea0e9cd6a82f505c8b05da5aa8275327becddb1f26676a82cd54120b16186c308f7cb96b53f49d158a7a8325a748b28e4cad475c2494b8e412ab555167208f7ca99736045229403363e58b29a5d40b1bb65c4c9fb93a3a82a5d14a0e98bf39af45847329417a52e4faa8c4cdef231143068609416b6f7430472b569dad3a505a7bed69d1cad6e9e6f08df4a817377ca0553f79bbe37d2869d0d327ed507674a941ca7d73a549f55311a90a4c42cb2d965147d4ab69568a4ca7534ea45205c3fa43e27a4e1f5695ad2a6e9ac3ad87514956a5e7709a96b7bf6f7c5264f779eee29327c0cf811ef96a6ed4d8a48af735ee45245909b2122912946c1952519734ee698a46bb27764c5205b79b6f2291ab0bd61736f54cc677b9330a9cb3e347c894e4a55727ac9555d39ba7229128a0d14114856856d0a8a42bad375a45215345a68a292add7c21b375d41a686c9068ac4b11dcb125d15864e7452b9fcee12e7d5c664269718a81b50349eb50d9b1264362d65ca493596292ca998a4d0e7a5a1490d91b9148e22bc8379cd71dda3bbc77893a326966634421941b29954e8e5229d0f27460abcaa2534b89de71aae6bca49149a54ccb428a47088a1cf4d658a4b39ae4d2cb5198a7058e14e4c5e9cb53b494e8e7ec8a48ad472934a998a450e7a46e490d88af141a4c8483797d70542576cb519c9107da60da9a5ca4d0e7a54cc5218a1126961f9c2f593a32642486c8dc968f0eb222bc83797baa6972924a998a432e6e291c5268a110e7a28fc06397d726961184d4d534baa66293439e8a492e6e291c2229acb148a4d2ce4e960ca69729348dc921b115e41bc50897d71496291c28f8a4905f213bcc299c6b2f2a4d2c9a484db02ce5f6ce7955b5936656d2d21d4fb2061496e92d94f4ae575cac6e35059a0b2690abaec9b50db6262ae97c2f723c9719e8c69408af9f0dac1b4938ca62b13bc98a5acbaa6254cabddd7bb35956a6e1949a9ab9f31104e7c5c77b8ee19c4be759f5889e60faa99d5330a72) (ReplayFast.packedGroup 6 0x468e6b68bcf27de3294a099d6537a2693c6568cbb1986290c8d8986b27ae37f45248a41148a16744de90c529964634b348d8118d6374c22e9097271a56cc21f91a30dde1bc437998ed0c7e18dc9c351a398b2754c8468dc72696397472f91a309a2757cd6d998aa3332f94d5696331e7a374c84698b91b8e4d2c72e8e5f09a2757c8cc4fbb9f76481acc5d88f233169ce522966927522904d3993e733161b7c36586d70dba5804885598b948a59a49d4976134e5442e52584ef32f65dd490f9854b7f75c2498a56e1947e0b2410b852708ba608cdd780a5212e6f4c7aa91e504ca05c496553e7b60e1d1c9f387450dba73cad39ca490a6e14d46fe8a3f2cd24ea4d538a4b179e339491a8dbd148632ecd3184ef34e66e045215a73a7de3294a099d6537a2693c8d88cad198661ac9eb8a451496290436f84ef333e085c5f38a3f02ca39b471e90c5299646347269c9125e6685cd398dc725322294b329c952ea247e490f903b279e5b4c1339a1d05de4d24b9384c72f194a666e995bd269569deea98ca5148632ecc4791b1042e4224cc48be539be52fc1649232a6df50ecdd3974532ee4b3ca04970926dd65de6e99bf928725c4cdf393159c824c528ccd67f2bee5024d6e99892e265d14a1d98bf2e124664b729976aec37244d83884b109a45429b7d7132dc96e0651f82c9042e5c7c0529baf2bc661d2adeca3f08ba6ebcc109a132b7a6e02c25db99246563a652089bd0d9663b43778988ad2b5a54d885c21a3ee08cc1189344a31758e4a8c9854ad2b58ccc359d47b446751add7ca3f0592037ce1a53a98a722922c27ca410d4a613a91aca49151e31ac5e7923518b2754c15493a9375e477c7268dfd149229045229695137a39b49f78ca52826759467290c537a2693ca6596691b0232b451e9b252d6e35b46e9988d232e462c4f489bd3b12260c36f86d70dba6164b0097751485462e51f8be52bc23dd48c5934f236232ec8469c9d1aea724ca2294071b925d146ed905f2e1264d291ad3a914922904365899b225d6ebe5248a8f375d632e93293cab75f37f45249695275259a45208a45137a39b45e793ef194a504ceb28ce5218a6f44d2794cb1b0232b46358a3d375e2924b4a93a92cd227a45208a45137a0aa4ec489830dbe1b5c36e98592c02632add7ca3f17ca5784b1985350a6e6c948dc8d6d18b26234154934f393a35d48c58a43197642348d8821737fa149cdd78a452d2a4ea452089bd364a28f451f96691492462c5218217088216744f488a5289a715c48b931b2d7a280c91a8fad213148d6953898b347e265c46f88dd353a45549b983f320ea1f8c91a91e7236e73e2dd7cdd337f251148cb9baf2e8a417ce498dc91bb65c24e108431065e5004af596d302b23c1cc7498b0b843290c524844133fa38ec7209c20b92735b46c08a4518d6724c52059fd8a3e0be4cfe9a1d2e4d462e52089bd34be6564bbd91f911525b3ac65d7751485564e8a89592a75328f452296692d2a6a9c9d48e4d1496147c71e8bcf27de3294a099d6519ca4314de89a4f299632b46358a41149245b451f8be5355a57847ba9633042e6ebc1d698cb14920eb410b85370a6a37f428f8e6d1b0229146528a412602462ce5686cb222a4e9427a992738d66bdce4e908d08824e34b888455396a468cd0982a52e15632e154816509de6ff4cfe98cb2e160f5c1ed83d330964dbc9a4991d08625d828b6c9bd3b12724436e916d14864f9cd835aa7951e29229d4ca4b0a3e51e28b6c2a930b21b7c4c159a399ca32949d29b11269e31fc640999f042a668abb0cf4f315e73c47ab98b09eeb29045218f753a7f2904e9f8a42b55b28fc5229665141a3fbcd568603355574febd191a521715a5629c8a48acd359a4b4a8a47148a290451e94e5137a1b6c8568a49342e212c2209d3f29ca2904b349761148d74fe51f86070fd274fc83083ad30fa75ac91d916d2752290c82a9aa71fd6149cd3b5761948a42b452480df3b11590e5e78a3d2c8667eab53cc6b179e754c52191b119763294b538a40b26b49a4e6b56a7a5c65a9a7e8d7ad2be25eb486e8fd1346667eaa72c539149147b6a7e974520be50e4a1e8ddb2e126dead39cd811ada75946568cc330d635d46c58a4518d62904d179a7323da58ca7c1d5e1211142366c08d6d1aea362c52191b1197629146529a72b6f7390cdbd91df39ad4b8e52191b1197632945e78a3d311e62e4b21d51721ae590c7cd9280a75b282c9d64f3db3f656b486b50719c866deae49d0892a2e724ad32cd811b162914d329a72a8af515c81856a798d65a9ce269070ad4f36045228c6b14826624d379070acd35a545238a451482292422082a92cd228fc2ce8539151e26f48dc96a7086a554495394010dbe586483a9d831e7a057c0ac95eb25c2025c81a80370382084c9719baf14821abc5214f3d9e7a291ab53cd81179e29046529d65195a339452296952cd22f9451e8a3f2bc231acb19934f149214e44de9b251ada35d46c591b91cda2a3c29b85351b7e4fbca099bd1349e4f5c1548a47088237f486294cb231a5a9c5208a452d2a59a451e8a3f14922a3c2ce8a47088255a448b8a43353a42341f6947f2da6615c83a91550bd23e0cd5556a79ba66fe48cb9d83075a6a74a7e9d6b08aa5d1482f96a7147e2914520923b109657cab53ca431976)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4762da0d2271fd64c64da087e920ea715c98c979108ba0294b319bbd1eaa05c49849c3538f24f92b30d669246a27a49d492271fd629043ed87eb14861b6c52289bd147a2924b308a0108ba51cc052966307fa6bf483089632912173c47e995f0a722922cafd2631306583c4978931109a2404c3d960111a548d691a995f2752290c52086db148a26f452482171486149c8ecc0df1486290422e80a523b25fbacafca4514824ea43f486db149626f4e6c8a49246a6e045215235bac2290c9d48a410db629144de966914927244425884d22b248d4b3493a9149605945209d610db64bcc5229c91109a212c8ac89bd39b22924c939afb244e3facebb5235842e647606f8a41244e747422e80a523b34184a7391d8baef290c052845d0fd241d45258217375e75dccb591e72f220bd4c8f934908566472a69c5cb29a5735e10e821f24ca58ec81853a9a7522904e6b8a452cd227a491a9775115222ac85c9760b9af14e45245235acd24ea44f49235148a290451e8a4339ae26f4caf9075059228fc2ce9a65114a5e3ca26891722aa17a485c97a51f824aa49b98fe911b666ead32dcd72cd228f45228a4332be0b2451f8dfd246a36f45e793ef194a504ceb29bd119ca693c8d88cad1976330cc3593d7148231ac9d489bd23723164ea99b251ada35d4d328dc72bc22f94e498e6d218a532c8c68d811ba66fe4a1d943937ce6e9cba2905f23da6dec6f38de92a7e658447e98692ca25f2acafd3a92cd25adc52093a939ae29145248a4330ae1b7c6fe89bd364a4a9cd1f819d033e657c29392351b7a32946358bcf23723164ea98ce5236232eceb28cad198661ac6b68d7534ca371c73693ef28266f44d278d8135ee28f4a2290972e8a66445219857033e067484b86df0552085c0b2926531965cd405196e121e2685429a85370b3a6874e239229246665ac17a9ad6b32338ecd5396e12bc266446e98ddb1ada4fbc65294133aca6f44d278a43236232b465d8cc330d6085c86294cb231a36046359977392669dc5f29c4f35dd735e29c8a48b2bf48d46de8bcf27de3294a099d6537a23394d278a43236232b465d8cc330d64f5c9d490c529964634b348a4518d6290472689c132be38ece6b85391491735e7369b25237235b462c8dfd1aea754cd328dc723be5adc6e9934ab2bf4ea48ef8a41148a270472692351b7a2f3c9f78ca528267594de88ce5349e290c8d88cad1976330cc3593d71b026bdc86294cb231a31ac51e8a4932be1b7c3658c590552754cc2c8a3f17ca6ab4af092e31ba637f46bb940b34ca371ca228ddb2e8a417c29c8e6d364a724ca1c9be724d2735acafca3d14822914b3493a9148629248ef89c11c9a36045e793ef194a504ceb29bd119ca693c8d88cad1976330cc359af713d24314a6592351b7a4634635995f1ada73646ba92a70a7239b48dc9c9139623164b1d8dfd109621344c88997126624ecea99915211a374cdfc8dc7288a376cba2905f282a5a9c2ce95e1326a37f452080df34c611740ce941d212e45849c693eb2b664a5cd768e65249649a43fa87e334e564d65f29c9328726f9c9349cd6ad4f339451f8be72d4e50e4df39934b4e74afcb8453a9acd229145208a3d275226f4d3991990fde6564d2f93e723f263a4b7786df0dba58048855199a75228f45229a73149214dc29a8dfd149605941549aa71cda38f45e793ef194a504ceb28ce5218a6f44d2794cb246a36f48c68d81195a31ac5208a43197646c4661986b35ee4f5c8cc91651e7a1b7c36586d734c6615c62c8be520ea754c9718d7734ca371cdfd9099248e4f8a79eca4b233248d46de8bcf27de3294a099d6537a23394d278cad1976330c52191b130d64f5cccf93a92cd228f4d398a490a6a37f4af08e3d218a532c8c68d8118d6290479e8a4b275213bc8cc92351b7a2f3c6728a432cd228f4d398a491bfa57840b29aa71c7a698c0cf819d2d7a4a7a79ecbe52c663cf4c5c8d7734ca371cb7556efa5522902dfdcdd3288a502c6ed97452e2613bc0e295c337f55bae8b28a43042e39b49798d6d26de6624b7596ef39be52fcc2556bd9482291448b96bd114a45949f78ca528267594de89a4f195a32ec6618a43236261ac9eb82170b3a059415489bd1cda4314a65918d1b0231ace5892f32ea2209c5068d6d243e277cdd993731aea3c74d1998691b1668bc6e3936f34ee3164aae927124b54a7e52182c9042e149c22e971f014a4a7c84b83f72c42129c24d9a11046e4d0a8ccd2351b7a2f3c9f78ca528267594de88ce5349e32b465d8cc3148646c4c3593d7042e4ea4b348a3d148a29246fe8a4b02ca0aa4d538a41137a39b471e90c5299646346358e4d09de466436f86cb0dae1b74d319857038a3c1c62c960117ca6ab483a9d5325c6374c6bb9a651b8e4d2c72f9a1324ea3c74d7f921f129e4c6a8ccce4d246a36f45e793ef194a504ceb29bd119ca693c6568cbb1986290c8d8986b27ae4ea4b348a3d148a69cc6fe95e1148216744de8e6d1c7a292c86294cb231a360463592f31ada46649d48a4125e62914e48884b342e72c47268a432cd228f4d398a490a6e14d42ce9aa7137a39b471e8a4b246a36f46729a63033e06748d188a52cca245c84f9c9535f65d444138a0d356e766c92796bd0d4a406c7e389df37664dcc22e90970b96563ca828fbb2719) (ReplayFast.packedGroup 6 0x40d4d469780a7135dc452092f30dae5b8c52386dd2c0265ec36582a914960594c5e86df136a4ea451f938914861abc507984912ca421c97e9a271e3a3ff4abf9cf13ab266548109034aee314e452452fd941e487c98d56e3a7522924547926ea71361645245755aeaa4e22911ca4b2692665491196e31e3a0a2497e57c3af865dc28dec44123795a56b4a8a42aeab5d548459034b1130ae4c445755947e04bcbaa573d947e397472f925d099a1344b9e967521c266542e780451dfa3c049e8933aae7b28fc1649755025a5cf4b7e57c39aea5f0aa19c7492435457e412915ea94f4604940904732fd71de51e9c77294e49d2be1cd831b166bcae3dd78d38f55b16b288f82a1e752ac87956e5af222294c385d2f9c7a36f46528bcf3aca32b49f7941337a2767c86993f9148232ec6618c6b18b2754ce979773231a291c9678d83281a5024b898a432362292c9d48a3d25c667446e39add27465d1472e8e5f2dca133c4bc897b2e1266fc940943528756a8e6e3988f354565f64ef997cadeb5214c505d73855a574ae7ad7f939e9678e94099e2a1133294cc49cdf297e61b4c9f9088a5b74b6c99f5d79baf2487ceb955d1a1725fc2b8ccbcf2e3228f2ad6cc6b14822f3c62c9d532b593e0e5e78a3d147e2f947c15315a8125c24b899314b2e328f417c8441118a65c2bf7ca43042e149c51f9baf2e3e66b4bf796fb2ba21284c3a5af3994a2f3c51e9a2f35e63e74cae92812dea5b12844d6f5211170e6ccd9a711b8e4dba9c1ca430592085c7798ef52df62a84cbf58a9af4e62a49c1921f15a270e2e11c2170a3e708a974cbcf25d228f2eb9ca4b043e5464a4f9d72b2f365e48ee54d79bb6535c6e35a799496147c0b284ef05f24d24268844134f24bfc04497c2a8f3292c28f9478baef292c0b287e93aee28fa810cf612f0159b6652953f32c259b48105b11994a75946568c6b14823164ea99b10a9af6bcca6b9a2eb577737cd5d5caf994a737ca5f8f9d327e66fce57509b947e037c164909b257253c2e6bc4ef39ad49ee51f8463061a49ec16480a5077a50ca8feca3f08c60c3452182170a4e49ec16480a5077a40b48fe57478e865d1ab36d66d2efe59fae60d26534a24f2c7739c74b90752aca8f9032a99f49fca6754338a4e0c3422d9c35286640b4e4191f73982527c0bb84b6a7534ea452655adb3f656b4b215695994a2f3ceb28cad1972330c6358a412d2a28f286ecca5179e75946568cc327de504cde88a3d2f5a4374ea3995ca9af737c7ce9abaadab737c7ce99beae3328fc5f295e132b971e66c08a45349e6234d9a9ae130d659b4afb596d948641d43f48a3f08ba0294984996caeaf5eb4bab90dcadb32f9c51f93a5269e2ff45fd96f52db268ca8e9cdd31b8e376c7268e3d1496474ca1c98bf283250748b093eb252e3994aad8e5d1cbe3904268897b2cfe46229e1d3c3206d75eeebd8dc6a51328f48ca9c772512173c4809102a7534ea4e3c971914821b6c3f29510acd349948185719947a29149d49c792e3259a4b6a94d70e961d248ac91f92c026542a6bd6692daa290ce3c90411f2e3e549d48a410db629144de8a3d1492489c7f594d72cd24ea49138feb1482290c52286db137a2924cff93a90f5a291452093a938f259a49138feb0db6165c4de966320c24e747de8fb90f724ecacffc21723b1535e51f94d70c0e1fa4cff995b351e4184a39917d20aa085cd029336b897290c29380a508ba5f84e25985f23a25632b6aca3d148a4ea4e3c97191482165c36d89bd2cd2292cb6a8a3f0c0e1fa4c1a99ff0cae63f4d4798031f72418482a93b302ca0ae4b6e9ac70e961d248ac91f910463edad63d607052e6852b6aca3d148a4ea4e3c971914821b6cb3496d50e961d248ac91f9358e29143d587b310463efad63c8231f6d5b56522966927522924e3c8a410db626f4b6a4fbf9f7e6b1ca7056d59486581c22e8a410b2e085c15091d9148602945208a3d0fd21ee43d696d50cf24ecc7dc939d20c274b4b3156079fd6489ab04d9b3206971e6b3493a926164ea452086db148a71e43a5874929ca4aa2e3cca41148a59a49d486db38f228fc4de99ff244e257452293a9148226f436d9c79147e67fcb349609244e5ea47f58a3d299e316430396070f961f0c52187e9042e36048d88ca5179e75946568cbb198657845f2995d3592461c6b68d751b164fbca099bd13b3e6bdc86993f9299672746fe8fed23ba41842ce983518d66ab4dd591df22e228044ac8dd31c7665d4a4c9a2f2e225114ba29249147e167463f9a3325d63f4c489917ea4934f7ccc48dc91bb64bbca728e6cac13292ce3c8a3f148a59a49d48a410db64464dd58feb244e1d2ceb092a8b75771e451f8a452752446451e8a410db659a4dd588a91156580483d92a902ca5822dd5ca4138f228fc52293a9223259a44de86db33fe1674c1a991f0e967584954560985525822c8fd17120c228f43038a430db6581ca67991f042e0ae4a4c816509de0904a429bab2552514c9249251258e0a5cd895bab947a533c30381a1244e6c4cdd58a0125d64b1c01e91c712025e1ae3cd3a914821b6c5229669149271e49d487b514824ea452292352cd2292436d89e9148626f4b309b410a722922da0c983109a6d02e3cdc790e961d2429c92a8b8f3290452486db148626f49138feb042e)) (q (ReplayFast.packedGroup 6 0x3ebce5b8fab217a4bd49ce87df0fe243743769288a52f290c65d91b12b7a330cc358d7537f2666ca229411282a50748b093eb252e3994c5f8dfd2e8943769d492d51ada2f3c9f78ca52b62504ceb29bd127f6360ca019a4f311a6c9c6e98be7147e5a5486e999b39695e6652584ef053a0a7cc2a56dba75228fc52484610652037cb6d92fd14965e6452099fd31625fbc52092fd316226f4bcc8a49275228fc230832901be5b6c52586cb2f667364425884d3ace6e0452157ef82ca13bcc869d792fde6e0452157ef949613bc5089775244e487c3a387452c266152c58d3a92f32292451f8461065262c4bf798b1147e5e645249b9f2752118419480df2db667f429a853714962844bba9227243e08840b282a9321a4f3c1208f1d310247dc8eb9349293e0bd4788921d36aa61f47a08279087e4b6cbc658b189de292abc5db9f149647dcbc5921cb3fb291c51f80df275211841949a9caf334bf47368be7147e4ea4b7192d51ada2f3c9f78ca52b62504ceb29bd127f632b45208e3d149628f47268a0d136a5e6436d9ce72eba7364d0b8a4908c23ed4cfe91b1114a4b3cecc92272616715411087490e961ef46fe8cbb3b3e73cc661962d1b066234d9398b1148226d452586db39b2393451e87c932e236f49d496e325aa32945e79d65195a4fbca099bd12616767c6b68d83311a6b8452086db147e28f43e482c92b624fecb169b271976330c11092cf236211844da8be71c7a292c15082930a6e1ed4b9e97f9392e4e8c6e3999b359265743779921294d62c6ad681653592666c9fe98b11b7a74bc6e3908f274614dc3d7973cb1630be446188c5088271acd1c8355316200f4dba5971918665c2cfeca41136a5e6436d8fb527525b8c52485370a6a67f27daca430e86290452187e51f695e6697e8a41141a39b45f38a3f27525b8c96a8d6d179e4fbc65294133aca6f446568c6b14963394d278a49065214dc29a80df08c25b6c98d997b243e5e645218cbb2362330cc358d75312267f4967907f14824ea4b7189b5149214dc29a8a3f08c20ca406f96db32f6283498d921f2f32290c1648a4b0d9672b4e6c82a9279e0594c2b86f10de60904bfc9881036a52141ab900f214a5d5283fcc59055205942779c2335ca4b8c78e8dbd25226b84d178dc71bfa35b45e793ef2b62504ceb29bd127f6693cb168cad198661ac6ba98912396393471e8a4b274641fcd0959fd8652292c523844133f95e669d48a3f14921184b71832901be5b6c50692fd2636487ccbd931d1ada2f3c9f78ca52b62504ceb29bd127f63394d27962d148226d47368be725aa292c3a386af320a5e64d5790b922be5b444b28dfd1b06421c4c59cd91f56623480d9023217a4bd4d9390750ed61f7c3f88cb921ba42046689bf330f236f417c8165244561e671e94092e262f3ceb28cad198661acccd8e4d148228f46e393a32ab6397472f9a7130f225e4cf155b1a826434a8c0cbcf27de504ceb29bd1349e32b4661986b227235d486993fb2c5a46345f38a3f147a50549a5941d1b8e4584d1793eb25224a5cc5c8e6532ba62fcd1191812b625d12a07d6fd2069457e8af940ea5fb14e4524592d947a241c2e786553259505e15c87c90389556e71e8a4b35ba50ecba29709317e3904a0c955b282d4e266ed96a3b17e397472f941909a225eca0e967f2d464582b71ca4b2dc64e249d48a4925fa510c186845b05520594e6054439482510cbb886df25e55dc69d496e3149a4e245248a8f0a6a14dc97e9771148e229410b9751243e5f92bb8c2a91496059410b851f2ae65dc4c0c970b2f0a3bec9e582672c2e569cc5891f706060bdc9a4934d09ce5eea97eca4128862684e59538994824e24a2186df25e55dc628f95732ee14e269d496e32712290c5248a8f29af116c1548a4b02ca0ca4cea94d7271a487cd3d54d7949613bce6b9854a757290465293ef28267594de88cb9195a330c5218c6b18b2754c7e88d83311a434c9fc9641231a6c449d58d7529fa362cba294d7262972bea069caf35c14e265209443134272cabb8d8192da566a66ba94fd1b165d14d1799a926295f0e36f86db34c543765218be7147e32e486e8d83311a5a54be154438a722922e5adcb528864d2ab71ca4d14964ea46528c6b14822f3c51e96e3148e36f448397711cda26d497998bd0d961b7436f86d719ca3164b0081650552754ccbd93892bc22924b0c907525fa290c65d91b130b22f9497190f31bfa64a42ce884309de52ecb02898d362606fc946924f133a613c01e85cb240a67648d79006b25338f4eb28cad198661ac9f7941337a2693c6bb9929218a5dcc8c68dd328165c4cc488e4d149631ac5208d8333a2371ca2291d3269650d4e279ab4a1e72904bb898bd19ca4bf452191b1194a2f3ceb28cad1976330cc3593ef28266f44d2796e31b7a4bcc3658c6b18b2754c15486d7147a1b749c48a490dbe61645f292e31aee64a48629773231a5784523960132f6292c0b28e6d120e393471e8a0d38ca4b3c87997511bfa3f0c301921f300a536c9e78f1d04de6b0cca190372cea4a3c7f793a335e6371a97ed77114824bcc36f86d72dc6291c36e960132f61b2c1548a3d2712292429b8535149605944da890727521abc5079959281e612497e896531163fdc84382411e3a2634abf9485378273c4eac9245332a) (q (ReplayFast.packedGroup 6 0x4c544da81651482379c6f4953f32c2570c47e88f737864bec8209978abfb29045248539252e1fbc52086cb136a72cc35786ef273573d66fe9111149214e473685350a6e4ea4b7183291ada2f3c9f78ca52b62504ceb29bd127f64b546c19403252e32b46358a41149628f472684ef39ea3164ea995fd18d62f3ce7a8c593aa6292c52096e3149214e427789b51bfa44447368a8f0a6a14dc6b693ef194a56c4a099d6537a24fec9d492d51b06500c94b8cad147a65649858a0f334e3394d27988d364e4e9452086af0fde26d44529aaf3222457a9d2d26f1b7a6b849ea9b11274a667c63f8c8135b67194cdf55fd948632ececf91b13846667c661988d1b7a6c9cd7095fd042e46c41548a4b02ca38f465288a5259e5d4490f93cf1e3a09bcd619a332cea67ecaa593a2abfb4f5422d9ac92e3267ec63f8c81389e7134d6d82152e4a295cafe978d05ea582c0969650aa976b24aa55c65842a0bd4b925cf5949214e452089b51bfa44447368a8f2dc635b45e793ef194a56c4a099d6537a24fec9d492d51b06500c94b8cad147a72cce7a8a490a722904e59899f0d96764452596e309de26d47268dfd222239b46b68bcf27de3294ad894133aca6f449fd93a925aa360ca019297195a28f445292cf141a5d44e329abf32f665f45218cbb3b3e563c8d88cc3311a6c9c8c99ae12ab65c6437986f10dde4ecc31d863f21f5556ed64999b1c7a5024b8983291482292c51e8dc72746556c72e8e5f34e225e4c5c8ce50fd2181c3e492fb21de71dae7ad26f1b7a4634e7a8539148226d4bd986cb360e1abc50797f128924542e7aca431976767c8d88cc3311a6b8437986f10dde4f54c359ac919ca5c6430398350c664eca9eace3d1ba6502cb898e4d1ada292c6ba999b271351146e3974527124d2a8c9d21f065228f46de919305f21104462835d27aa450c15c9cf4a1df4ecc8778389007a526ab6dc30d39814bf68f282f506b944465248a8f275249bc5235c65948272cc52086cb136a1fbcd5786af2fe245449cd9c650dd2444294bd29727525b8c97e96db2db229241948a3f354e56f4ce5930b23f9672e14e8a410db6292c27789bd27ce672ce9a96073aee6472aded3a92dc64bf4b6d96d9149214d429b9297354e2f9c63595bd18b26b945258a3f25aa35b45e793ef194a56c4a099d6537a24fec6568a4119ca668cd278d752ee662448e5916d23fa49eca3c9a3d1b7a4a4489c9a2f2ec251e46de8dc71496459415485350a6e05947368e3d0dbe37f4dfd55bda52e28f49d492fd2db65b645248a3f08c629045259aa72b7a0a6414e974724fe290c0529baf299240b41b784ef2c0e5ddcb7d988723ce67cc0ae8f3105ea4d1aaded3a925fa5b6cb6c8a49252e6a9c52086cb22da5d848fe516dadc635b45e793ef194a56c4a099d6537a24fec6729a4f2c5a4ea497e96db2db2292429a8537252e6a9c6e98e6d147e4b546568a411c7a292c726916d27ce36f45218cbb1bfa46348d895bd19864604c35911ea52f4ea45248329147e118c52383ad088261f2b6cd3a92dc6292419496d9252e5b6c15092d71f6a4c2c8fe4fb5a52e5b8c52584ef2db25b6c9d48a4906524b5c29a853705424bf452086db1ada2f3c9f78ca52b62504ceb29bd127f64b546c194031cda2f9c6568e3d1c9a26d49858fb51976767c8d89c23198656b4c468dbd1bfa6b24d9391393336371c94c56d997ce4a5c52581652dc64ea451f96db08c64bf47368ce50552292419492d72db245941869b9f28f273046de8dfd2d295b66b7196db252e29249d48329147e037c29a85371c7a35b45e793ef194a504ceb29bd119ca693c5208cad17ce31ac62c9ae52db24b54ad893fb1b06500cc469b2733364ff497e8a4b09de374c7368e4d23a6708cade8dbd1b8e37f49a551d3a5fa29044da96e32db64a5c52493a906524b5c71e8d6d179e4fbc65294133aca6f446729a4f195a2f9c6358c5935ca5b6496a95b127f6360ca01988d364e6fe46ba999b288a50447368a3f148668f450786af34e225948e99a791b794b5e1548a4b09de059452382f90a3e5ebc9a492b51e864b5c14d9b12a52f4ea4b718a4906524a5c52092fd0d9635b45e793ef194a56c4a099d6537a24fec96a8d83280628fcb6d84631ba639b45f38cad1c7a292c51e8299053a0a8429b8535353a28fc9d48463252e2924194930b391d6a765218cbb3b3e47f48d880a5375e56f4a648cc3311a393495c9b27136a72b49388dfd353a36f4d70934b1b8e666cd64995d0dde4a049ce904720c2726ae47c2a1353a291a94bca3f25fa5b6c52086cb14924ea41949297061a723c06f91fd373e292c8b28ce508c639b45f38dfd353a36f4b4a909b0ee61ddc9135695a7525b8c96a8d831ada2f3c9f78ca528267594de89a4f311a6b84ad893fb28066c9c6e98c6b1c7a292c51e8cb92d2a35d4ccd94451b8e5d146ed936f262a69c4cf7966d344658cadced881264d723edcf8a4b148e0be428f844124fa4ad4e479cd1373a5e2ca4f97d9242d4a5e5248a3f01be14d429b93a92dc64b546b68bcf27de3294ad894133aca6f449fd8d8328063394d27988d364e4bf4b6d8e6d195a38f45258e4d252e4bf45209cad133e26d4bd98e4d149228fc06f93a92dc60ca467286cb2db6118c7368e3d3092283c3578dfd353a669c52398f9244e) (ReplayFast.packedGroup 6 0x116c84b942f385a40c41c3992336da4ec413f82793741460e52592652a3175ce1529d72ac4b064cb1259a9a81a66a2de5cef7379664da78fca450a06013419c9092b463149c10b82c702f209acd184fc5947a1f247e293b29eaf292452584ef02ca2914b7182a9032a5afcab68f5708b674e478f8a4d1492291419496e31496059415484ef032a5afc7ab845b3a72460ccf28dbd327e374c96a8a3d222257847268d83179e4fbc65295b12826283c9859959244e339482882212fd232e4b0c9d49059e693c5f293f92c824164a96986b35ee6c9ca0693d51b0629349858ce51496059415484ef032a5afcc9f93ef194a504cea49a4f281a291496a95b127f25904d7b9b27141e489c3a2988b1bfa4d2c6e399d13172435c7c78c592c66560c63653d59bfa4f528c1c45b065267945234f1f9486414410b82c723ca628415094a928fa48c481a8173150e01ec78f90972306449a7abd6e31496059415484ef032a5afc5248a4d222228f45068f57244e73d4110921f279e486c1548a4d2dc6291452483291eae73d490f8a4b02ca283491382210482521427781952d7e3c74d0993cf259e229496a8a3d222257847268d831c7a2f3c9f78ca528264c2c3a297e919ca4144b0c8dfd20ea0b3c5f2905937a24314a969a4f28064ff42f58329147a241cda5924f325a536cc0093a10d4e666ca6c53fd9ada6234d9393fd2746116ce9c99e5327e36f4b95521b9486414490d91e50c0e14d4807599b88b667927abcf57149155b60ca8329009a0394ab653fd948a0ca496a9ae127fa36f4ccd844130d668e4c9f59e5888267929a5ce3d28165c4c5258ddb26966e9cba296a2afd314e47365571899a5c927abca4708822914194845b075a61f2807ca450652292c27781652dc628f477b8ef507060bd48078f572e4e4d2401e845708be55c426197e92fed486e51e8607120e28344529b4b263e486cb77997d356e7664a6987490e964564c45858135a66222e06ca47075a147ce069cd120696226ac7920531124ecaa69c6070dc641bc8ac94d2a7831b8c9e053c79bb652fcced5369948e147c044840b075a4da2888d11114996af66529abcac7b0aa480a5abdb57a5d5a7abca4b206a3d5cb1e56ef8442486a7abca4521c240d47ab9c2ca2232914b718a3f2222290c52480a530353d865238f611495444651f8a4508c644449858743141e5f5c5238a4505426a6acd0ca49252f1184d4d4f619ec20bdc9b25111941e28fc52296e3059e0aa40ca8a4908c2037cb0c99cd04425f5cd4d8a46adc75b8c526502d81b640b2b71d6e322224a5c9d48a4b147a292427799a12c765bbc52198a92dc651e451e92972222292c9d48a4933425bbc521821709de58ec5238165151e22949e358a9abfa3b9cc6553c7949613bc194845b31960ef49e380a330fa54e4a4290a531515bbea3c8a470552292c27781650a7229044de9a5f32b24994b7786df0dba462cb009ceab343444494b96e328f2291c524853933415b8eb718d6d179e4fbc65295b128267594de893fb195a28f49d4929722224dbcecf962d1976330c5218a411382167496a8c6b1496292419485370a6a2a3c29c8e6d09de667ce118a471b7a46346fe99a118b2754ce3d82a9149605947368a43042e46c47268e3d194a22949678a0d104e6bece7a9bb33a6a487c6728f1d30d659d4d198d7522726a8c9d15c7bb8f61fa430391190db674d4c1a974339e64954b038fc9323d71eeb718d6d179e4fbc65295b128267594de893fb195a767cb16918d27520ca465d8cc3148646c496a8e3d14963394c358d7522726fe4c489713271268bc94898b9311e5c6463f8c8135b6698c10a81ad38f54e266e98e4d1c7a4e2452559a1948227042ce8a3d395a5ecced386cb133e265437886f30dde212cc76939d0fea1aac927960133414dbe52584ef14822924194853927ce3dd4e118a46abfb116c8c8d265232173d64529750a2232924b718d6d179e4fbc65295b128267594de893fb27524b546c19403195a31ac71e8a4b0a6e14d429c8e6d222237f4e7a91652bfa31640b282a928f2754c6de918d26de5b8c5e793ef194a504ceb29bd1275273d4afe94791b7a31ac62c9d530552292c0b291651bfa444452485391cda32b45209cc1275273d4afe9111149214d429b8329252e292c0b284ef2c762294ebc8a410fde5d4490f9855279e1b7cc4094f125725d948985cc19ba6116c1869cc11972330c7e893ab261633929d5d2d51b0635b4c469ae119724fbc65295b128267594de893fb280646346358c593aa638f452593ab362259b4e1c536f948632ececf91b119866234d70936f1486667c65d84ef27523294b8c99fb373e31fc6409c4d35b64e0ce329034a6df6b24ccd8dc726de69c4c5c8ce52f32487c98a845b2db54c564529750abfb292ce7a91651bfa444452485391cda2a3c29a853727525b8c6b68bcf27de3294ad894133aca6f449fd92d51b06500c94b8cad148238f436595fd148632ececf988d364e4c5488888a52bfa290c10b8a41149214e436585350a6e4ea4b718329252e292c4da9cb32ea2736490f816505521bcc37893cf04826204a429143214a70cc97e53159ba649bc6de9ae1262a4ea4186845b194a2f3ceb28cad198646c4c359ac919ca5c6414f990d2c4a6f1298acd75333651146e397451bb6)))) (q (q (ReplayFast.packedGroup 6 0x14e4ed393bf384211d4b9a961d38d24a8c1638217054614dc29a82a5042e0b1c293817914962b444d984a92f66212cd13915d246251f417a826d343a08c4119934d2e9e4d22951ca3d26063d5cac48a490a72769c52199592915708652596e3220a29249df9c213a16059427792a33a1240d49f3c2a902ca69449329cd7212e648c8185c2194964414b7193bf14924994b9a9c21147a3d5c9819589149214e4ed399592915708652181790a4e68c4163821728fa6854051961d38d27084151548bb44e4ad67c8980cab132924b719589220971a69df97352c3a57ace345589948e292c17c851f25661024202936924ca46f49df97352c3a57ac818958923ee4ad40b781632692139427585373742522cd9c5105a20a3d5c98196e327ce290c524905122e228f43038a4b09de05944d9960922220aa40ca82c7042e667c29b85353a6a489cb5f8a0123d23bd417a98b7147a181c3688fc522de76444cf958eb16f6724e5e98b703f25edcd78803d2f1a0e6422a972726c6685c32e9b372765441629c8a48a7cf4f9c5478a48a7cf5b8caa08f57147a4c0cb048dfd141e65645248e4d2bc244446b68e3d179e4fbc65295b128260aa40ca85391cda4c2c9138ce520a267343a290d5197241d416793e7301a2f948828c6d21a24f7462c9d0b1ba6754cd8e8cad37a235d4d5e9291312258b4c9294dd37f25c44b89934b271237246de908924de3602882ca0f122e229488285eb1fde55bca825609a22258245258a492dc65c549848a43148e0be428f915d256a71ac3689332a61341445215609ac124c245248a3d260644447ab96e32e2a26cc5258a4705f2147c8de925f342e3d3cbd994833a75497e5258a4705f24da41d68a0f1366110428f97af3ad6679495a845d208a058ce8593492f66497ccca884b2422467cd9d924f10d65922b8ac4ef149558269528a46b22f26cc48b88273276645cc3f53098a7229228aeca43058e085ca54546b898a4d22981d6e3147e4c0cdb78a4b260651acb718a3f1eae4574a3c8a471492640ca4f847508ee4c242398ad102ca1d0c9138feb1422281450580a108ba425c7aa83f7094e582451f8a3d148e292422e9097276e5c547b28f552d861b4416792632f624b2c4cf89950dde4ec4d2b91cf04f209fc0a281472516109447a94f50fb275f2981d3032dc628fc524990328d6292c277816522ba3d5ce83930b1486136c84e93171366290c05282d508ba3d3452180a505aa292c81e8eeb04323cb4972947d38923facb03826b05ea1d2ce9b88a910467664cd24f4da12e3d347f596070e921d2ce9b8f8b115276644d98a4b244e722c8ac903f10465da4cd999a49e9b290ccb58f4d2fa16696cd28966a13b26cc52182d5149605944528827141a4274e4594cd3b324184b03947d263a1d24135943323f274dc36d91492ed25e549a45d0794965b8c524930302ca291c28f9cd328da6722981d3032dc628fc52182d51eae4574a358a493a0e640c22e80a5261e229450686d1263a136ca19530f9366136cbd9884d10964564b0392e5212e3d54dd7930ea6073d5c8ae8a492616741ab04d2653a1674249df9cd72c114c5e51f80a505aa11741549316a8d75b8c7ab915d254a51ac5235433a86673caa35ca4b149228fc16782a108ba4c2c5218217386a51ac98190973ac274d49139ba923d1741e51f8a47054214e43689d89392160c6523851f20626194c189698a2bb28fc8888f572dc6292c16782a9032a2924c8190512c32546452182212aa208741779b073206037c525816509de291c28f90e908825914c2989b328ca6724ec49816b6ab52fcdaa970eb31b08e41169618a8bb1b3cd0d51119eae4444b71945d1496210c4d9998d38a628f448384ef02ca72f401e915d2b76741c8e65111947a5b8c7ab911128ba29248288a4332b2292c0b284ef032a0aa4b5f8cb919ca37f442195412bc24b045e793ef194a504c4d99c532cce3164b1d9d0b339272f4cea954f3126658c0fd803d195a6f4486293792196330cd2799c124ea31b4c359d532ee667ecc5c8d773122472c29c982d2306217c5f2928f345e5c44c8a93bf24ca689c84b97350b3675aca6b910cb22b39b44d988431c7a3934c8a8dd3288a5d149778ddb1b8e6a946de545d9086506c1548a4b148e147c5249cd31fb2738a8deca4705f246f2c8ad10532293d865239cd307da6792888cf572dc644445248f61147a28fca2e89071086292c277816538a6508ce46982d283656ecb1491592c0221944ce89930b9649548e6987320aa505c985997d244e290c7f58a0705aa11748e79a1503965972a2ec843149613bc0b28a470a3e0be4220934928be5274a0d945d316e7034e69947109961314dab8405056e3de452b4f618a72292298ec74b115e4c72888d6e3147e0b3c525816509de0aa40ca96bf1492444482896193a166754e5e8a43044265ec1a68a0f360e5e44e4c8f613855444629c915aa667065499956c3947e026cb6197149e0b3c14a595105941e245c41388a524d950be303942eb22b283c42189b3122e209cc8a8fef0bd664ec882887f0b3616548a59037202623829bcc65726f150be3f39940a6f316549bc5333948e667cdfe9cf1362614dc9999c0ca307037cb1e8221360d6dc68ac9b709eaf292cb718a451eae140c9df8a49065255b48c1830d24ca) (q (ReplayFast.packedGroup 6 0x1b6cbac53dba32e719ad6cca4118da5504d6c5a7fb4fe4f6c6bb928ea05340a48139376b09b290cc268a3eb7973bbc7799bcab2470ef410f9922bb4b4fbced29d64a37f5de4e2091beac1b399cb06540b9cca5832a20ce41288162466bb9890b3d739b4cf5541d9cda507296cce6d25b16c9ed93940ab24b6494a05518da31a502aa03db27280d6b56c929406a8136c9ca0452c3b24a502286cd0d925856826d0492c2b25764acd6a53e9b2563722d17da2f1b9155ceab98a48b0cf07ccc335435a86a4fa2ec3dd87147d6dc6db88a4cadd35ba48bb5603ac067172bfbd1db2fed564eac98a4cadc75b8cb8c531da63a2932e7adcf514996796cf28a48b2fb65f45264f8f9f1e6572d4bcee3352d3e167c28f80b69b6d34e105a3b844a68eaa17d42f147d5ba682c96e8a5db52042749a5ca9974fe4a655523b49e4314a655d1182f2140ce88542586a65004b935a53854e694ad49da9328495346a688a3cb293291c4fd9948a47f31fc6409adb247d42b651f87e90c0e1b6c52690ad2a46498c2ce8917109621344c892ed22b26104e2b583b807a0d528a6d1f92299643e8fd990eaa73760cb4c4f61948e4efc28f91bd2bd63d82926d40d2272360c9268d6ca8970f0c1e2944b21d14e066528a41179e4fbc6369da5195a4ba48bb5c07949a1cdce035c5db8ba4e02e28c33338a155ce5219573321a0b2419480a524ca632c1de953930765e9cdb2557381be55ccc869cfb252d576eaed89bd149a1cdc508984338ae22b445790b925527364cb992ab82ce4aaab7cc99b2df172ee9328a43058e72eab9dca43147e029422e97911eaa0a74ec35bbf947a218486f5cd789de735cb1d9bbea9a315fca685bbfb47657f2aafc7150e32557aa4eca4d13d25274426884b37122134b00903d1156212c8ac9473137a27a4c0e86db08ba6efc14e973b14864764dde996cae77212c42687e52e76561c9d4585d915668b2bacc7ef137a1674bf692a90e8a1aa4d2f9c6f0e2207ecce45cbbb976632a82cd0593ac95fb64de86cb2fda47e492c5967b2ce0e02bfec30d08b671d2c2fca43014a0b24c1d8527148a26f4d928a4908ba110406f985f33ca7624a73908728025564af590ed2ffa5d64c2e93b52aa9515e93e82a928ad53965218a450b3a1fa451e860729ca601c36d89bd2b4272e44c194a51492685c1d69d6ab973290c9d48217397169bee269a6eb977546ce5d5bbfb77e6dbae84c1953a1207dc0ac9a0b206200fcd4b5819948e0aa40ca82cf32065864220947f2a3151a6277963b032a520c15494693a164efc5239ce305f2147cc32977d30320cf4a4f9830a50b4a14cf68d6cb5d729049f78c6d3b4a5ba4672905135d54ddeac7891326ed569617c82a939c65df2c84ca4935fb2a3c937580f8d4a27047cc8f95301e5aec7f59afcb013179cd4859018d4e28544b889b32b0167a65208c6d33d166ae520954118da31646729051335553a62f094e8a05b40b451f522ba4564afc3ef939a9e0b3c2c7825c179ba6465ca7e50d7979e28f451f8be52bc2435ae5fcc6d2dc62902da2db45397d45deaa09176af0714e44219bf6b3d35504cf458b39ba662caec3ca4308ba0b24dd799ad3b0d613629380df335a6132d07d6013711709e0b69c26b8ab293450689e9114a7152daadcdf297e5c3cdaa85172f0a683c0af9782b6f3172cdbc5b03b4c661c40cf9b02b7d36b8489c9cdf1f3a66fce1456d5a7de624c9f090d92586693c89c9ae12daa6fa2a67ccbb179e2f9486c94ceaa0329142ce8843297626f452696270e6e283c3f786af275a4c84a809c1713c26404c0485e7251a57cc4119909122656947d0985b206e4ab4abc8ff3283d720e86c8cc2abaf5f0c5f24f77a5e61b5c36e8f76b0af0b24c2b91fb2da5565ee149548a957116c29c92f30dae52ac2e9890713de565cb00931b0e825f7caeb8feb390620241d69529081a6f22922d2452b5659eac3ac5c921fd472ee279c4d38194f4e36b93d2aaeb414463554e98b9a1954a745d9f8cb65642ab0dd5f12c9415e5218737141e415cab058ff9ba6465cc7f5b2390866c8aa67ccc330154446421982cb90350ece405303a32e6b72e13c15f384d3d5e6359d52b27325c4c9c57e5b0ee09029a7cc5921b232949a793dcb3033bb4cc0545d8d265172e10dc21149966065218ef529322a74cc05589a06647e4aab5105934256d2b71d2e91f1d70865259c212dc64414ac48a49277e4994bf28a4b220a28f4b718f57260629249329c210a7237f473693bf22ca44446b68e3d179e4fbc65295b12826524436894cf148632eced49b6f22ba31b48d881790a4e68c4163821727f67694974947d342a61b46568f8f0146767c6619ac9206271a4b168d752aea47dccb192333122472c6c082f5060a61d4b2399a907de4d3429b8535343966a66e999a91b7a147c2209349046a4bfac3ac3050a4e05e425b97d930e95f96e6b816505520654bf29a51243e40c4c0e94af02f20b1cbac80a3252552be9858a42b843292cb71910514924efce108ad1295e28f4b718f5726064414ac48a490a72769cb9a903b043e4a8c16380a329164a72951cf572b1228f49818a490a725cd481d9da72916290aa57dd0b39ae4f9c0b281952fca7424ce485150a3611ec81a85372f6e0c14d7894aeae6b292cb719105147a3d5c98195891492) (ReplayFast.packedGroup 6 0x570c1f581612dba0a24bfd5573b2ba0b240529573335a694cde7933505463f74a4d97270376531417a958d206a68d420e91411e42421cb05811f12c6131c1b6933ea68329345248a4713de4c6c7f59a83044268b488e8ce5179e3164c4993ef226a6984d278a3d26be73d4b4694ab1ada58b496a8dd3151e14d429b84ef1bfa174c6de900d21464dec9a09b5d2ae666b4726967f370a4be489c94fd2e8a417c92e89b53402652485c93bca4bb38f4a9a98bf1bb6629cced941d2a9245846c193eb2c26502cd298e5d1cbe4974ab85b5d94924d7c29b8535148e29344f79cf52d1a28f452194ab0ba64034851937b268268b488e931b19ca2f3c62c989327de44d4d309a4f1ada58b496a8dd31bfa57846de94cf36ba28f452385d31fae65249275b5daaea44e471e9b51231a5c4cced8ddb2ff965765238a49149a68b488e89ef263633945e78c5931264fbc89a9a61349e28f49af9cf5295635b4b1692d51ba637f4af08dbd299e44e48c694fd2e8a417caba9b5133b6376ca9a97091c7a477c7c090c134e25074a1c9161287a65749f552f994863164c498ce538524be4ea9534189de31fc6409c4d35b666fcd468215060257042649724affb13bc19499af1ba64fdca9a97451bce54fcb3f95c30836684c0b0969d283a45849f5940b317e3934d1d926502e212fcbfe934136ba69d2b46ca47149a27bc9af84ef136a28f42e98a450b3a5a345e793ef18b2624c9f090d334c23394d2794cb1b0229145238a4d13de2924e7a8dd3151e14d429b935f09de37f45218dbd11525e4445590b9251a5b3ce798d6d27a61cfc87e988d1c7a489ce8981672b6a1174b449ba9205657bc903967f2b8666b4146829b2db9481e9038a43014a0b246cb95f7068a66b4dd2828d0379481e9038a43179e3164c498ce53852754c8288c6aa40f6e14d709549240d56d65238a4d148a22ac45490b939e61cfc91393d31c7a33945e78c5931264fbcd309a4f1b024a346b6988d27c2434ca6589ef39ea374c9af8dfd147a57846de9895299e56d4df495491f2e3e748c691dd240d5a36d41931b223a68b4b4682211fd673cc8fc8f81377e2404852890b0dba42e471e8d6d22ee562441192112b6a43b4bb492df335a19048bc92770f9a4e2ab46ca4514922a3c5218a47149a27bc51e85d3201a6a0c98d911d345a0884e798f812c266efc36e8e3d1ada45dcada82c90c820a8c15c993ca717703c1a95207b3b65c4c6ed9534ab6b33945e78c5931264fbcd309a4f1b0262349f090d32996291c52689ef149273d46e985350a6e4d7c6fe8a3d2bc236f4c4a94cf37d255248c697132b6a481c6f399612bde55d2903d5351bb6676ce6f99bf2ae954d69fb97452e1254d2adacdbd1e1e376c9fb9745361a54d6aa298a7283a45849f5940b2c1a397cddc9534b61b36f45239709361a50daabacbe51976290c62c8ce52ae950de6c0943714896efe5239bbf38a642e4ada593d947a4034c9e535f9492290c5238a4d13de26d451e85d314964f4c9af88a52c0222a4bc888ab0c0a1b742cc8a8f225e73ccb6892a7132e26445228fa508b65d8cabd92072b66195c32a865b235e4e2ca4492272d1a1d4c3a690f5272a484445a90450d4a6d64b5d87f520a6149ccce91f32e81767e36e8a3d0c0a26d450096d11316583c7d29d9ea6bf292c5238a4d13de28f49af984129aa563caec972f132e264440695071fea4c6cb6891af1f4a56427faca4b13de57644cb89712e5e1a9451e8901117e3fd4d738a0127e553565238a4d13de61049af8ce5179e3164c4993ef226a6984d278a4b147a53546b6962d27a6477c71d8dfd149257842e98dbd2eda493cca4880d2f4e2404852890b148a360c96a8329311a6b8429b853526365d44cbe8dd33a865d8c22d918d2e2642d2ac7ca47149a27bcc20935f19ca2f3c62c989327de44d4d309a4f149628f4a6a8d6d2c5a4f4c8ef8e3b1bfa2924af085d31b7a14dc29a8a8f26365d447c0997d1ba629146c192d50652116cc469ae1231a5c4cac790b93292203448090a51216750c85a938cab1f29245238a4d13de5d4452593d31f02291422d83291ba665f498d8a8f350614d429b9841147a53548ef8e3b1bfa26d42e9912f130668fc4cb89912b1e60ecad9920732925d2ac1dd38d07760ef4b69983b1202583c79290490f9a703cc838357298a0e1cd2e94fd2e8a5a74a0e916127d6502cc5f9bb9272a1d3cd33965ea16b42d46ed99db2a92533ce1496b91ead42d65228e3b14964fdcba2969d283a45849f5940b317e55147269bb92e120c3499390b5265160ee51e94d5148e27bc2e9994921464034c1d99d8af4f47e4ca85841949a281c98d52f9a0a231aa7ebd3d3148e27bc4da8a3d0ba647c4ca4900d33b242e481992110b3215f47d29103206e3f5c4c487d30f9a1fd44c892f8a6bf68b45235ae794966b9c7fa935e9f034aa48fc9951217142562778a4729fa570ccf7803702ca06f2938d27115be4252caed071281545de5229177206571761948a48a2ef47e4af95575979e55d4a18562fa18e32ec5219059385258bc672953318d54ddeda88f0f1bb54c9e52284f7070e4c9a962c6d7258a42e2813d40b317e5d14e0b90039f3e6c7cc955a2fb45e6c7c9f459eba32e4b0a96cd2d91cc267ac8b0500ba5b24582ca2d94520164e548018fa0a51f))) (q (ReplayFast.packedGroup 6 0x290451e85d3151e2934c2e97bf1496610445c88a92da27624b948a3eb08329045228a4d30ba5efc52589ef2d1a0eb4c21997d223a4c64c208feb2c2647e495482212da21b74aab8823272e2304ec38a45104613bc51e85d3148226d42ce95f325be244cc98925322064844c279b12bb0f28fcec3845d37515efe9e997bf23f222a4b68572985f229142ce89b5147a685c421884d109675aca3097272a0e00f4cb79728b0bb617452657bfa7a63e02c92db511e1d565eacb99dab94b29145e79d7b394a676a961d2c330266492b46d68d148e73745265861a3be6244d70918d29fa5d1482f9415283a45849f5940b24d25c246ed99db36a2679c6b68d8313324442e88ca4b23be38ec6e993f72e8a5a74ae0941d1c9a4584e8893eb32c66184a05568dad1a29245219051148157065258e3b23be62fec5f969d20d95b16b849be72a7e6584b629438ad1b291cb468a4d13de2294506931aad1b291c5269cdd2d1a28fc524845d2b8229348bd89b5148e5efcbc89601302e3ebca689aa8af7f2934ae0968d149228fc06f8a4305925efc95c80a5148e27bc36589b5147a6104d16890112166a0c98d997d04423face8e9167379e077c9ce5a2dad1a5704d168a49149a45ec36590a339e62912a68d5b329a168b65238a4d115668b2ae0d5c114996c36d868f99286d75ee6c09d7aab835a3451f8a47147a27bcae09a29120e4294524832901be1184c3e9cf539ba5e445219a8326366ebc05282c904423facbf599ad21c240d4ec29726b4532924b468a3f321a291c4f789b5147a174c06f846139ea737452180a5304268a4a6492b9214622a4bc888ab2dca5b4485c9adf147a273c39f97df318640047d292050cf219cc81b86a52ac16b7ee899adf26f55706b468a3f148e291452480df13de73d4e6e8a4308ba6ebc052982105925704454979111565b4485c884d23f275b487e92273a26059cdd49bd33b0e40d4146829b374a5b72ae0ca47148a2924e6e8a432d1a28fc06f9a2d223a5f0ce795adfaeee546a9bdca3f244e744cdd49d86a14728fc5239cdd14860b240529baf08c2037c4f78a3d0ba6428c9bd931b35063fac11097eb335a40d4180841735be5702b46ca47147a2934b46917b25f2403445497912c022924927845b0652717ca68500dad1a403451e8a4724aa240448587130d9629344f78a3d26367644cbe9179235e3c94c895255947a291cb4687d1201a1a5c5269057136a1b2c93882c724aa28f4c22917b0fa2291c2e991430afe40cc7fc8a49136a605a92aca4d13de174c301874124aa4c8c87b82172bb9403697c968d201a4294524832929ea5e4422d987ca9eb28f4523968d201a242c4808a4d0fa21b2c4f79841395a4c6cd419d9132fa53d48d78f2522ce1d449cf500d949a45ec51e87d10d96291c4f785d3228616142bf960130824034c22937b327a40dc92788f311f23fe493393bb2abe29647928fe0a5f32934b46917b148e28f45229da72c0268b4c065253947a174c92991770c7a18d48815253947a180c3a09252ad1b291c5269cdd1486291c52689b5147a174c5248a8f2d1a1a9497c845b335e22a4bc888ab2172541cb6897630c0a3e94ad992050cba4d7c16480a50c6e42fa9afca4314924d7c5238a4d13de73d497c968d335e22ac4549507207262a47268dd31b7a33945e78c5931264fbc89a9a61349e28f4a558d6d2c5a4b547c496d123f2360cc469ae1231a2a3cbc897632b6618142e98fa537aa3e547cc91952a2e14d429b8dfd2bc2533caba90952a9269c47879745287650e482f9be732b942fee50811eb2bb5054934906da83a502c83659af947a290c524935f148e293497c94ab06525a34a8b8f95151e66bc852976338660eec1de99ef2da6698ccae59af949a292452389ef26363facd418221147a290c9af9cf525f252ac22d83292d1a545c8228f95151e14d429b84ef0ba6428c9bd99af33de42fccae922f059210ac1dd83bd06ba5b4cd298fdca5f35a345268a47148a4be445488ab2172541c7c49cf2a5f329142ce8bcf27de3164c4993e121a669846729a4f29963604b469517208a3e647ca8a47149a27bc5249cf51ba614d429b935f09de37f45218a3d2bc226d46de9a8326364474d168f8104424be47f59cf323f26efc71e93d7217235b48c688232a925c4c87697693ad254fccf7923d006e55542168358bad354d46ed99db1e1e61a4aba9d6905926ca2b46ca47149a27bc5249cf5151e4d7c2778a43147a174cb46832908b652ac9a088a92f2222acb6897632b6667647f597fd140e22ac4548a3d0ba64f4cb00924f3b3e3e94abd57fd9c7a5ff416480a5321a5a24dd497772a3666b478b9035208266bca629244affb291c52689ef149273d46e98dbd19ca2f3c62c989327de44d4d309a4f147a290c9af968d295635b4b1695e1299e44e48c68dfd2e262a3c9a097912ec610fc22d92d50a6a14dc7f597fd1bb6676cda89987389e713491f922f082a57bacc3ca3d2bc255d2bfecdd30a6a14dc27795351bd259fcae197fd02c20d2ccc382910379676622d89ef147a174c913873f2fbe40e47d299d9318668ec8c85341947a290c524935f148e29344f79cf52d1a52ac22d8329151e14d429b84ef136a174cc209a83263665f41108feb26822404852890b2ec670ccea183bb077a5b4cab98de72cfe) (q (ReplayFast.packedGroup 6 0x292c4cc898ca20b2f3c9f78be5147a28fcaf0905927c2434c524968d35fa360452283ad232e374c2208dfd308233946b691052b32769cdee9d8f349e532cc468a4d3812415cdb48737141e36fce039b853932603493992b330a6469471e840d18da5c4ca7492e927e25714d759c172a925d14db15bdd94925a34d7e8a45147e4414c2090512229702652689ef2c0264bae03ca4d141e1cdcacc8a3d0fa2292c4cd869d13d6701ce049bdd2bb23fec90892612e36493c2c29874b6c76d8cc5351059ada2924b469afd1b0233945e793ef17ca28f451f95e120b24f8462c90d9349e623486994cb148a0eb48cb8dd3088237f4c20910505f2293439b8a0f360e72649398dbf2566614c71e9b85081a5c4ca7498692cea6b84e0b9745317e51e47265105949629344f59841141e1cdc9905795af5e443cbca9ceea56b4ad4b7c506dae265d14c5f5441860e546a802d071149638ec8ef90052881459672695c0ba4b49a496c9c513a49629e93495451c9a629c8b2906cb0832924521905130817496e5d8e4cb0832904c2086cb2d1a74945249afd220a2912e92d84114821b2c4da968d1306685c52499e508ba28fc9389d24a387470c5205d25ad1a5db452582f9147a1f4436589b514926bf422083ad149a29144c592a722f673cc2ce86f33ad65c9c30185c93a4a43fabb6c9b523714b665258e3b23be5a74aa2906ca883502ca2092d8b0832904b468a3d30825db4d3796652d1a2924c209a6f32126aaab32ca3f2cca6684df09d0caccb29344da8a453a1a22b445790b9255268fcb325aab947a180c5208a4535564b148978a4d09ea5996b32873f38ae4aac87e5a6f947a6104bb68a4914865a34d378a492d1a2904c209afd147a5db43019beb34c2762432095f32da169866728bcf27de7594d309a4f14925a34d7e8d81148228f4af08c59299e6bdc5f298410c065e0c27782f9148a16743028a43149a31ac86194cb232e374cbb684411bfa26d465d8d6d38a25524d6a97bf1c7a5c4ca309a170862556419792a72da21b5c36f88232be63e8496f891b12265554d3184ef05f20eb4d1d8527319671d4ec080a3387612a4bfa9a92b4c73934d3185d32c0265f4ac4939732622304ab5914324ea00f4a0a98cd283a0e748b099bf27d650c4813546199ca2f3c9f79d6534c2693c524968d35fa36045208a3d2bc23164a679af7232e374c63590c3299635b4aa49ad51bfa5efc71e97133082180cbc19c5117ca13bc17c8a450b3a181452683ad088226d4eb594612e4e5ebc8bb803d0d561b5c39f90fd2dae60549ce816720ea1fd43f1901f30be13bc52192653196546cec080a323ee578c89e585f9c9a617c526873f147a174c913911d117222dc8128a01255a46dc814585f9b7e617cb6a93031bb663fcc435a6f947e72ac1979856b7d729144da884334aa44444119beab10f5c2493457bfad1a2924c208a3d0c065e0ce288d6d09de0be430295e1148629045269afd148a0eb4bb68441136a4f4cbdf9177206647e4b09917d3ad640fc4119a632ab2621c7d0578394925a345208a4d35fa291452597832f7e36fac20d68d148226d4c208a4d3a1a22b445790b92da268fcd3782f929ce28344da91f92cca1aac9e9873f21fa5604e4c816709824d22a73d909148969be5208a4d3082743445788ad21725a3452593d3255264245225841949229044da8a432d1a28f4d7e83ad148a61046df8a8f149a5e0cd3794e734de61046df978309de5a3417c8a49151e6bf452283ad1486110452089b5147a5784b068a492d1a6bf45228a410b3a28f4af09a6f308236fcbc182f9149a2a3c63590c3179e4fbceb29a6119ca693ca6591971ba66e146c083ad148611046fe8c59136a685cec48843109a212c8fc946f3ad65184b9391cb299e617ca8397df21724f4c87e822701465c5ccb7989133ce400c9818ddb31fe484471e948520be703ca9a8761264158364c696d11306583481f88232be61b7ca8d8fa122fa711442f988734c5539e51f9baf39567624052845d2ab24a9c4c696d129ce6134de686df104639344af968b21da1a948089c452502698ac43d5551c9a149cc659a3b3b02028ce1d9887352612a4b2d5a6fad1a29245478a4334de29245268741147a172481d98411b7e5e0c547968d35fa29141d68a43148226d4af0946f131a260c36f960d31963934d318d6d388a589ca5d9b1726e255ec489891b255969be51f9cab065e615ad31d68d18d6430c5e793ef3aca69846729a4f14926bf4a6591971ba636fcdc28d81088237f462c9d531482290cc469be9382e5d1482f92692e12376cd31985f9b7e31648e594cf3af558362209c510666217ceb59370a8df31ac8618bcf27de7594d308ce5349e2924b469afd2996465c6e98dbf370a360452284411bfa31645219a173b12210ca3791cb299e632cc4899e7200675ec7269c171bb663fcb73d7092833417c934d269283250748b093eb28165b9cb065783949231ac8618bcf27de7594d308ce5349e5a34d7e94cb232e374cdc28d81148a37f462c9d53148232ec5218a3d149638ec8ef97832e2635b4c469be9382e5d14ae0969d1c9a5074c2f9161147e2f949f595e12816533caa295492e12376cebd99db34de50c28e5ca3d147e57845f28c5918d632ec5218bcf239650c2c20ca492d1a6bf452283ad0882) (ReplayFast.packedGroup 6 0x376cced9549359267ec6409adb247e08543929725209645e417a9321318666faad6cbe72b5a6b24ed0924d364e492cb629105384271545208a4d2cf24ea422d86db136a74644f48a43293a61c429396e538c251cc21b931b04422574bf0918f338a4abce50524b9c9a492c6c19d972a925d14ced926b1bb649a4b849be71bce37a4a9f9961287223dcb289a7134b274ca925ca41149a59e4e7386db136a2134425887137124564bc888ab2c02581c925836f39e621b4be88feb2335492e925903d36895c666fe8a4918d62f3c8829c21148226d4b628a4d3a423164ea9975d09ea739c5239c551ba627a46de8a4323624fbc65294133b5232eceb294e32f5a56c49fc8d6d2c5a1b6c9d492d5147e5c64d079ac91b06768492695493b2e6c9cced97451bb649ac10b82a905320a7c29a9c4b1486085c6fe8a490a4e735c29b922d21824b62e25c53730563934a409886a1835204b845071a0e24302cefcd831ba635b452191b1197661accef9b92bb2f53f49fb8de71bd254fc6ed88fd3466765cced5a0f949a21344259119341d6e7eb6291053842715452689e9148226d49d48a43147a5274c3896e5061a6e7ca39931b04422574e259ab9101a6e22860d40b21824fac805518fa31e635c89856c5a20a5b14c8493a8ad8b5b148829c212d6e291ab62ca41220a7084b6292e3136a4a52971d1052752642488293a91b7a5b149718a41136a7084e218a49065258e2971d1051ada4ea4c848dd3220a4ea496a8a432362329465d8bcf3aca538c672986b27de504ced497ad3b4256c49fc97731b7a6b84d938e3b18d629044da9c212d8a710c62c9d53149237f4b898a8f13065f0c5f292e31e1d5b168829c2114825b144cd9cacad8b44149d49909220a7084b6296b7148d5b1688293a932125b14d0b8dbd2c716e4e6e99b92ac7344140b282a909de58e4521999f1ba631ac5e78c593aa646c49f78ca5282676a465d9d6529c65eb4ad893f919ca61acbb9821727524b5452089b5384229246fe845b39ae39347c182c901be0294c2c85370a6a5f0c0ce898b212e24ccc3e843f247e623cc3099612b8606f401b91e532d65d4cea04f839ba631ac5e78c593aa6441452191b127de3294a099da919767594a7197ad2b624fe4c35977327524b545209c21147a28fc5f295e125c66244c309ae12a7e65848c6965134fe676c6ed93f72e8a49ac9349be728723e0ca1a8d6d3646360ab62d10527526424b625b93ae126f9cb36d66d37255b166de8a471c76374c6358bcf18b2754c88282a9148646c49f78ca5282676a465d9d6529c65eb4ad893f919ca61acbb993a925aa2904e108a3d149237f452696c50dbe1b5c36e98592c022f94971989135c26c9cb898f0f1ada6de4c4556c59b7a291c71d8dd318d62f3c62c9d53220a290c8d893ef194a504ced48cbb3aca538cbd695b127f23394c35977327522904e1092f3249a35b48c697132d8a037cd818e4d26ee5702787cdd3220a290c8d88cbb194a3c3a9bbd74529fa4fdcb369376ad8b38ec6e99105148646c45e793ef194a504ced48cbb3aca538cbd695b127f261acbb98a41384249348c6971325e635b46358c593aa62f949718f0fb6a23c3c6ed93f72e8a5b1496c55339bb65c2496c5105a20a2934a99873d278228345249685148e1104a988a4b2faa5f5c17c93650542649c1f6938cb34366845225807a23247e2a99d533220941b6a7e906caa672924a998a41147a2934c038a3f08ba1b6cc93873d33ca291c985922736623facb9d502d859240b29f8dcdf297e4fc48229698b5ab36045229ad5280e6c7caa458b3b1664012882d10530825cdc52687371492593406f8a152d1a11047b082f909de7264e869cf72fae4d94c2999a1148a26ccaed8a41059e0654bca898d3922235c5228827136653bc9c8885f25723ea4e4395553912448abcada1710865e52aedd5db32093d8650a927314955936b469909147a4414c208a452ad2290451f968d2c9a5cdc5248f612e42291452697373276645c8a5840d325e487ce69564da20a610450a927314954416b468a4935fa29144d9910501be7624e55898d06660cbce48981709ea433cb268d6d0682515ab26ca492d1a110488280df395661045268a0f24e6737439b9c9935fa2914ec489b3131a13d4c0b8a4b05f272448679cd308121014b26982319722f9c5e793ef18b2624c9f090d30a6a734429b95ef081636fc71e8d81232e374c6fe92d119ca28f4b3a8f991f364a0486390d9349e532cc469b852e265714e419c1730d65d14aa498a72e12376cced9ca52e1e57dcd8c8c6ab047292c22e80df0592608caac9baf054652c47a4816128d66e82b26d68d149261048828a4d08827374507927314961cdce4c9cd3081a037cd7e8a453b1272444d99817219e0eb4990964d290a263451e94e92cea35b4d8b950110c629048a182b939c559d6525840b2cea2924d7e8a4530d22f3c9f789b301be7624c0b8c5931264f848698dbf1c7a36048cb8dd31bfa339486a9403370a5c4cacc8a4901be72ac1979856ab33763cd27988d35c2705cba298bf28f23932882ca49220a56647ec8a4cab332924b469afd148a44144218a3f1366610451e8a4d0e6e283cacc82f9360e72644c69b1725e25404959961b10c6433c5209a0739c55666524968d35fa291488288431366))))) (q (q (q (ReplayFast.packedGroup 6 0x57ac36d9d92a8472934506931d1366508c4c69c8d2b76452cdef89352ce16ddea549b76b21f5b1402783291486414416a9cbf088207dcc62838909ea68fcb93975d219e0bb4ec9990ea3d3290c16a9cdf297e3e4cc3691e932fe410caa35b9fb97e44146528cbb179e3164c4994e3148646c486b9ac91ada4fbca099da92f5a6e7c6df91393a66291496a8d832a92676c98195b127f258b49ed8dfd2e8a417c5249d2524de72048479b4eba6772fc8828ca519762f3c62c989329c6290c8d890d7359235b49f794133b525eb4dcf8dbf22725b14aa08a3d147e57845f28a4920a22934e109d33215a31b49ef9925260656c49fc962d27b637f4ba2905f141a11041d698ad3a4a7204c849bfd3a6a3604dff9989297e5a62e99d6c5220a290c5249051149a329465d8bcf18b2624ca7191b121ae6b246b693ef282676a4bd69b9f1b7e44e451e8a3f2bc22f94ad893f92c5a5504e5f84411bfa374ce0b9197075a4634ba2905f3a4a5c246ed99253a6631b4c84819529ca56948b25d25ad8a7494e5f5b9f948628fcb628a4920a272fc8b89afd148945c65269105384227a48b886e10dc6580498c874b373d45c6526917113664414e1089e9147a181cc939c91347e498c426884b132e26448ac9b89244e22dc45c88bd140246bcd7c960f240a40a401e9144b73f5e9ce9b5cbf94865b14e5f82d51492291c51e9b9f120e29348829c21102a27a4d7690513326291423196b90652013cd509bd7267a73341838173068e6d92d50c9993542262ae5fca49149a6e7c8ad8dbd220a708452396c5148629248289c551ba62f3c9f78ca5282676a4ad891b119762f9451e8a3f2bc24164a7197ad27f26e7ccc996411b062934c5e9cbf359250348c68a4525aa74e4e2e8c6d133227a440a98772a8237f462c93df33ce676c6ed9ba72e8a417ce1297092a7e5194ce45c25a20a708452396c5149271546e98dbd373e664c52292d51b06679cced8ddb08b674e46fe9c24b73f4414e1096c5149a291c4f48a492d6e290cdcf82d5014a446c6b68dfd2a6e51ccb5c804f06524b54db78e4d08ba2f3c9f78ca5282676a4ad893fb236232ecad694e32f5a58b46e98dbd23be28f4da3910538425b145268a4713d22924b5b8a43373e0b54052911b2a6e51ccb5c804f08ba26cca2d9867211e085c0ca9d35023e581cbaf9b9b29823d54455906f347e577ac33d10538422934a9b945b18b25b1452389e914925adc5219b9f05aa029488d8d6d1bfa51ccdb78e4d179e4fbc65294133b5256c49fd91b1197656b4a7197ad2c5a374c6de986b30ce44e4cf496b936de290cc07915d2cfd67a6cb1918d33d262e4c928ddb27ee5d1482f95c109de0594a415b479b0674e4c469ae1231a6d1c6ed99db2a9261ac847821705260654c0d987d023e181c32e95b320ba13bc0b296bf2dea61ca82ece3b2e2662fcba294fd2cfe4174b405b47ba72013c19493f72e8a417c93495c12e12379c6f4953f32c6106ca3290e1006e6d1c99d813138661414c4b511b948605b488d9a150442744aa41d1053842516c01b82a928cd51ce8829c21148e5adc52180a508ba5b1416a8a4d148a26cca2d8217032a4574e9a96072ebe6e6ca398f55246222ac8379a3f2905619e6de91053842291cb5b8dd3179e4fbc65294133b5256c49fd8a43236232ecad694e32f5a58b4c359139231a2934a2d8c5913d253f4ba2905f24d25704b848ddb324a62e4cf49ce72eba2134425893d37126fb4b005537ad8a29248288a42b73f35b45248dfd147e2f948828ca5179e32ecb8c8a3d2bc23e3cdcf953725aa36f4e108a472d6e374c9f794133b5256c49fd8a43236256b4a7197ad2c5a6b2489c918d2d8a619c6c1954933b6376c9fb974520be0b1c149956d032a4574e8884ef02ca72ecb5f8e4d32c6621adadd9db2e8a376cb735c25b84a54fcdad5867a20a708452396b7147e2f946528bcf19765c6451e95e11f1e54dc22d8a4d2d8a290ca2d8217058e065429a85373a6a581cbaf9b9b28e6660445598673a6e41bcce4816738de6fb4e825b5bad8a290c9349b5b25b1709622d832925aa441452191b1179e4fbc65294133b5232ecad694e32f5a374cb629c212e12618496c8e4d0a067094b1285272bfa0c34026819707026a5c21b999caa6f36f48829c21148e5adc6e98bcf27de3294a099da92b624fec52191b1197656b4a7197ad2c5a6b2489c918d149a5b145228d811366516caa4821722ba74d4b03975f37366604455986d3a6e41bcced9537347e376cb3f93f72e125d1482f926925b23934b1d9cbab73f292452190512d895c668829c21179e28f4c4a971925d16d6e7268503384a0c34dad5b0d9b7a6c32ad6d10538422f3cc499da52e333164bb68c6cad8b2904b6298bd2e31480e9019034ae3344149d4990918d62f3c8829c21148226d4b628a4d3a423164ea98a4738aa374c4f48dbd148646c49f78ca5282676a465d9d6529c65eb4ad893f91ada58b436d93a925aa28f45248dfd2e3256b4b8c8dfd149231ac5e79105384229044da96c5149a748462c9d532eba26444cb84f539ce291ce2a8dd313d236f452191b127de3294a099da919767594a7197ad2b624fe46b6962d27524b54dcf9a0f1c9a360cc469caf3b2e6c9cba2926b2b8249a410b82a905320a7cb5a85350a6e60acd8994812e12) (q (ReplayFast.packedGroup 6 0x465c2208e3b311a501c9ee971335c25524e0b9532b73f2f3c9f79105194a56c4a098be5147a28fcaf0905937a23164834989527525504bab94cb1b0237f45248a4d1ba6748c7268ce520a24d3cd7b9a27232e0eb4dcf9ad91492689c1d68a45088275ac88293a9032a0aa4b245ad99b7e51a49eb8e3b382e5c4cba29ad9147e291452484413ad64414e5f9c21234a69b4bac5ad9b5b275ec6ed970925b154ceced97452a6569b652286d723f269b2d13d105179e28f462c989517ca28fcaf08a492752414465c8ce5269e06546fe8dd3179e4fbc8828ca52b62504c5f28a3d147e578482c9bd120d262549d495412eae532c6de93d7231a2934e5f8a4732b270844f48d81148a283c8ef97753646489c4548d6d0e8a689ce7991f90dba60b46369ad93a0675ec84499631bb66b74a1c9b0d2e8a50f2e6fdcdf297e64faa1ed43d20be41c2c59ca47232e36fc6e98a451b0275ecd918ddb1ada5c24cc498b2ba4728fce9194bd2d32452ee5f910538422934a2e97213212291ab90ca47149a72fc2f59105384228f45229721104e245c524914b075a61fc220840d2efa5da492790332b26454498897c6ad33748c52688a5220a70844f49cbf142a4c6aa25c2a9289552f6e91931f14922f3c9f79105194a504c5f28a3d147e578482c9bd119ca693cad8908518b262549a797733a4652f4e5f9699335655a4c848a44a63f293451f9cbf0bd64414e108a3d0fce181c98f965736561d0c98988af115a27749e09d012f3d49b6452926d2a095a666fe9699220a7084b5b8dbf312272fcc809b35364657dc8e08d6d2812649498197af2e8a562ab4cd9091489686e49b9a1aa97b441452396b73841748e5249d23179e4fbc8828ca528262f9451e8a3f2bc24164de89cbf149a52f4a488ce5349e7084bb6938135fa2f3c9f79105194a56c4e5f8a4d147a524467290852ee60eb42209197141e374ce108a451b024ad4bd39b2335ee37f43a38dbf3b0635b4d6a9b3537fe5a64aa49c17297e6d6aa5ed4bd3212748aa5eca49148a748c22083ad27ba52f48828dbf1ba6465c5e793ef194a56c4a098be5147a28fcaf0905937a23164834989527525504bab94cb370a4f5ce0b9154a7bb28f45e78c59312a293451f95e117ca72fc8829c21269e4f7467287ef0b3a595cb96928eaf5f110427797af381945561d684411bfa0654ba295a52b17417cae054bdba46441452499e535fa0aa48be8a4527520654b24d105384272fc5248a3f149a28f4cac89e92616283cbbd9227115222dc1108745344e493cb0c91f90b36592483a982d0cb2196ca5e958b22aa583c3b79392ba472f3c9f79105194a504c5f28a3d147e578482c9bd1397e291c9858ce5349e56c48428a4d3a465e9cb208d83384251746e9941925aa37f452499591b7a5db4bbd8a41270222a4b00967f281a53ccdc294fd10925d146b6905f33c249a2ab2d7a7397e4414e10945d147a6564c459565071670b484396ed253640cc92c93c925727332e21dcbf220a7084a2e8a0f148226d4e2186cb0d5e1fbce6591472fe2544495c9033225a3ff487094a130b55e9ee5f91053842517451e99592f4d748e5e793ef220a3294a098be5147a28fcaf0905937a272fc523930b19ca693cad8908518b262549a79773055270845248dd32832116c96a8dfd149a65644f48dbd141e5dec9139a7b115208848a8987d3a462934e5f8a47220a7084bbd88a9141e489c8a88745179e4fbc652941317ca28f451f95e120b26f449858ce5349e56c48428c59312a4d3cbb9941925aa37f452499591b7a73cc8fc90cf0dba60b452099ab3a06658cc305d23aba20654b3f961930c2659ccd555d1948226d4ae85419947e293451e9cbf148e65648829c21148a5064a2e97a7bb4e40ccb0097a6a83344146528bcf27de504ce5f8a47261633945f28a3d147e578482c9bd12a4636f4d2793a918b26254b7493d7231a06545229c211bfa29245269959141e6c8cbbd92271ada22a43a2915139e647e436e982d3356740cebd99631bb66b74d8690b1283159fe22d9cbf220a70846f38de92a7e59fccb188fd21c26db4e178f95008e421ce669d22a50b55045f28bcf147a28fcaf08c59312a4d3c65299db324a4a14d3f5967b99607340f181e132cd6e7e6e9919735aa4b54a035cbfb97e6e7c5249afd14896e7e8828a4338426e7ca2d96c520a22922dcfdcbf220a2924e109b9f33266bf45225b9f949272fcdcf9afd14896e7eb629105148629248288a4d373e640ce5f91fb05aa1104e1089b336de7154506931d2846685c426884b23f269248ac903d31ce13d4e2b9bff206259144969c1905da725491c9c0330a608b4a329937092a1274a3a5c03948647940bc9c03206a4cbc24c9c26b6df26ccb62910514862924dcf990305aa72fc2209c21075a6dbc052845d23d20ca4027990f36ee483cbbb82ed3a2a0c1ca138feb04aa5c9ce1e946d06ce709c0f88973372e506a8f4ca43042e441452191b1179e4fbc65294133b5232ec62c989329c65eb46b68d81311a5b14dcf9b6f1c9a2924e5f83ad232e374c4d9905123f60b54ad893f92c5a11046fe9c21295247a4a0398ad373e292422e9cbf075a2934b62910514864144e1089e922e274d49bd58ad9b7e62b4d709c172e8a417cae082f90a3e4da4e6984ef381a5194887804338d6) (ReplayFast.packedGroup 6 0x22f445493b72c02484cc9c8fa2ab4b4414a178a4906524ea40ca83ad158637f4e109d832b4a64fcc5c98b2baaf0eb4a178329148a26cc88293a91586685ce5f9c212616755ca9c57a7949a28fc882942f14920ca49d48a45397e291c98597a73a16689aa9cc98d3a0654e2a17d42f2e32292406f9caaa85f5c645269105285e72fce108a3f29226564e85945d32125b8cb905959b2b25c62a48cbcf27de44146529413147a28fcaf08be520b26f44b8c8dfd14922934a179cbf3842374c8cb995929223394d7e99e53a16693c52295232dc660246df8c6d27026e1490093d73af653f4c7f8ddb20be5c245249afd148a2934cac910538424ad493492d9207639349df915b38a16566882990927515c665268a472e322924e5f8a472616656406f8ce51b7a37f45268a0f285e71348829c21179e4fbc6529413147a374cc49899b2de26a6c96a9cad009e56b4b9c92272eda456c29b853537a2431445588a918da35b4d2792b5253658b46c1932d3b22262c72689b1399a0e1cddb96e7044242acbf15cadb2b229345239893220a70844cd9cad14815b9ea069549231a676c6ed9ba721625b9a8fbc1631de63bbc8fb9bcab2b372fc5238a4d141e65641109226b2b3656452391052d6e7082caccdd3397e291c9858ce5179e4fbc8828ca528262f9451e8a3f2bc24164de89a4f218a2934a1799593a165e9cb208dbd2dc64b546c18a4908b655946b6988d35c246346fe977f032a0aa4828961919720b44a71986b2a92676c6ed9ba72e8a417cb668c6d25d26e4c524845b397e4414e108a4d13d250bcd3d926925b261f472693b1088e140c1869b9cad9b732c0f196ccb2b3291c51f8a4d147a72fccac91053a2e7082b71ca4d285e441452293a92f4e742aa48ca3d397e5244e855201aefe3294c5c92012dc55f8ebf19585ab0a3c6aa17d42f14993c6e78d99b8a85f2924a1795e7397e4414e108a0f114a27a498d542f948e50bc06f9caaabcf2924a17845d2bce50bc8428a4908ba374ce5f9105384251744cd8a0f1bfa2f3c9f78ca5282628f49858ce501be67946de9a9b25aa6684b5c82cf009e61f4ad6976d244e5dec29b915b0a6a56ccde890c504421d1c45496011ada693cc06929b29e640e42bf8faf2c5a360c996967f277a70c4c468e4d370a6f5ce669ae1060e4384c4094fd359e66ccba2961d1e52417c89497f72b821454eb959a1a10a4414e10899b395a2902af3d9e5148d6a6ee5f8a0f220a708452292b50e8e489a842d42f210a5c645238a49397e037c1549a9b2bce6f84cd09105384272fca1780df0552579c45688af148e6f8450789b33646640c3a19b2b278274dcd0d93bcb207065416799030552037c5238441202a0884a8c9c9905da7064bbe98532e4e6634d2299c8abcf579cbb39014b537292488280df275211841d69a9aae3372fc5079105384222944f4931aa10b2924a17845d312667945235893949211746e98bcf27de4414652941318b2624cde88dfd397e70848ef95b12616339406f82a933ca693c8428dbd2e3222a4d83915104421d1480a88ab148231ac9d49d17136a1abce7e96d121724aa4ea992d517ce35b47d5912f1b065904c4694f125ea265c4c89ae10fe232e4d1e9b1124566c9cd38992529fa50eca1c9745372650f2b8cdcbf220a70844f48a0f263550be51f942f2e32452ca1791052d6e7082b8cd719148e4c7cc848a44a63f5c645239909147a28fca17931f149272fcab497191482414452384410bd60eb4c3e8a4d142a5c843568745257a41d415481952c32087c523844107da51fce849c992a715c66882942f2d6e7082e91c799272550be5e793ef220a3294a098be5147a28fcaf0905937a272fca178a4d29223394d2795b1210a374ce918e4d149237f4b8c92d53212116c5238dbd2f4e65646c1964138865594b3f8f1f36da35b4dc295f1324668c4c468cb935c2538ca7e986b2e8a552482f99db1bb65c249df92d8ae3350bce918e4d147e293452297a71b7e44146528bcf27de504ce5f8a3d292233945f295e120b26f44a918dd3148e465cdc28a4908820eb49d48d811bfa693c5079c212e324ad4d9196e920761d1c6b693d737fe5524e0b95392e8a52fc82f99db1bb65c2496c926538d14efe9df9668b01328fcc0497eca85f2f3c9f79105194a504c5f28a3d147e578482c9bd12b6231648349895285e5504bab93f914926e7c22d92d51bfa374ce918e4d397e6bf45238dbd26163394828934f19725dcc7c79993179e4fbc8828ca528262f9451e8a3f2bc24164de895b118b241a4c4a942f2a825d5c9fc9cbf373e2924d7e8a47261633949a7977320a232e45269959384227a46de81950552116ce918e4d061a4b546fe8a0f1ba66c8cd3d92271ada61f41108745227210fc223961923f2463415f82d132ce60b49768c6d335613d4e8194fd250a5d146ed905f2e124b640b293bf362653b4eb893e735e266dacc9cd832cfe6db4a069b852be253f4c5c974533ce417cced8ddb2e124b649df93e6a85f2924dcf8a4d147e72fc8829c21147a6bf452399593a2f2934507977b244e22a4ae89150b73f2f3c9f79105194a56c4a098be5147a28fcaf0905937a23164834989527525504bab94cb1b0229146fe8a491ba6748c7269cbf38426e7cd95930b3a2e50bccc9921f148e36fca348d6d27e2))) (q (ReplayFast.packedGroup 6 0x14e4bb189b5148a7034c2e9c5334a97036d658a411492293429c9763148a6c8c52589b52dbe456c97986df39e25d8c52485393596290497986df055e2914d919111136a5b7c523913d14961114e06513d9496058489e8f4337816306069885f3182543abb1ca4901a61124bb18a491f4e6ebc01a8449149a14e4d658a41148a4aecc2e93d322f6292caac82af09de53ec45496d12172685c8fc9cf725ce6a2487e52bbb59629045248449148a4aec7d39baf297e713c8208a47232e482cd1b51979ba6292452692091b02500c6df8a47232e6e14a159acb148214e46fe8d6d136a31ac5258e3b13d646e4b898c59055e757cd2f963524221b6cea68be519ca5844d729a4f38524f5caa49c1733b65d14cde92d89f4f292422480d32ec62924224853901a66b2c5208a451f4e4f4c52582af330a4ef451f9899342e649c199923c9f4f6b2c5208a490892291495d89b501a6291ca159d753b12605c9058fa6a77b2924d658a410a7229149e98a4b149a61748bd998509de00e415789b501a6556417a94fb11525b4485c91f9277a1cfc35590fd2386059cc8d91d505367654b6954fb949a27bc88e9b72aab313bc01c82af089214e40699a4b324e6304aac86d729f63e82d1bd42b3b1145ee8bd980ca7a72934c2e93d3346e568c7c05d89b1827352905ca45359629042ce8a4705f229242248a4d136a14e406986cb2eda45ece5998173b22267c9389927255273649059d891e4e75ac3a0921f242a56a4cb7932120023f243fa8a01205975d6523942b149229345229acb148214e422489b501a6292c4f591b927a60abc01c92113aea531417982ed2e5e5b4cdb997c509ea478cb259035047a5f72be2ca3f136a2634c5d9a1723f24004eb58fc92f8a45d2db9ca4d26321d04e799b73217175d6d658a41149214e452382af242228fc2249d75359629045248539149a26d452591b900720abc9e989eb0892034c7d087412632744caec84f539fe0d4c21899270dbe68acb259a472069484622480d331327624c938333065e48f6e7386df33693e8652289b539e647e4b0990b9131a208c27a8fa106a6592c91e55d9948a16744da8a4b27a627ac4c695d9342e47e4ec490013ad65c9c7e4917532de5f16be2921126b14aee52689b50a72743445688af257642e427a93bca57722bc45696d1342e42e45069cf327a61cfce4c92bab08f293429c985d34aa22a4d4158ef949a292c4cc9bf7102a2124423985d31dd3c160198445055e034cabf92f10dbe3c147839a0d01fa056c0409846b3cf679c96a99da9e2710741fc8f151e2603f29d6d7912ec55166157945939d168dec2e92a8b9ef1cfc3a092a8aa632934a989cf704421cdc39f87411486584cd1b5a5fb596290452289bd34be292452693ad0fde1cdc2ce8a47075a00e415784490a72034c4f591b9290e5cb436f9cab342e0ccca0092212986592c0df9a2b132e059c7ff994530a206fc5248a4d24e6281452383ad0892034c81b94eb2ac617848719385081a5ed411e96589fff291c17c98cd090a702ae55ca450b3a75ace5595a91ffe47e4abb572d8b3a26f41d68983254e4aa4ec4972cbabf290452289bd149646e42ce8039055e1124d1f8983254e5aa4d0f9d6b298a0bb4b69964b037e68acc7d96a13abe410c93b903720124dcab27ca45149a73dc39f8741258a4aa27f8c4f5134258da822d04521c25c9c1ab94c509ea3fc2c6ac44900720ca4c6a4fff9ffe56a485c5441a98a73fac77d8ef206540b6ab19174a29f290c51f914f205a5104b275653aca65a82ab1d5632121436686c8f95278d4fde6e994fd27ee54fccb08ddb2ca2565acdad51b346d67be80991a6baf753147ed4f9db3b63e74ebd53c79ba636f452394fd27ee4f1ccf7514f947e03148a78a3ea1b336f489c95491efb36f452394fd27ee3df48ee57e3b5ca5f8ad04da0921b27134a8b9a7cb947728ca8b99b4b37b374c8cb99bca0fb6b7483e9ba6ac6758cc8c25ca397ca4334e518a3ea30b2f9451f99fb230a3e3ad7ad42f0a722922b36cdbd148e360c6b6954933b6376c858966d35e96aee5248539285d651e5218217328d75eeebd99db357662e2d86cdbd3af6376cd865da5bb4a5482882d1bf2a4150bea179a17220a70845248329148a4ea4bd39cbf2846554406f963cb97f50bc5248329148a5e9c4139cbf220a7084c808a1513664ea4d0b8a3f0bd66e8c48b8595149a508c93697212aa21ab43a29051032a0aa48579120af4f50bc5248329148a44149d49a172f4e704ce859105384272fca17832927522914d0b93ef148e26cc4c6941b3a06755c8899818a7df2934507930b244e088406f963caf4f4414a178a49065229144d993a9342e5e9cc0b9d0aaf4f50bc5248329148a26ccd0b9817285e441452495512f4e0eb48cb9cbf149a283c5e793ef194a504c51e8a3f2bc22f9482c9bd11ba60ca452289b3275236046fe9a17384256c462c9541032a0aa4c4a90692eae532ceab8ce520a25864ac28cb9057e0b4429a8431131a6bdcd6a90d736aa649cd919d031ada444caa48f9f382e5d1482f95a5360e5ce49db9055220a7084a179a17149a0ca452289b3131a265ca61992720ea72fc5078a3f147a27a4d8397392c9222dc4548ae11226246c7d697973282553452c99650cae748c9c990370eda6c229dbc7451172) (q (ReplayFast.packedGroup 6 0x4d14d70563397ca58ca9a2dcdf359148b6b25829724595e7615580d32f3a4d5add8c3293add503ed65808b088a0aacb5497311e1a503ad4fdacb05566a7ce749bb1033e66148184f3f94963cfc0b193449fe30aac7f85d2bba562932b64ca43236232ec6529c41282676a4b645bd1b7a2548ae95ca0f3a553cee79d98d29df329241948a4901a671c279bcf332d963cdcdff823ead976b2cd7a55139e76544ae1bc4f51332266c01c91eeacef5464b3b9030b85b70b4e1b96caacab0aacb699ce8b8e371c45245081948a28fc23190812caa40d2795cf2b1df2425abffc0c52ffd5b2686696c89def3bdc77996b1367156be1d695aea8c76b2c52394632a4e0bc4a8c5a43aa32690aa89cf41047d604610e9810ade75bcca895cddac0251529e9c2b509ea00e4a335a2fb45e66f2ec6ca572f6e13a49d751ef86ae43840af964b23de092279fcf3f3b1941b604582bb0a3a091286cdc1721b16e16dc2906ca1b355246e990d8b5976b2c5208a4901a614e429a8537149a26d49e98a430e6e73745078a472fae49cce4c8445149670548ad8f77317a4bcc36f82af39a25f74b6f845b399640acc3e898d2afe0ce419b8f05206a058489e9bc1040e0824833916907fe020482a90bb215e455ab6fca47088a5f745259cd1055e2914b6f9cf1206a00e4b255c15a7a6290c5248a4d141e49cc5259cdd148e111439b9c992fae6b2c52089b501a60be4e0a9d890d96605ccf8902aa7a729245269acb148226d429b85350a72034c63593d322b63ddcc5e92f318b2374c67286df0dae0abcb1a98ef2bae6304bc883ad1bfa610c5238dbd141e6174c238cbb251a73f4c45822138a6547c4048e3d131a58646c1895b129a437c1648e4d1cbe2f4451f8be53aca754ac60dacb148231ac52480d3149a14e49e992f322b6575cc778c592c6a0abc36b86dd0dbe62f46728f771ba626d429b85353182116cbb189ef39ba6174c23960119764a34e7e988b0442441c81f9c532a3e202471e898d297258647f58d83210e54a44ad894d133a0b2415e99d7229e607c7268e5f17ca333cd4397793a9244d4d279641351655fc22d93311e0a56541e883cd206a1314e775a8b9b7a437cd458bd1346658bca18940d33ce46346ed9ba7282262fcae190b0aec7292429c9acb14824f4c7bb98c108b663bc526915b055e4bcc36f98bd2ec626d429a8a47088a49e44c6957f2f9e550c7778f0500663c1cd068337060e0bc4a59847d381644b2aa1dacb1482292429c8535136a4f4c7bb92f30dbe63bcc608a4708b6111493c898d0a6e0abcaa19331206a0584de082070412419c0459168af9f116c222927928560abc069987d2f9e0ce419b951d315e74f4a8d8f0502b61024889961937820824dcc58c1a7a6292452685393596290452298c130ba714c94658c1949214e49e98a45359629045268a4722b626d4222884331de4444a1598c0abaf575c88258ef949214e4d658a41136a034c52598ef252a6c945239a1738e229129e9d76314924f4c21a8f5124120ef49a98a49149a4f4cbc883ad148e6a0c1109ca913de0ef4db98a452412610c5038feb2ec63d4421a8449359629044da85370a6a14e406986cb396676444cf9cd9055e00e4b699a4b2c324494a4d8479057a580c1c383853742696c7c2535389de5b4c9a953d394924f4c0699b0aa6a7692c23f9352a7a74f4c52484492ec6293429c9acb14822914b27985d22f60abc2778039330a4ef41578449136a034cc4c9a170666739c9be99b4a77b28fc9de955908fe3c1c0de86df324e4b9ab27dc1b27a729240699b0b35962904524853914960abc0698a4527a6291cb279211147e75d48209c4f297e465aebadacb14822924069853914960abcb278a4527a675d2b27ca452c9e54c451f576394922934d658a41136a14dc29a853918d65d8cbc88dfd308674345078dd319760eb45238dbd30ba4474e549a8319ca08847e7915b25e663bc9469cfd3116316436f9c532a3e202471e898d055e58d4b0c8d8312b6253486f82c91c9a397c5e88a3f17ca7594ed29d529f9f292452697632f2274341d68a4713de0ef41dd98431fd610d4215842f01a66dcc52292091f9e5d8c52492092f220eb45239a83044272a41de83bb086a6b2c52089b50a721b2ce5982af0dde5b4c01c961920ea43ec9cd92b920c24db4b594fcfb53e0abcb69803909de692c81896b31f9e526ca629c5b06ca3c4cac65d53baa66824e519135349e602cb20940d231a5c4cc5f974529fa570eae19d552a7548265248a4d24126dcc6c18a4525aa500c6b697913a1a0eb45239a83044272a467289ef1b7a0ef41dd8dd33086283c6fe843508566b2c52089b50a7231ac5258e3b2372316415796d32c320b245f2977935ca5844d27988d37d246349fb97132e8a5704ddc8757248651049ca5b7394922934bc883ad148e4474c2e89ef077a14e4d658a4127a66dcc8bd9613352a292abb1ca49149a6b2c52089b50a6e14d429c80d32ec6456c7bb98bd25e61b7c36e86d7055e703422d8fd513de63bcc2e98472c026954c458221220e40fca8f88092afe58647f590872a520fdc051825726da5474818802d2b4e592cb5599f9351a469a7eac45b149a14e48ad82af25e61b7c4da8a47088a4cc493c9295131a292c27a8fd52a8644f47829034b81b6b2c5208a49149a) (ReplayFast.packedGroup 6 0x6d0cebf82ab206a5bfc01a8f0925ee6b041778f032d655db6d658a433afe4574c865d21af462914194930b148644cce90976d241a5dbc5208feb058e116cda4590d948a74e496657a38a722922c92d9db324a5524c4797a31b055bfeb7f9a1d25ed5ffed8282ab2ffe6434dc191eeb6435314d9052cf948a4b546c18d6d148646c4c35954933b63294c4799df34e24b3ca8557dba85e0654bed5c63a85e1b7c3659ce8b06f0bd41ce8f26a2b345645265ac184326b02eaedacb3aba6e52e62c16702ca7312e5ec0fd0cba4d5ac16c221263167d6cfa8a46a7a7266c9e94ee9af226aec52480d31dd26c2c5225b15a0ea1f9ce424ee9b4226aec7748b0b11566c544549077109a3e24c16980d09ea00e4e5e4ee9b4222924d8a9abb115622a47748a4301a65e4422e98372b764142774ca3f3576290c5248ee935766b2c5219c6322ba4f14155929b2df2498c52584f5134241440ca86f3330a5b0483d9035207a6ec2774d05120de4e52b0ed61d03aa0bbcdf1947cb423292429a8537362a6aec06982ab35962c2c45588a92f22290485c9a111dd222a44559b15251a2902774db0b089229144de8ee9357629240699b0b148a3e24e794ee9a266262c83b92a709ea290cbdc9c63147e3ba45208a45217226f44c580d32372292ccc28a43148a29042ce89bd2da61bbcc1a950d27713ba601c8357259206fc0de9a1d052a4724a3e5077941e41dad08ca4935764f145218a41043e684451f87ef01a65e449e6905500fe3ba477388a9115642e4dc68449370e00e4522979d137a53e42ce924f261941de8a89320b42301fcd085395a7a6498a912ca43042e4892980dabb2a822904980939520ee292c96e8a490552713497986df39d171369808a4b02ca00e4e748449389959aed6591332636487cb3552ddaa8229049809077010a292c154803939d24b7452484492e614b76d6580851e420a6c96e5c4d949613bce268c7f2ca25a8417a9a17319a2b047ac8a45137a4df2d28c16505526944d4f99852a3141de524907701a6573c8529a452f2240ac22d917cb48b573c5269a452a8229046408c7f0e4a1cacb9c97d9120a23fc8bc57d9a72a573c8529077342e713463f80392fb26914bbd8a4320ee29344f49acb2a8229044c097cd1dea718ccdf881330ed5f36be69acb194a41acd2293952ef676a4aa08a410db63394d278d6d148646c465d930101a65f0c5f291bf29c661aced094b52c5a545ce268a3f34fa0aa436f9ce91c76293464080392e72573c6fe952f23ba31fc392872b30da4784480890b22f147865e891e12c6636f4c5c9345324a5024d6e97132e8a5adc8d692d8afb35f64aa08a4100726914bbd8a432b9e42940699077342e293489989e935960aa4e269c4f18fe3bd404297bd38c66294cdf96ff01fa18640dc881331f6692c80983d92c055f66b2896a109ea5f6493199d2b65f198c32a9b2eab9f41dc9ca8a4d348a27a4d6595411482320463f95cf148a26f4425884d22fa5deca2a9b8914865c3427a81af037268fcd20962338c61be437b8fad1f8e3f0c51f92c7261a3f7c3318655305247c2b86da45272a573c8be977b148655045208a45137a6c9401c90772432685c8999acb389a31fc964970d2d4145f6aa08a41272a293452289bd364a00e483b92191096034cd0b9a452f2222ac81590b922fa1174d1f8a3f25920d5c2ce996f337d573e06995cf2f226c2aae7d077348a293489989e93596550452095172a5e7134e278c8118fe5deca2a973914863facae78847102a2664424987738c64b1c7ed952733f26b148808fe511a5573ed22977b148641dcd0b8a4d226627a4d659541148200e422495cf190231fc77a838325424b1cebd9726ab9f5944b86d8a5348a5dec5219077342e293489989e93596550452082a9389a713c63f9651337e5bfce31816703725c341ec9a4aa0ef69149ca8a4d226627a4d65954114820aa4e269c4f18fe6fdc91084f500722924069844920ee638419493ad2b9e2934aa08a41272a6fdc524844901a648844cb803909ea691489989e935960aa46408c7f0e4a1cace269c4f31c20ca49d694c525925a84b29977b2e7266fc042890114863facc509731227e67e4cf798faab9f531496496a12ef6573ccdf8a4331425cc4b7f98fb07b2404cccb5077949a6fdc224922100724c0427a89e9389a713c52289bd13061b7c36e86d739d25ed483b96012ef65ce45218feb2f8628fcca299bf259210d4af5843120764b14cd858fb9e425bf4124921f31f54e5629c8a48ae1b292c409970d27296916d7a8a47389a713c0459a45149a509411082171486283cdff911326ce111452457c7af8e3d6ce945425949a550452093013596291ca938a4b348a022c154952f389a713c88994250a722922a12d42526c25f1c7b894c535b63bd482199bf291262ecc7d84f523c651fcb1b819d30c9691652383ad14914a86e6182f307064a82d6dca472a822904d6d8c8118fe0854a129a4537ee210c93c8a49148a115cdd05425888a2922d22d651148e713463f803905e65df4d2294249ee3291c28b82451ee24d9add8c449206257ac01792c8a26729341108217244e283c52158118556291cc089132aafb55f44d09bb0afb70aacbed581181166042a91ca4d26364c641109a439fd6283ccc05865a3ea6194d215345a272)))) (q (q (ReplayFast.packedGroup 6 0x50bc06692d31e2a415401c844f056a4d5c81d808b1ee2433ce0d8a4b254a2914b6e90751e8e041451f979d0a6a14dc8d5860520663e44ec1983f36ce3c2cce3980d275d40ce78a905514865f9ca178039206641dc8a896f931e24af4db390351fce671cec6982531d95e4e1519d2b243e63c4bc996f2a3ff03f40668a48ad5350bc15a803901fa03445245c3fa85e748415a8a47089e022c7b890cf2fce706c5259c3f3a565dd499099d31fb25aa48ff82a3149214d47bd8f47254a29148fc90cf285e5b7415a8a47089e00e4ec19b67338e631481f8ffb20623cecbdb96ae9e770aac0458445148273f479d899b229a64245224f3b9e7600e4b988f0b31e53cee52082ab3596022c1d6844500725cc4c798f471e765ed40dc824922c2684452657b58556022cd658f3b00720eb4bda8f67065e0ccc953901921726864cfa56a9a85e00e4bbe8a48b18b5b3cb7c9d8d148147fe0698a48b987113c01c9cc33a420ad48ff99c7318a5aa48f2906d2ba5635ec6b9360b38f13a4ce352a5b212291ab6eca471df274840af90cf285e0ad4523808b37fa290cbf396dd3a4250bc5238a49254a50bc15a8a4502be433cb3e945b24c650bcafa8039148e022c22782b51492031c07e8125219e057c3658a41059e07cc8509c85039214dc17683b509d23dca952ca4b254a7354e289527237a42eab6ed6dd1e76544c1109c98abeb291c8678a4537fa290c0af942f056a00e4afa9c4103e66ba4b6e95cb149228fced38a4b285e291c045844f2f3a493ca178a4b207e5464c7b92b4a49f454492780d32fce291c0459b15076a7264c17524fa49e3e34b7c55cbab96034c5245c41ba4232945f29c4128265dfc52390cf148a6ff465c9d49148657d451f8d8102be50bc15a808b1ada52d46df8a4118d65de47ba94e328f25eb49ff9a4d2cfa62348fa8ce530d629246fe93d72a92034ca1f981133d655a471d9713382e5d14b4e941d28165514cde91153ac63e72927ca3f249e5a4492b51f58db6498aafad0cf148e57d47728ee33a42057c867942f056a291c045844f007207ccd7496dd0392292c27491f501fa44ecbf38221285e291c045844f1e6e5f5cdff93671e8a08fc7b28ef704fe6e84524513bb1ee4ad2afaca3f14823b947718ee1148a057ca1782b523ea6ff4afa8f75149251e4af5967d227648ec4259220b9ff50bc22782f3398673fc9318a44a19f06740cf81951482433ca1782b5148e022c22780391492034cc0890e914964a9ce0e987d053614dc29a93cd285e022c01c844f2efa034ca1f82b5281e041c78a90553a4226f4d48982714863c34901540f9df229129e6d3cd20620bb41aa9cff281e6342e0eca4705e67074e7c51d582be4752bf2cbe535ca623ad64dac9260267eae1bc4b11c9957b6e90808b1dda57b4e1b94c507b25f92e66c389008e0d5ce669b3cb45f0ad40af81f32dba433c9ca5989b31268bcd86535780fe03349ab4f879f0e3e2436e9cf2aba33e2c7c395d0a83b50749f54f41835e06b47a096a0acdb7484b3659dfba42677a967dd21259d6886d10942eacef6b2cb3b544bb596512ad83db0714993cfe79f9af4b1e363c4be38a4cb0236b2cc085d3581a62922938d27114815df61559730b7c36f84bbe4ef99df250baebfdacb3afd6ff6d659bfcb6435aa4d90835aa81f6b2c0d996d304920bb4c40835a9e97022c15584452e623d2c7b392a72bd61b2c36f97b49ecf0aac0459acb1e761114b9896a925923d9c7b6940f0a2e6e828b0cf21307d5df6a6288bb2ef94ad652597e72642674cc8492b514894fae9f59160b9b731b4b658ca520d56b2ed659af4ba436b2cd7a5687b6a62932d21da4314993ba67748a4ca0ef41dc52657e7941e2932e6edcdd14993dd67ba8a4cba7f74fc526515ba2b62932e1fdc3f1499756eead8a4cb997732c5265885b10a2932df6dbed14996556caa8a4cb1e363c452658f7b1ee2932c24d84914995a6eb4d8a4cac0358045265151a2a22932bd1c8ab14993f663a28a4cb3a71d1c5265c3196162932d0cc8a91499653e3a48a4caebb50bcda9975d317a13d4e8782b502ca00e4c5291e5206a653c0de5319949a1d2c4559318a213147c17c9109343155f6522957d3862674ada9db531fb22922da9ca4936a66aec9858a432f462914bf38a3f018a44cc3689acb05560ca4b43846108924eb4e908a4b39b64b34dca9d991fd666b2e6dca453ade0e0ce6d9cd8af475e8c9858a4336a628fc1649abb018a44cc3689acb055674d4a2d945f392226cc52492271496685ce6c8feb141a75fce1a9821278a029422e97b9335a40d4cab9791077600bc0759ce12ced6d4ebd1930b148644cc3689abb36a62924e9a945b28be72444d992271496685c426921939b23fac9e28299053e14d429b96731dd258040b38a9b30f66d0c83082f537c64cbab39ca490da2724429b8535053e0a6452193c528b6292ca2f89b339b24864d0b9d3535967384da182f52ce63c9c895839b07326874ca3907336c24cd4830948520aa4ce4a299cf2b6a76aecda98a4539665e44d855cb394923f64d5d9acb2f464c2c5218a493a42292cebf8a4506526d4c89986d10556743ce598a4935762914e908a4b26160ca4bb65cb394821fa4e5989b52afa4b34dca91e53b323facd858299053e620cbe992b902d24d4484b5b43b596) (q (ReplayFast.packedGroup 6 0x14d429b961ca0d750bca2a8d6d296a38f45258fc7359632946728ef9136a5544635906b3b52693cb16991920ea1fd43f19ce513167364c509d0f32322b7c3f187f520ea31aca2a8a4b1f8e26d4aa8898b3142267cec8927132fa55440b28ee8b2fb65f4c999acb285e3be45218fc714924f14aa892bf3a6a0a8c6fe9ce52432685c52589b539b251546728ca520d676a4d279d7f32fa2964cba9b9536160eecb695b959ada50bca5a962d1c7a292c77c89b52aa23604c469b95285e3be452193c51c7a292c4da8ef1306e0bd49649a1322124dcc793802f1b7a209c7af9ae11ba64904dc2949f1c996e56dca90411dde00d497b83a726aa65bc9e15d0fb42e267cec88a451b064afceb7988d25aa290ca179d7f359629246fe80d30892743c9d69b95948650bcd099b95221248cc90f8dbd1c9a5d44d709bf6b23351545258fc7136a262cc5099190dde63b2c8cd42f1492112406989b51f8e33945258e3d28aa6284938955132324774e729a1739b235b4a5a9acb1df23294635906b3b52693cb168a433afe29146c1957d275a4b54e87988d316a4b34d099b951b7a487cd709751263650246e98feb29fa66b4a088be5237e5b1caa499db1bb642c4c5f8e4d2f5247dc8e158a1a85e3be45218a4928b36614a2c58b581160be4c5a98a0a8ab4bcc7e3cfc72aa250bc36b86dd2c0251544da9a97149273f4d92929501a63f0c522926f10ae6552d4bca49352e4ae4d658ce51df232943658c59148650bc36f962317ca4334b6396c91ada7684e318e3b2aa25adc6e986d70dba58049068feb2e9258d4a0990c52ee64c0465d961920a2112429a853720ea0af46359ae5311e6d44c9592c3287235b4da8942f0892034c71d80392aa25adc6e99455241a5d248ef8a3f136a3e02a1cca451b0669c422d832921b24fa4a088ddb28726ff4af699f8a873291496a8e3b2aa25adc6e991df1b7a59b4a1c98bf25b239348c4830d264d6a5ed658ce51df232943658c59148650bc36f962317ca4334b6396c91ada7684e318e3b00725544b5b8dd30dae1b74b00920d1fd65154ba491df2c6a504c8629773147e4c044da9a971df2290c8288a48b52f31acd72988f36a264ac9618a4901a658642249a970a6a14dc83a82bd226216747c05131a85e11246b69acb194a4c04672988f36a27684c958e3b2aa25adc6e997491976290c5228d8334e2116c19490d927d250446ed913137fa57b4a2599f6a263291496a8e3b2aa25adc6e991df1b7a59b4a1c98bf25b239348c49131070e69727e3dc6314954c9e9939a5c9f033e046fe8fc71f965c4c986979d365e022c04298691b7a676c83e8ddb2e8a62fc96c97a933125c24d408329208a477277cd551285e0aac77c9b070d961b7c36e9d5b2c025dd2d83db0733a63be4524942f38ce1124aa8930b20c6034ccf89acb05561abc4da992737b27394954898b2ef65dd45228a4b243e694429a85371f5655449858a49285e112406999f1324e3be4dec9b0733a6739429b89b52eea487c29a9aa907764aa4522977b20c66b2c15597e70d5e5124a569789009a076cea85789a85e55449859acb0556418ccf89c671492649c77c9b0733a64aa422480d337b25decbba921f136a262c27a853539ca14dc35797e7289252b495c8a4b34a22914eb79aa92f12451c51f90750096586484b9ccb21023cbcda64faba2a23eac79f94ad309270140ee81e32c313eae7d586ef27393cfe0f081db2c3152b65258a45295a44c479f98c7a1c26204c635b07b60e554277cd5511fb26c1ae33d551285e0aacbf389b5244e4bc47ec99d339fa718c52559f1aaa250bcbf392271fb2674c52480d308926f64bbd99f1149657ecc06845b148967c6aa88a49285e0aac4da977b1496718ccf85bd9aaa258049d68f871489418e8999550b60b2914b9f9b0520c640c41839bd8b0274634c099c66b637057cd8d5af5949657ecd7a59899b0255246e99989148943ee520859d0fd243eab63ca4319765b1adfbcdd337095546523955137ee3be4d918a44b7ef50bcdfb8f711496518c5245bf7a85e291caa89bf7149605947f88ef922222912dfbca49285e291c7b89551088a0344dfb9551133250bca7b911114896fde5209bf7342e210c9c6845b14893dc652483ad148d55465239551075a2922aa8ca49285e748415a8a47089e022caa88f71219e70fce0d8a4b254a2914b6e80391e8e50bce9082b5148e113c04595511ee2433ce0d8a4b254a2914b6e803928b65df4ec1942f0116113cbbe945b0db647d49539cff09ea5494b595d83948214d429b9d833b193d1eb0c90512efa3d1c1658a41137a46e4a009c1d36ce671cb595401a85e50049d7942b1e957636db395253b195ace7b393aeaaa3085ce1fd42f148e022c2278039387e5df45245c3f949270fc521942f2dba433c1109c1b1496291c045844f0072087c10e9551383a5accbf38eff206a3c8cb4d9320ad675acc17698d72e4d70fe52197e73a4250bce0d96dd219e0ad4523808b089e00e47b89c3f1dc23b8c77296a9149257aca639a97383a3bfcdb39525206a3c84b7e8f232f0a60e490f9be102ce61dcd909b6b09ea6e847b681c0b87f290ca1782b5148e022c2278039387e47fc5219c3f1492433ca179d211486706c52592a5148a0ad4523808b089e00e406692d320aa3c54bc99d21148e) (ReplayFast.packedGroup 6 0x4e3c92b8fd9244d72f6a179cbd0a726cfae5ec5392aa23ba40b39a19386222ec9d68a450116111406982ab14865f9cafd8159032a50fc01c9ac5397a44cc8f5907731e6673427a86050b3607d47b3954d25c257aa9d6d42f088a034c9d6542fa85e14e452451bf98da46fc62c9540b17362e4b849cdf33b955065208c6d2a825f8aba4d5512e9274aad9fdb3f1df22904aa8942f26165a1c62c90d12bf6550401c8a4b2e9271549e99a171dda4f149e995511df22904a179b3f2d0e57ec5259749263200e44d991f90dc2653c9ca9a21244e71bca628fe2a78b29149e28a49305a11248228ef92d96329465d94e339b676a452191b12f5a35b46c1988d1bfa4b54a1794b52c5a38ec63695512f224eb4bdc96ad17ca5b1cd729549311e3e7c9619c1734e25c4cba293e925b266f46de92cea78b3bb49e99a172aa23be4520942f367e5a1cafd8a4b2e924c6401c930b149211249e289b323f268bc37090e1347e0d5a9e2c45b285e112452193c500720ad4e9c9b1b21c270bc81a835706b60c1c27a94c532165012d8ddb1b2952642c0eb81d931553bb69e99a172aa23be452096cb285e6cfcb4395fb149671546e98d6d296a3294868930b1976538ce6d9da9148646c4bd6962d2e924c6462c8c6d1dda3bcca9f95232f226864bdc8a491bfa2f949e29ae53592690c10b8a42b487690ccc098a3244e57940ac994f22b23934e9b9039148a360c81892d508b675129e9d5511df22904a179b3f2d0e57ec5259749263200e415a93d32b76291452484493a720ca4e6690352a4668648378983130a6384a6299631efa5a0acb1cef92aa25a1c868930b14825b2c65295bb148a50bcd9f95fb149671545218a4906525d249e99d39089200e4e6690352a464eb4b5696c732c64b5422d8dfd1b06374c6b694b51976538ce6d9da923625eb4b169a433302628c91395e502b23934a7b9d45860e7514b7355bbaaa23be4520942f2d0e57ec52593192b766864ca853d39df22904a1795fb14960ad4d8d815f03364f4c4c25b3f9df22904aa8942f367e3e447c588472d0e5804afd9884a9ef53dcb825b3fb67e5544bb78a4b26335d2498c52c39f3e4b0abb7cef914825544a1796872bf56cfe77c8a41285e41bcd9f898513322684afd8a4a9efb25241109226b82f374ce0b8f7cb67f6cfcbb7988b207a210c5228a491092685c77c8a412aa250bc985915936e2290c91393c529ee3fac84b845b20625ddc183809d315e4574e164ef99df2290cc5e82171f8d62f6155942e9f8f3be452189b52aa250bc7e386db2d0e62f4e739d21347e00e4d0b8f871f8e50bce739a172aa25a1c01c86db136a68fc77c8a43357657eca338a4b02ce5d24df69319255229249e2845b36096aeea178a4908926aecaa88fc70db662f44da9687347e739cd0b942f3a4275bc5249a4b1df2290c01c844925920d5c1c49ab307b236f46fe8c6b25aa46c46528d6d296a316465d974938aa4c646e998071b06500cc4d8be52ef25b24d7294e3311a6b24eae95491c763e7c96190d92e26676cba292d91bb65704b848e4d32c660749165abbb576292a7c3ca451f0e486442592c906ae45649138feb31926294aa88a49285e7374ad791192f7228fac52ca4b314a73a40b281bd2d423d048e4820b2cde43ec51f58c9a85e5544b4380390db626d4d1f95fb28ce292c0b39bed39b975be7e38a3f31363f1cc5e942f3a42739cd0b86db136a5544d1f8ef91486292cc529d6f14926324c6a975d2ff23facbc89d98aebb5d74526589bb9ce685ca178a49319256bca17844906521b6c0638221149a1cf4c4d9c710776291c9799b53396213d401c97feb57755447e398bd285e00e436d89b5347e739cd0b8ef914860d541778a49149a6aecda993c52ca93f1e7e389b5285e4bc4e72898b342e13d401c9a1f343a4b242248a48b43b26d47e392f139ca685c4c584f5285e00e4d0e8ef9148651544da8fc725e2652c96a91b939ca685c4c584f5285e00e4a2c8e3b1ada52d46729acb194a3164b1a94133b52693cb1695512d6e374c8ef930119760e141c491e5246241d416382c905960af46358a3f17ca730cea69ae51b7a538cb639925227241f46ed918d282252644da92f11ada50bca5a9acb1df232948dc8c592c6a504ced49a4f2c5a5544b5b8dd31b7a4c0452182c718d67534b639139231a0b2451f8be535ca649483e941120ea262c01c84f523be32ec8ea815f27365434774966d241a5ea4c5f5499a1c2658ca4c809d21624184c7598bf25b25d0c95c8e4d386e677c8498dfab43b0d5c2248a48b43f3be4a2a89b51f8e4bc48dc9ce5342e262c27a942f00725164aa896b718b235b4ba491df359633945218a4514924864d0f90511bfa0d5ca628c6b0a6a14dcd0e9b271f26592c799829528f93e4e7c995f730da3e64e6295ccb64f3604d658ca5260258d4ea696c72a92504ced49a4f311a38eca1794b52c5a374c7cf9b2721b25c4cba298bf25b23934cc4971f2fc948c652191e528fa3ccc918594baaa250bcca597911492034cd854f339e663cd40de5459a85e290ca2c8a48a8ab3f1c77c8a43136a50bc525945520d628fcb1182c939ca7364d0b96b5014a2924bdc85350a6e6ebc22e97f32bfe3cacb479224a0d751545258fc71df2290c4da942f20d60b1ce729cd9342e74d452482a3278a))) (q (ReplayFast.packedGroup 4 0x74fc51f566ba85e14e4b35990d1486674c7ec980d2ca96436a178a4333a63f6429c990d31165ccc51f973f207e4544adb95fb2ba15cfea178539321a59ac8ad9654b21b14e4c86942f148a0ca429a845b2cd6290c11093ad05565f9cb9f85372636487cd658ef3010a631c9b59676b59750bc5228a4335964eb411097e72636487c29b83290a6a1124d34816323b6620401c949ab21b3be4520566ba85e290c29c9551275a5f9c03f966ab4d350bcd34990cae6750bcb998ee9018a4eb4d9f997b2c795cce7748ef91481631ea179acb0556631a774c53914914eb6524942f275a291c77481672e66374c6fe9a192f4670c46de80d32f226b2c65282ab2602290cbf38cb9361643245228d81253631640b2815f2c6a292c71d9ac528265d246b68ce520ee44cc42696cf148231b486881952fb6763ca719bd1339a14d429b8be5349e71e415f91bf35ca604c86c92ed2a9267ecb89974525b262e4d86529ba85e432483b80d33616291494d8f8939e541de83b8a42a75b50bc069844501164eb429c955134325e44521943f271a14e4aa88ee9275a29140ac9a192f46685caf5927d147e72f4b678a40a71b4e34c4c923b147e72f6a1785392aa23ba40b39a192f4670c445d93ad148a022c22280d32f220aac52197e7397a6dacde381632226) (q (ReplayFast.packedGroup 1 0x554652485392aa2290cbf39227148614e4aa893ad2fce50bcb9c8a4aa85f50bcb359985148659ac81f990d0a7255449d6977b2e66456cd7a5733ae66) (ReplayFast.packedGroup 0 0xaa88a4121923be2aa8ca490a722924aa89b3f20a1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088404000000000000000000000008040000008020000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088404000000000000000000000008040000008020000820200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088404000000000000000000000008040000008020000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 77, 87, 114, 123, 218, 226, 231, 235, 250] 0x400088404000000000000000000000008040000008020000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
