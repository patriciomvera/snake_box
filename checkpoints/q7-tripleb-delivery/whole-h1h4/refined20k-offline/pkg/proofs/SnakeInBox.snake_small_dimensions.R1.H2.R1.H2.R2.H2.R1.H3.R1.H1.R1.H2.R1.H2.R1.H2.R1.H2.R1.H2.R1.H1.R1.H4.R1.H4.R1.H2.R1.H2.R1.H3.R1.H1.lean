import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c69853)) (.fork (leaf 0xda1ac2682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a625c49883) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x720dc1a833)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f821) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xd1d9c244)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b448831) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22844c889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc2d7e23c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023846c8a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xdf5b736c)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba35462855)) (.fork (leaf 0xde1ac2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5)) (.fork (leaf 0x1622bc568a9) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb9d6c236)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14624c41803) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xda1ac32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xd8daa248)) (leaf 0x1be344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235464859)) (.fork (leaf 0xf21d432835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3946686d)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc9d8c240)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ca38c52865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da394668c5)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1458da))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x128820)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c63867)) (.fork (leaf 0x10f195) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xb5d64234)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x104a07) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141852))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xd55a3246)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d439835) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12222408809)) (.fork (leaf 0x1762dc59893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc658523e)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e639471863)) (.fork (leaf 0x19e2444788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17a2ec568ab)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe2dbe24e)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61d439863) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x6604c)) (.fork (leaf 0x1822c457891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239c728c9)) (.fork (leaf 0x13225c4a889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11d88a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdc5b1360)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x108175) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd219431845) (leaf 0xcdd94242)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16228448889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1da2f45682d) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe75c738c)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c698c3)) (.fork (leaf 0x10216d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc611421803) (leaf 0x110a1f)) (.fork (leaf 0x15e29c4782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de39c71867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139842))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x11a804)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e43b869) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2dc53837) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63d4798d3)) (.fork (leaf 0x16629c51883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x123816)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x101147) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc4581300)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c436869) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x4e01c)) (.fork (leaf 0x1622bc56831) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbcd722e2)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdb5af24a)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f637c6e8db)) (.fork (leaf 0xea1942a835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcbd9031e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a224447889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee39c6b8c7)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2b45288d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe65c5388)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235462855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e478881)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb7d68236)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x20220430841) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x124818)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23646b859)) (.fork (leaf 0xea1cc32835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc7d8830e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d2394718a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3cc5a8b3)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe3dc024e)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 6 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61cc31853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10c145) (leaf 0x7506a)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422644a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc0d7a2f2)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15623c45883) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2ec5989b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x143856))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdd5b3364)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1dc39867) (leaf 0x131832))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2dc59837) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x122814)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3a473867)) (.fork (leaf 0x12e25449883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1298a2)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c69893)) (.fork (leaf 0xda1942682d) (leaf 0x12a824))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2fc588af) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1d239c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16629451883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xd259d338)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d239c54869)) (.fork (leaf 0x17627c4d893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc357f2fc)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2444688b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe05b924c)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 5 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x108a0f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7)) (.fork (leaf 0x1622bc56891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbbd702de)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xd9dac248)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d432835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2d459895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xcad8e240)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da39462865)) (.fork (leaf 0x14224447889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1be35c678c7)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe5dc4250)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x12b826))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc60881)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de39c638a7)) (.fork (leaf 0x16e2644b893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb6d66234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xa213c2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd5da4346)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d439835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59833) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239454869)) (.fork (leaf 0x1be2844f89b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc758723e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1722dc5a8b3)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2b45582b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe35bf24e)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61dc39863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x102145) (leaf 0x72064)) (.fork (leaf 0x1622bc48831) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644b889) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbfd782ee)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c6785f)) (.fork (leaf 0x13623445883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdcdb2362)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63746d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2d452835) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f899) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xced96242)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a22c448889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xe7dc838e)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa34c62895)) (.fork (leaf 0x10616d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c71867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb4d62234)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c62cc51883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xd45a1246)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14620c11803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11f80e)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c5b8a7)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12789e)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x5b036)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10d197) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbdd742e6)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdbdb035e)) (leaf 0x1de37c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d452835) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x121892)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1b235c6a8d3)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f45688d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc638a)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c460881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb8d6a236)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14622c41803) (leaf 0x133836))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd7da8248)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23646a899)) (.fork (leaf 0xea1cc2a835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec59893) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e26c4b81f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe619431823) (leaf 0x120810)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13683c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f63cc5d8b3)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xe45c124e)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61cc29833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c456891) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b22644a889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11e80c)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023846e8d1)) (.fork (leaf 0x19626c45883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdedb624c)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6585b)) (.fork (leaf 0xee1cc33837) (leaf 0x105603262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2cc4b837) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c48821) (leaf 0x1408d0))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xd0d9a244)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13625c49883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe9dcc252)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635c698c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc5382f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1d239c63867)) (.fork (leaf 0x1a62cc49883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f636c6985b)) (.fork (leaf 0xfe1dc33837) (leaf 0x106605262))) (.fork (.fork (leaf 0xda17426845) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2dc4b837) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xd1d9c336)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc357f23c)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2444688b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x145683504))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xdfdb824c)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3746a855)) (.fork (leaf 0xde19c2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15424845) (leaf 0x85)) (.fork (leaf 0x1822c4578ad) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba56d236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b899) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2b452825) (leaf 0x142854))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd95ab248)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d42a835) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x10f1b3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xca58d240)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3946a8c5)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45288d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1288a0)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21bc3582f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc78881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb6565234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43a86d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xd5da4246)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1d439865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4d897) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc6d8623e)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2ec578ab)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689510))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe2dbe37a)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x6a054)) (.fork (leaf 0x1e22c457891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644b889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbf57723a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45a899) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdcdb224a)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63746d89b)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1941a825)) (.fork (leaf 0x17a2d452895) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f899) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea19431845) (leaf 0xce595242)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a228448889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be36c6b8d3)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe7dc8250)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c69893)) (.fork (leaf 0x10316d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb4561234)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f63d479873)) (.fork (leaf 0x1c629c51883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xda19422825) (leaf 0x123896)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12620c09803)) (.fork (leaf 0x1762d459833) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a472869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc4d82302)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2b44680d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12781e)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x4f01e)) (.fork (leaf 0x1822c4578a9) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbd5732e4)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19224444809) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc4c839) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xdbdb024a)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2cc52835) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x121812)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14224446889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1a233c668cb)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2b45282d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe6dc6250)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1de1bc35867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e460881)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb8569236)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12622c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x124898)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ea1d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc8589310)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239471865)) (.fork (leaf 0x19e27c4788b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17e2ec5b8b3)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x104169) (leaf 0xe3dc037e)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x79072)) (.fork (leaf 0x1622b454831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23a473869)) (.fork (leaf 0x1722644a889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc157b2f4)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x110619430))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15229c52889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12689c)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xfe1dc39837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2cc53837) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844f891) (leaf 0x140850))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x122894)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16625449883) (leaf 0x138840))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xe95cb252)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c69853)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa611421803) (leaf 0x10ea1b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de39c718c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb355f2bc)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x106a0b) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1722d41c835)) (.fork (leaf 0x16e29c4b837) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3d479873)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xd2d9e33a)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d459893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc3d802fe)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe05b9370)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c437851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x87)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbc5712e0)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1c237c6789f)) (.fork (leaf 0x13224444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc54839) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12589a)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1d42a835) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2cc52895) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3345686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcb58f240)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16224447889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1de39c678c7)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe65c5250)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023f478881)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11b806)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc32855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd212422809) (leaf 0x19222424809)) (.fork (leaf 0x1e62dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc758730c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ce38c51863)) (.fork (leaf 0x19e2bc4888f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2ec5a8b3)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762b4558a3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe35bf37c)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee35c69897)) (.fork (leaf 0x1e61dc39853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x105145) (leaf 0x73066)) (.fork (leaf 0x1822c4568a9) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22644b889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc05792f0)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19623445883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e2bc53827) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xdd5b324a)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21dc33837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4c821) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xcf597242)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x340580a012223846010) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1d239c728e3)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x129822)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21bc35867) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1de2fc5782f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x10e195) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb5563234)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x102a03) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xd4da2246)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x11f88e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e6394718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622bc568ab)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xe25bd24e)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 1 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc31853) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x5d03a)) (.fork (leaf 0x1622bc54831) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x110197) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d80a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be36c6789f)) (.fork (leaf 0x19226444809) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdc5b124a)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0d416825)) (.fork (leaf 0x1722d44a835) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xcd593242)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a224446889) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ba36c6a8d3)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17a2b44682d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe75c7250)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x20238460881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x125643484))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb956b236)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3546685d)) (.fork (leaf 0x18622c41803) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a839) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd85a9248)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x120890)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da39471865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x101153) (leaf 0x1ba354668c5)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc5582b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xe45c1380)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 11 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1e22c456891) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722844c889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11e88c)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1962ac45883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a453889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdf5b724c)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x105e04262))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2dc53897) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f821) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xd159b244)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3a473867)) (.fork (leaf 0x16625c49883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb155b2b4)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xea5cd252)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 13 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5142fa43c9900608221d7c613159e18521d5c7c90f96291a1d3c14104190e963a387b8872b0e64548839a871b28ec0b7838c8727210457a883a8723072410641c79966071c65a438f8f762bac3dc41ab835628ca1c6c459088d0e2651b833f04f90e1637e86d88707194c51d40fd81fa28d2034c0690a5228b21c0ca35072e0e7403683c30415069641c81a5107d0dfe51689e70d150dde10a864d0b2a163a1bac11507610dce4e389a8821728b408581b686df18dc31e831086cb16c430943518e9620e21a4c84115d220fa1a3c9e30fd620e2187c5cf061d0d16356833c86871ef457387c0867f234c46a8208867b1f343e3820c866b0b441668839065b278c51d432188fa10fa18ec48113e228b2188c84906210c6e16b82d9040d06ae0d5882b06232134106430f8b6223542c7430d8c3a2b2c30b430988fa11fc34840bd817602f4105430593ae271c22343038fd21fb410442ff945a06dc53b81b285fb0d6451a41ab9466209c0d5882a85ab0b3c165820685a70b54169820685e30ab4159820a85df3aec765425184a23452176c2511a250bae1288d1085d3094468742e784a2343205ac0b5185d0b9605a8c2c85c702d461542b9816a30a215bc0b5184d09161228c208553091460f42a7848a3072151c24518350a861228c188497092c601429f8496300214dc24b17fd0a661258bfc851b092c5fd428b84be2e8a144c25f17410a1e12f8b9e850b097c5ce428381c22e0212cc25916e10a0612c8b6e84b7096c5b1426b84b62d82127cb5304d6093c5a2427f84d62d02123ca25048d08a61148a3484fb28dc4f1874f123d09de13183ea84cf187455b861a84bb16ac30d42578c42166c2fd42558af215ec52342519a120004685424d94620a3c012829684972fdc10a8bf8848b305460b81178b6e16e45168117146d08e66028a71180d038e61885d5186502d66118227184902ce5e580b31799002e0058bdd17962f34071800b04a6097c5ee80b517262e8c5d9800b17be2eec5e240e394d62e9a05acbcd17962e245308b8a801709dc05a825f174a094c5cb825d170e09645bb80e3048a092c12682510472002c7648ec7160d002e0058b14847308e4591425184aa2cb2126c2511675092e1268b4a848b09145ad40e384ae2da205ac25f04a6038412c825b176e2ee45d38ba317262e545c48b8b17062dc45b180b5049e092c5a18b45167e2ccc0718b30816b2d4c5a68b4f016a099a13bcbbb179109ae1358b2f041e2cc2135c24b1665099e2ad8a2a84bf2e6410f8b9a84a7038412e8b8481c3097c1338253049e092c5aa8b57169e2d0c5a28b3f16660384598426784b62d9212fc25916e5097612e825b04ae2d9a12ec25916e9096e5ae800316bd09665b5821316d9095e122825316b10916126824516910936128824d1671094612a82511655095612a82571d8e3b14582425780162c4a12ac2391641094e122824f168d09161268245166d0936128824d1651094612882531d8a3b0c581425380162c42128c239163d093e122824b166909161268245164d0936126824f1d863b04580424f80162c3a126c2391639092e1228b250496093475f8ebd15f909360058b0a849708e458c4245848a092c7608ebf15fd092e0058b0c848b2c6c11cca25162d002e5108b0880130024557800a846f0024556800a84630024555800a845f0024554800a845b002454f800a800f0024545800a800b001452b8006844f001452a8006843f00145298006800700145288006800300045278002842b00045268002842700045258002841f00045248002841b289c5118a42841728945108a408413288c5138a3e840f28845128a3c840b002c50a80088403283c00541f59302002a0f4c97f001507964be800a83bf25ec00541c98eca001a0e2c763000d06e63b0800683571d7400341a98eb6001a0d2c757000d06863aa8006833f1c54001418f8b92001a0c6c5c7000d062e2e280068313170c00341678b82001a0b2c5bf000d056e2de800682af16ec00341538b16000a0a4c5890005051e2c38002828b160c00141438a86001a0a0c541000d04fe29f8006825314f400341258a6e001a091c535000d04862998006823f13fc001411d89ea001a08dc4f3000d04662788006820b13bc003410389da001a080c4eb000d03fe274800681e3139c00340e989ca001a072c4e3000d038e25a800281c312cc00140df800e12c400240dd800e12bc00240db800e12b400240d9800e12ac00240c7800e12a400240c5800e129c00240c18006129400040bf8006128c00040b78006127c00040a98006127400040a78006126c00040a584b60012051c25700090286129800480fb092c002407b841e000203cc20b000101de104800080eb081c0004073840a0002038c125000901be091800480db0484002406b8236001202ec0e30001015e0708000809f037c000404d81b60002025c0d90001012603e8004808f01e4002404580ee0012021c075000901060398004807f01bc002403d80d6001201dc04f000100de0228004804f010c0024025807e0012011c027000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6be0d78a2c8407001c10141b5836a28b214bc29714610a5614a8a3085230a4451843eb87d628e22ddc793146116e63ca8a308b6f08dc50645b18f3228c22d1c9ab147516860048a108b3f269c51d459d8dba28ba2ccc9b1147515e64d68a3a8adb26a451d40b9817228aa220c441147507760ee8a2e8ad715b45154505842614122b3c567145515a62b48a2a89971b7c517429b8ad628aa143c6d9145d096e36a8a2e806b00d42658a3081130a6c0448beb17da2f8c5f08bbb1452030c5e58bd1177e096c0488ba681130a1c5e5857914522eec5df825b01122e9a2cbcdcd094a373a2c9ca2f0dae2b4c36d458d9476279432984448b17090c1208347146d024e04a8093040d16263a783468b0f318c3148c648b0b0d5c10344c1841e1db426e84c084bb188412e4583861a133c312820c8b0321744318a468aff0fa451c44e189c22d42143c28717a90fc61f88e8e8af70fc47464579850e2f5a281c50316f913ee27d8b8c806f28c40188037052107c60df81bd1462082c11081f1052d15c63cb8a308adf065c539819a8acb03e403881988a8735ec15a8d7c8a8332cc34f8cb48a7f37344278dce8a7b28c414780a1052114ee67781f719d914e66608cc3196632d46538a89193d14de6bd87cf1af914d63458a2c8a67299c18c453193d2278c51b8241077514be37e86d48a5b153436a452b8dce1b5a20dc975083628da294c11507710a4e518829714b20a4a293c08f1451148e18d844a8a2f1f041a18751076d13be19e84ef041914564df89b9148d144e51a822508d20e5a211c84b108e291a1e8c7eb0fde0c861908a3a876b28d41128457072d0dfe51681bb03690c06516852506fd0a26210812b07d907e6263879483ef1c0451781f703f228b43838a2a8507061c0c2820684bf14942b34253884628ea125c5b50c25091607e819484730c044278a3281c328d41a983f7072d02d61da8a368167083c26040b187a228b2005c2390a2602d412282591826092c144828300160384129825f17e62f845fa8bbb01622f845bc809f145102c65c08b9501662e9c5f18be117122e2c0588553145502ce5d18b9117422ed45e280b317b10a0e1418baf17762f0a144cbbb05122f145ed800b17e9144e0718c3c8473313c6268513047230fa289c259181e0aa4172829f81c630ea12cc29f0a260a1c5ed825905122f1a289cbf1050e2f545e58bcd17de2f8c5368be0850f09645dd8bc284b7093c5d54259849e0a0c5d8424f850e144c28a825904b6138412745158a062dfa289c4fb171d13865a684e1169d144667d800719f9143e69a80051a6d14366a1850d1a8609b46a2450d94621dbc6a243418a1a28ac6fe83411bfd14366fe88b91bfd100e51a8e5f07f639821f8ca3508063a2c1f88e888807100c51d45079d5608dc756428b9d66002475a428985062ed414584fb04a62e4a141c2890a0e140c141450789f62e42281cb79145201845bd45019a4e1d4469444ff835a28b227eca2d0b6a1be434944fb971201a45c544f99aea36246c58d7b1afa35bc54d8d6689eb0834279c21f041513c62d5861889df1cb43ce44ed913a226c52344eb8d361a6419e44e98002099427444e78fa2139a274c21b0421139e3eb820c858f0b1c3e78a3089cb185c267811d0419138e5158125028215a2268c4cd0d5e0eaa267c61302b6185a266c6b10d660cf222dc2c9057e082a222ca3b134e2bc44d741b7836e28b213bca39082e09da1f8c45b146909362228a3a83e328c40dd81bd0382082c15d83f1148902960b5816d040d01b65188297049a28d41ce8397014a01b410541b3948a07c40dd81b2898b1d3c42144c39472100409683e287e328c41f882bd052d12fe0438a2a897b0f0c1e2820a89770db41b58206824328ac2b581210acd12e61788290896f209c51944b590860e4441c406b835a06cc03584b3837e082a258c1e103da1b5a0cac19514b606621fdc3fb147112be51c83e915320f8a17ec2fd07c5072e65981cb196912b66d188131b4912ae31f863d148d12a63b8820888073a247458403139228ca253ca2f0df6194c36d44a590b6215c10644a38d52291a250cc6918fd127e65981c319691276457888c893714643484499956a15c2249c9e3100612463a5848d90862af441e448b945e174436f448994720d7c20b846e890f20bc519447f86a60e3223dc74f12e60e3a23cca3906be11ce20c846e8797210c55f8840828f051c1e543e194720f8455083e488e30d2c51a446f87c228e2235ce73045e39d21c8c1250721119e7218e4512862514106440d8e9e278c2064463841a1cb4417445f915a0d22227c9ab15ba26c2034c0690a4e28aa221cd9f1b6910d6704822d1c15109e74a842688630d7c21f442f953a111a216c695145910a61a9844087b70f6c74f442787b63a7217bc2f7146510964ef89d9148d108e2248a83087d107e2b68ab30add08ae1158a34882728044ef8703142106262fb81890be9103e51b892115f624921f9c9e307e510361e488388817117422242f785ea2a4417b44098c46189c52344079c860f1c72244039d1211ac74543ff8f862adc3e043f38e9e20e21edce9904623a6a1e8c70507a10f6632e865b04110f4e19f89a687a327942da868a879320141e443cf8db22b7436f43cd945a1ff41bf89e7034a1a440b2820c8797)) (q (ReplayFast.packedGroup 6 0x1102144c3f905111bde37b8a388a0b14842824701947204d423746f7826a1084237441188220fbc1f5446d88da28d235dc6bb14591bc6373848a8307022c04682068303060c0c0868a8b5b16b42f846e18dce17443704473825611ca352c41b082e1ee2344c33d0d4a1a22376c0d701aa29122efc5df025e096a2e5c25b15a2172a371c5dd0bb6082236fc5df07c51b7609682068db725b4313861689cb1ee43de81a109c91b662ec85d704111b5e26380b28d9b022c514429585222a3c14a46c5824604fc2b546c3841a0cf43a187c289df13bc51846bf826a1b9c2ea84ca8d7b0fdc35c46bb8a321a6c2168acd0bdd1ae61f18a7b07d516161aa85848d6f07bc0fe8a448d6b1bd437283ce8d67086410846af947611740be824c8d531bec51646a1887e1a7e0c18181040d1a5651d845902f61102349c21d04210d9e1b48367040d1a460aa815904151a3e02f82f28d1b151428243338666227c519468b84f209ec103468987561a8419e43318d1222541988a328d132264518422984521cd451846879466224425b4605945e1744373859c8c0728bc2ee855104b518061fb8a39069609da2ffce251c6d0bae70c8df505d514ee6e88de28a5736a46e145119b5236f2287cd811b2d14366ab8d6a8a0f355c6b845038a221432280ccb9199913ee65c8cd289eb0afc651448f991a328a235cc8d19510ade15b8c7e81c7038c62d44559886316a228c0e318a90b9e6218c54854f0a1429d8d82850b0a142878d6c850b114414282a705ce347a228c5011ab10a1622882850c0a3392228c4030c06333a201c2c90c0232ea164c2bf0bfe329215fc2bf0a0e323a15fc2b70a0632020d9ca8308aa28b422881b2856f0a8415b8c6a8543038c1508c5681c70a340718c44827304d451781390a5509fe16487d50fbe0afc27a4235891e08d2127c24f17a209fc27d8be8851b093c146846b17a50fc620183f089e313c41f8460988061822342c4f10c111a0e7208e508d0338fc728467f9c82393a33ece3f1c9d19ee70f8e308cf3387c71746759bda10d2335cdcb1bbd19966e48dde8cc7372c6ee46619b92377232fcd9f1b6d19666d08db48c9b35dc6c646419af2363231acd791b1d18ce1748d6284a33364128463199b60942316ccb1198918a66578cc48c3b32c4663460f990e3262005c00b18ed18360058c74849f18341278bac8c1b2ea45e0428b9d460a2a172cea105150aa67518ea6853f3a8475340898112317a140c08918b9002e044800b18c109661408c468113183414f82e50552022412c8c108c1b0a04625460b85023122145cea505150f6e74b83da87e33a1c1f846099d0a0fc22bdce830af5181e740857a8807397420144f19cb6100a270ce5709e1125e72a84e0886b37ec24b42ed9bf20bb21a0cdf7086a0d047014435886a383a29dcd690a1f14046aa42e99a4a0ba2171cd2305c50ae669082b88a1b3474153450185ce14342878d1b0a0234aa287c50f1a7114362868d4684a333ac12842a399d20a8a14ccce705311446671828485cf1814173851119c214ec67845118a2233fa302cccb0c0732dc300cca10bff322c283cc7d0a07319c15bcc530543038c620428d97ce09fa071c4fb01c60adc1508c0917ca0a32071c0e3186913ee5e7846b97522ef2135cb3f04d50bbe59e826a85170bbc14585071d610a2e1458eb885df0bbc23585071d5d11ae1458eb6880711ac73884031ccd11ae2358e7a89e313c473784031cc913c62358e7889c3138473684031cc513862358e76892f125c1a08e06892f10d470942ed85da0d0470242ed886a3842175c2eb06823802175c4351c190ba617482eb0a0234ca175c50f1a810ba62868d4e85c70b8c17485011a610ba62878d3e85c714346a642b985720b8c2808d2e85c7143c69e42b98a1a352a153c2a70572140469642b98a1e34ea153c50d1a91094612882a70a7633e2153c5111a0d0a8e17682a30a7633da151c5111a090a6617582990a7633d214cc5111a050a1617482850a7633ca142c5111a010a0614082e301123034153428181c630e213fc27f05720a8c14c8c0a84ff038c61b426b850a13ec281828104d609fc2704035806a28a21acc35914691206734841b1cd50ca66f983291be1043e23e8481098a28da035c06b1459039e10a8133021e039a24ac62109e1107651786fd0a59104e5178a050a590ff645984be86eb278c51b89e713d20dd451640098012104a0d6ca2d07520eb40d6430f842a0c3a192c41d00120ce424b4237864a08dc1fe8494888f111c51d4395872a28d21e7c3cf145d01fe10f807e8be7111c51d443f887e28ea224c44914750ec61d88a368be31a4c51645ef8d2228b22f6c68d1459001e003871085e70bcc51945eb80021c7a2f4c921146d179e4948a368bcb248c51b4231846227e22f1c0050ecd178648f8a368b9b08dc24a45cb8db628ba2e4c6d7145d171e4168a328b8b20a45194211800208422e1c82b146513de00184f68b8308b446145bf8f3a28c22dec79b14610e5e1cb8a348857085407342f585ea28ca17cc2f9146502be0578a28851f0a3c518439d873a28d21ccc39914690e6e1cd8a3487670ecc51b43bb877628da1dcc3b9146d0ede1db8a36845f08bc21543e987d228e21f1c3e314710f9e1f38a3887cb0f9451c458f842a163a0d8c1b11459) (q (ReplayFast.packedGroup 6 0x112a430c08d1451217651d847d02de111a42dca2d0f4e05941d348558ff61ffc104402b80560a3a428ca2f140a08241ec854f04b51e661fa87988a73330c29c8c9d194d107e20f8a2a89d713ac355820c8983174c26041e183da07841c2c385145d07c651883f7097102be0f8802787ee28c2012c025004e02ba040c0810106081a413c3c707aa28dc1058943104d00de29e8037041520de6ec8e4b1bd238ec1768835845638aa419ca3708320ec2418ca3708320ee2417c5510a9e0822416c05f00c21a1a05cca63017120ae37d853483e307c45184829946e179c56585e480c3018451441f1852a00bc0f844b99462098c25c482780060832412c74b0bd506d651681b514be06c2411c1e70325208651786490dce164a40bc1ed0325204e4b9827c898b22a426246058ba20e120dcca2f0df21812082c5bf020a06e410645478a8e14123aec4df05351b8637e86e0885328ec22b84288a2728d41fb851287a728ec4f283d28d5f28ec3ae836d0d5e12ea3aeca3b08ba17cc224817b05a51abe16986ae851b093c14680c317951d6622c879a8bb315242ec84db0dad1d4e22e82f2870b15341c2471d844e0832027c04f07611a0e11487b30bd519d64b687cb0eb90bbe51a82ef0d05182e17787588a070bbc38e44f185de13c2194c3290ce90bae3a9832905d5125e177849686830ca41a044818902182a201c3330a050ae619982b884d71204135840319a50b8e19982e28c670ccc319428189020a0212cc48104b1038e135848101c502262408088850b1204199826b050913d6240826b09e90b26240826b05910a9e135848106660a9c6cb445184d61204228480f84d612042018ccc856f120413582b68543120413582a0851b1204135828c849f1204135824e857f120413582bf1951183e005860e8d0b0bbc34243f185de0fc2304c2ef0c11138617784e08cf71d4c33d46798ea619e2176c32905d910d61948def086920363a98e1a84571d4c70e4229845208ac519480b822610aa297c52f145d04f61a58a36827704ec09e82069013127c66048058e9205d22e1c5c515be170a3fac08714551fc651c8421026e11ba3f2c4df12e61ee23f0ccb303ae32d236ac51d1079129e519832305ed07ce5178653145e129c37d8ad10da90776517813503e607723eec26b09020a842c384a08fb3100409782b187c62a941f242af855e0ac452247d79152223225bc05f00c212da3e9ca39080204ac1f3419b80b206fc0cd47d181f600cc202814a8f6b150c6b78d511ab517b62f68ad50a69147e37d86510a3d1ece3b4876d0411183602f8a288017120430687b518a21d5c3d9800a8f6b0a04005475782ba30fa3a9ca391c2a0d6470b4481980a03f460342ef890228e2135c26b006a0bba199c75314661d5a194ca2906520ccc51847b384b20222385c70b14651ec620b83ec8a97152c26c86d681872f8c0618be08f5f151c2a582088e1f1c3c51647ad93ce27c422447a98372068442140f181e204642b447a78ad603a42b34711945a146438847a588320fb23d1c74f12550fee1fd8a348c43087430ac241042115d631085ab0c291136226844a8ae715d42b98a468b530fe41f142678c4216a4133473b94620cf439d45bd8b7a16fa3d0c9e30f0d1e7e51887cd0eb51e7623b8a448f3711f422542578c42166c12b8ab10bf91e661f78a448e571884106412590721cac421812504191e5e4f387958a4a20e2341ce3d0d061c743c9ce4b1c9a101c7198e388e431c842f547919c72391a275ccb30d4e32d224dca2d067a13ac24d451f8a3e14d2127cbbb049d1e3e0b080cf04051e2e6ad8d6e8c77318c31d8c6482bb318c0ae8c648287050c5164787862212341a487450f0d1e26188848c8f0f146c10647858a42082205aca37016a2a4c1dc4783909a146c41f47819c4e38e2119ca3304522884119477f80b2073c2b7477d853e0b9239ec24b0b6a1cf23bdc0530add1de66448c908ecf28b42d485f1031a186a3b2c45908951aae65986ab19691d8e067820a8ec303ec1cd41658bde059429a4129890e04a425b41758e4a17aa0b9c17302ea081a3afc06500fd1d763de8ae50f7d1d6e51884c912ce15c2317cc630c5e31923acca371c6a101c33e8e3b1c961c723abcd17045634623aac9e3090a28da199cdf1066637ca3a9cd17045234620a1c51d107e050c2f7471b87821c6a2c8c843024a20e22c7c5910b1d1d364f38525060205942f7473d81e2186a39dc20d09de1cb42decab10b791ce626f8a2a8b5b28b434c85ac8e6f2f8c5f080cd01a6082a39ac20d06221d0442247339b8a3762398cdd91bd11cbe51c82750ded090e20b83ea8203090c10840e5820203942b4472b8e82210c0dc87c28beb17d4394c311107d17d655f851d0e19040e2fa81030bf51c9e56285f68e4738ac71d8e4a8e3f0cec29942398472082a38ec68509c20f6c303829f084e0b9238dc3bf14891c6607f811b0ad11a6e34d820c8e2f173c2e982088d73324465345b18d7228e22b8c57115be16c2380ca3908321c0238ac4c70bf11c4e26f847a874f28ac292883f034a0e9c2b547118d3617ba387c69b0a3a17ba2dcca2b116616e2386c311041a1d0442145b99456149426f8566820b16e408285be88c728cc0d583110a16118a385c311041a1cb42e344af94720fe4257470788ba) (ReplayFast.packedGroup 6 0x239415f460f9012183a005c8090016321c64d43db91f60f6a213c8fb084d244e46c8d9a921b2024642490b9012320a2b5c8d91b39126624c856a89a31d3c2f3434589a20d141d54449947611245428440921327bc020490794d20c6234dc6990d350a9e07d8459072d0426084842a850b202446c88e5050a143c29d82a6920b127c64e41db83b605bc354825a9207191c3464901997e322424744fb89f60a620c9c0f3032523fe178829491fb03ec0c9453b8a76359a47dc8fb146e3a444f78e9291f73a442428e9291b3364446c8d910fde364a46cca3305a2364a0ebccad0a71074e0eb81d30415202663c817118f519565168c9f195620220bcca3b08ae0b34220417182f228bc32a8171145910a651d82cd08510e7651d88d9087d0e661ce8a73073123e6259856e89731bf45154031806212e247bc8351c751b763ba8777041100ae197802a826304c436e48f58a02100a0f8ca31041600bc0f84829844a0a5a0e2c1a1038a20a2479cc89093e324439148f181f6066a477c35308b21d820cdc1e7033507760b88add03b923b651b87451052072424648eb91ca28ac5e680c3054123a651c83530d79239e10488550bd5039e07980e6851b0a34472c091174d1bc66498ca70de1238e26f88b30f89238645787c491bf0d046b948dd8dfe291a46dc45706a610a454284488ec328d41fc876091b32a8c12646478c8a191c10441cf85e2073c157454b8ee6152a1f2c40107c9235e030805f0b89234607d8a34919f04cc09b831a870304c4096831a844728d410582230701164e51786490b25223e6bd845b1af90cce14c8cbd19a10be66bd871d1af90a8e0248e26808b0bcc02282f885330ccc14c4251866618746568251198218cc66a864d0546110c1a086611ae621ac6c4867d1b3a223c28144038666100a466c333054518c6199863091970ccc128428586660a12153c333054d009e3b58027147123262c283f707d90ef608a83bc918f28ec4e387eb0b45196613a842107c1072e6ad8d7509f218d46ce86591b6219846e2886b1bb219f444481cb0a050dce51d87f306e5231651d8a050ffa167a3bcca3501f20f141cd462b998214e42a0877889df28c419e84ef099215c20c9c46903250d661ac8a388b4b135c2d2461b8b5618ac30d412f9472100409783e283bb28bc53281dc90f71ddc43d43cb8e8221241e5486d89be1bf426747df9af61f7c6be46f1893e32f22fdc10310da17ea2dcc5b90e0a28aa0dcc643145e1be40dc8ac30de1230e26b87df0f750e8e71983a31c69209e00b8011063512267218e45128a209a121ca39048629e424448c18bfa2ac42fd48bf8f061c3245ec6e50dd6291a45cc4d70c4a185a056ca050c921b82055c0ab015a0a3a33cc3110cf214741a445678a42159a05ec059017920ce51b8115106507060e081bb148906d651681bd021a06d2199ccdf03da3372044c333011222c462c4089811231c2458cc6318ca29fc62848279c86209c72245778aee15f410648ab82d60d8c40548a780be079c0c988a19502064244fc52510b5192e29287a6847b08f410844318c8619243258a2d147611f4166843084870d7c121447f88fe28ea023c5450a920822020c83915da20ea01ec041008e00f403f488f9b62392c6e28e3b1bb2222441a480d811e28ba347c4df0c4119ee02481998a7e3752037c199008601bc1784471946e11c233cc311041a1d14421462d811e28ba310c70504951876316861d196632d46558c9f15123272194c8910fe62232115c329045510d621a822a857310d433c429985320ae2140c28118e10cce0448c72845708ac33d42ed845638b2174c2ed1ba2379a171c2e306660ba46b245d385c635821a0c2e31abd0bb61a0880c813737ac17640998132026a242c9f1090a28b20f6c1ed14510d9e00a836687bf09c4165862080bb28cc234868e809f01741ef804e8a97174c2a547d183ce1f4209eca3912f225cc09e83ea900b1da440247d98fb228e23a6c74d145911ce2398a388d1b1bc451745098c8e142434646b58d6a28ba35eca3904d21af2294ca3708fa14a2139c273111d151e3ff85468e3b1f5422d87df0e39130626384c0904f0f5c41345c38b8628ca28fc51f145915c62b88a308b97172c5174295852a28c2300c6011471115624084548bdb17b4516489993c6166244bc9c70af1225651d84bb0881224e1fb83e2911f0d8430a48899bd20bb2440c4df0c2521f63f6852106910d9e1b3861490f7137427248798fd6279c41f409b8136081a439c7eb14751696312861886bb16942c7435b86b60d741034091812228a2435c3290cf100fe435853f146500f601e803f032d21c63ba87770ca121be6ea8049901a37941a04047808a01240cb40418082011c0cb472b8c4a1caa328c6510c9e0822436c18f041902f6010801f003212cc05e486b9b9a0c1c6e748698042007c39b8a2890cf1bec51547319b8a1cc417642c79af60b1c6be42c39afa35ec16188658a6e28c229dcd7b153635f2175c53b05d512a63b984a88f7b22bc26f87bc8edf28ac457856684db28dc1e2810d01690346136876f1461032e38d80cb01a212f2021c193008606623afca2d193a1504391cca719790a365148bbb0519072e115872282b300b40ac814a838f072c0e38a44817b02f43af44b3837a12ca431c2cd08ba)))) (q (q (ReplayFast.packedGroup 6 0x654038839a822304cc0bd81110e7d028603e80a1055505860de81608b1f169c2c7463f8baa11ba21cc4210fe2067423743ed9276390a04fc09f1451080e10d88c9033b04cc103416181f2065204fc09f146209d42108a3506a62a3c1f681330436060a04fc09f02c228142a688ad0ed60ca20b0c0871455027e13a8421013e10e4467846e813f09d43f58533116a0cec5158161013e01dc1b68182813f09d429983370672108423783eb0fe204cc51a816f08b211341fa83ef07161e640e086b703c606740298059040e085c04f4161945a279c32985250df6024442d415f86a60faa04fc09f0406057c0b0820a823318fc2558119023a108c42e49b587ea0fbc1c581c1032926c632486e70b3920164698804935f15e457d856c8b3b1724560859c8ebf32f43af45b3945a27b42d94975868225d24d3c28d134d1b0e3b58a2d0c861b0a20dc41b147123ae5148bbb11d526b66c4856a935723d42a082c0935314dc6a949a788aa25223b7c8851106096a39ccd670a6e143a318c327120d09c613886308dd309e41aa83e288cb1ce43b7432b93f61ba42ce42a988ca0caa145c2a9051520f641f8ae51079267e0b88649087d265e22484591469263e0b788628e2722cc38949898e9e22cc3f2498789be0482490c6fd0bb61b8c02385668a1704c41f141298a162482082c129020a121a4c2c0911307021c2dc46c3915e1bec35d86c2893b153424e46c3867a1b0c26a83429303375404d441f8ba635ca0a0c141083d25fe18d84488cef063410640ef825a03ba125c6e30412137437c824a89a3190c34d867685cb28dc4f184d0853f0a7c17244cb945e190c37c84ca8547376444482a281d303a4106457797c615dc5f0497d95ca1b52205c707154e102a4bdcaa7088125e612782e692eb35cc4a6cd890ed924366dc851092170b3418f890688170b3420546ed97c61bb45f0467b8a5619ea477cc89192211ac4a648cd9b8e376242ec4ed0b8121062838537128d171e1a6845910b9153e2a7893e8583322416488f5120a203a15dcab90b8d0abe4268840839f070416082ba839b073c0e682ae80d70084032806a9197134c30b463185ae18520edc09102e2076a171c63105c5197e46582e28c6718c431943db919618ca154c3db05510a7e1ed829e8ad715ac32f47a58ad636ca3b6c56b1b610a06140890c81130224486475f99ae2332378cc6f12151a0e3788a2c8a5b14b45174287850e28ba015c02b146102b62a680ac8cb3196451c436780220d9a2ecc0bf01821a0a2e7c34b02560fe43d243df91de28d21aec5cf06b906e60dc8a2e869f0d3c1ef45018eda1762123c751048d13ce279875e854720d46ea82a288071404201493f91221f5a378cc9f0caa1bc449bccd519a2233449b461b8de6186a358c4230d6224fc11845b38b6620aa4abcbe317c2255c39b496d80a6205a415ca2d0a4a20aa4b3c4590881258e6ec8db91b89258637d87a6901f203c20149299252390a49dc93b1c89257e65e84fa89e713cc37842bb857612ca14ccdb91b8109ae135829886b711641ad84408e13063c2f445a18e1216824aec4a108d5117e06d845e8a0313d424f85008efb138424b877c8bdb28b44f685250e0a16d42f649139b0e244a305c8350c1513ce2798cbc92b32f3412748d9867a1ef2151c2a305dd13ce2a08c9e87af236420143d59c86391423383d707aa13ca4abc0050aed14b637d852c92ab0bb471d48d98af614023efcd7b1afa1f7c46c49538e921f924a8cd6f128d035e5f180d717c1219e4a7808710cd253e048808f04b525363af849f1979033e06780ca86ff28b40f7837e92973354466494998da242a4a3cd851225250e02c82f085770aec0e0493d82f605f4103493786820a640e541af950206ba494c9291c89140e6c486610ad621ac6d8867d1b8a140a49ac4a1192524ce37e88808af7128424744278af6109a480cd5d1add20de24788f489d736144898dac83a7074c00284ea8ebf324c3af4503906e140a3afcc9d0ebe329c48049319b8221ba497ccd1053124b62508c93194d24ae51a845901f610141ad839692530f541eb820a924f1cb42f147638df2099a266c20301921d8a1a2c4cd0689249628d83489247274c4e68a468b9b0824284c5210a110a1e37e852f15ae0a1a2a1c5431aa10a9e1538a3486570cac2e6450f8a1a143a22fc0c50622146c22f4921909a170a147ca31064e0a3a05cc0b91455236e51d82cd11b5247651b874512391cfe079842a8e431cfc3904399873228d248fc8b3117d160e12e820d09a6160a48ec9430bd124663a2848c8dab213436a491793ba291a47dcc5108a223ea48ac7e70be91df61f8857b0ef923ee2c384a08b4322dc2d048ab837606da077c0ef115523963aa847d0b31074e65981d3196903a607481190c2d1c1e51d82cd0e0d113623a844c8f7f1efc55a87c291b31f5410648098e9e20223bec3db084e1df2404c8b308a714944f68040846f114c11b46078c0e109a0e5c8d911f6072a128c8d911f60942177c8fb05dd1f7640488e50fb9182e47d860a8a0723ec281450f91b2143a135c8e5101209aa32fc8d90cbd110e46c844281c7239407144f591ca202427a42c991ca2024164445191ca1142407c8e51012203a15bc8e510120ada150c8e50541093e472824e8943202425042bf9012) (q (ReplayFast.packedGroup 6 0x9c40808a3708a628b422c844882170404108823b008201a4292810b036d0e1e4f686d486ff0fec1f5437394520dcc1b5836d03050dce01c8275084211bc467853306e60a94108437384ea108423781330305067e0cf8a2c867711343cc432586222464106431d993e28b412c80890dce322414688c885df28b4328882a85c31b3c0a6c5b3008d042e085814d099900e613a803885bf28ec3248a0506e50b7651d8649138e26ba01ec4b3007a082a155c9e3088908d628288b30e9e148440d884481cf05ac073423380b201fa101c207014a039a01cc5d10071069e51b81151061068e0d381a3032900e65148039040507ee0de81fa83bf12342f285e103be108a109c55d1795080e210808d146a022c10141fb837e07c20f7c1ef115500ee44e803a816b28dc05a837f0e3507762a688ad03b907e6423831109920c720eec4a90651071e51d8649112d02e611a82328143140440283d8813f148419f40818f1e082a03bc8a1102d019e23b8830807300e4514403b93f626f42db4039946200ec04f806703ba28ac01c8077146a0d5c0404039945628c4448809f14761fac11484210b9a07e451a83eb06f602844f180b9007228c4448833f04260cec15540b9918a196c32e83d909522092050c42108de04cc515814500e60202033c03b013e28ec3f5842100ce021c0e38077146a0d5c0c14067945600e40fd82490676028405c807505c208cc03382dc83f328c43b981f883bb28ec502854d115a0ca43b9877107b207741ac82df11890776210846f0dee0fac3f881390b9228d41bd838b070e0bbc4568a3b0fd601cc2988145088a07742bc42ef887202944b642df93c611c20eec33f0a8e206c43e41c783ba2f2c12784810112354404f8a3b05be327c51a8289187e169c64b86550dee33244a58341136210842378133064a1bdc66487f11bc200ec04f8db91cfa071c17783391b460b842994325866e14cc03a8182832f29140e081e3032d0b7e0ee803b013e28ec3f584210ca6279c2bc846d146a023c0f985450a920f4c1f5837b07160b7a0eec1dd00ee28d41ab818283bb10842378133064a027c51d86f7199235445e5824f09020224210846f025630fc2d38c970fe20fac01d81dd1bc236e473e88b5066e0ce41de809f147610841f587eb0f2e1d4451a837b101205121decc9f0caa252c1a08a3506f61e244f181c7118e234c46a80470dfa1afa192c53300ea060a0c4c33f1096211c26381890cf10bbe21083eb06f6390c71186f71992354412784810112002c237812b187e169c64b861d07b61fc46f0803b013e14fc6dc8e7d0396071c71981fd890607f419242df94761fac2108a3705be22cc3cb41c787d60dec72183ef07ea071c71183871aa2093c2408089001611bc0958c3f0b4e325c30e83db1462394c29f8c8911e626d449780a51ab601cc10e84f91aea368c3b68635039637142218e330cd637641de886b111211dc41a86ed05de389c0248dd51b8236b442088f5091e2eec3ee4789884211bc099814500e6060a36bc4c9023217e216fc751028a28ec4f383bd1222069c0d188c70329051651b8115076d00ee514809f007605140438a2a828b28ec51689e70ca623141ac87eb140a22b4415852d0f2e243c3808a368077051404f8a2d007628ec4f38653118e0d64210846f02660fac1fd8a3514521af41bd87cf0f6d05165148087145500ee01d814485bb0b7c16e41459456021c514403b946a10841f08133145200ec10d8182807728d404f8a3b145a28a4329852500760d2c0588a368077108451885cd146a0a2436b809f147628b44f386530df61d343f583eb06f60e2c1c387cf0a6601d421c821300a600ec40b87b31056045c2d98145076e040c3a887888daf28d421083e1026628a436b821b03051b5e04f8a3b145a28d421083e1145204dc32987eb045228c449b83590696161451b8213104a16cc104804709b61b5a49bc42107c204cc04f8a3b07d617341bd87cf0a6601d40c147cf945a194c4f3882b022e1fac45a833b0f2e067c3a883b68f6f14cc03a81828f2328dc71a84070f211d161188a468e3f15342de47198baa19622e6c3fb07d50aee2318311057516f632186fb0d7d0c0e18185cc833b04dc0ce42ab845210841f5843907f601cc15542a38f4a36b431a856b0cc637146e0886b054507562de8a3083a307540e8820a8d8b18e42114679863a0c42155c2ab146116fe72984e0863b12ac2fb409f813e28a2155c2ab0ed61f3c2df409f813e021c515424984ea1c7a04fc09f145108d611a8248813f09d451a8353013e0b6416b8438833f14944f688390df605942d9819f0cf1027e51a845906a61edc13a809f04a614cc2248441063a22d419d8a2d02e21bec29281650bde010438c85b30e8a1d2c3624719884209d41a98533145a22d429280410ea220ac08b83b706f60faa0cfca3109921c643d38571033e011a362c0470f4e1b14106403d80b200f20e5ce5308de072c0958937125d1ede3db807706da060a3dbc54d115a24ec2928275013e108423788cf04a6021c18e839b0f6e010249dca2d02de027c0468a3508b2039c4bf493791e630fc2d348c98b4e325432a88f3126d0f9609583e490bb13242dd42df846a0b7a354c17102de1aa42e5472399221c8c49745a788aa161c4a4439b8df6097a038ca3501f2) (ReplayFast.packedGroup 6 0x77c0b880b5090a11dc04081450ea20a7411f804100d207bc5228799045e058c25982ff029e0f9a0efc08f0122019c37e85ca81030efc1e183c50e36070435b81e30efe02020edc3f503d60aa20ddca35146e0d2c048809f1476019c516872f03e506de07d8822833f28ec19f82aa813f027c514419781e606520abca370a5211f41bc85f2829b03cc103409f946a196404f8a3111d228d204fc8cf00ce28d404f814d02ae021c515415788b205c41a984410cb619740ee414d826628d41a98039119e14cc0a68a3107ee060c274829d05250536467809f146a0d4c0b884590882194c5168249145626943cd80a1146d027e04f8a288217166c268409f813e021c515409f813e153451a80670842042c0a6813907c1053651a8421029a04d41f0414d946a11641a98067013e15340cf84410e3212c401c84210a5a28b40fa88ad0652009c1f5410b919e0f8204fca3508420f8451a871900ce00e413881e9119e07b43738a29145614cc19c845902ae00e40338a350e3209c437381e9145628a4467809f08b214cc19c8337116a07b409a8353084205344cc80910b96067c0f981f70eca28b423a83eb07de0fd419d81970382014c085819c829b108451a83530b9a019c51480390e3209c437381e91456233c04f87eb08b214cc19c8337116a1b943758133026a0a2404885cb033e07cc381814d145a26cc3c1879b136e28dc0db81bb0dae0c942c781df0305055e51883f703b608dc0ab41df842204042c581df0a42056c38a8208837711641a980fd048a0e5c0dd833a84e304d40f4859d1455055e518829302ae06542b780f9128507a646782491451053609b81350266148c0f987551459027e22c8353026e233c0f4809f088211240008a37029a067a0fac16114620fdc14982b3055a00f20f4c353026e233c11d41a3915a068a0eac16f193907462218660839b25ac45e4157855a0acc0ab41b78002060a0d1c7a7074d067e0bb86a880771bac01d4189909e12320abc1d10399027e51d8367047501ee395861e80cf28a40ab806700f628d41ab818280f30a342d3407783da01da033c189036e28ec0338a350d7a28c403c874f1166140404f83468313021c5154079833e06dc51d8157100e09d43f8842108de04cc03389e315ba168c51a86bd05aa1cbc1bf863f140227ec03c86b50311067e0438a2a831326dc51889e311661d3c11a8501100a0eac3c1848d0412204440d88150b1e21743854079836e28ec13a8157084211bc56e8067146a1af46a88a3102560dfc31f8807140a378403c818917961d3c2b0855d068d062651d8807084209d431f87f108de04cc4f18189118e127c3978cc9025630fc12c8089191232545dd828d0b4e3244656853912960d04005861d07b6388c29f82d51b4636e47298e7d10121f7464f88ef091e24bc47a8d5b108213e46ba82a283132f8c5f085550aa615f43c3835104e101e636086c915ba28044fd82e10e960622033c067010e28aa033c0670d7a28d2033ce35146e06dc51d8275084211bc0958c3f04b2022400587f102ae04cc29f82d51b4636e43978cc907d6394c5028de115ba39f46a88091033e264c51a83ef07ea101c0ea81fd00ce388c0438183179601e412781451066169c1bc837d192e18741ed81e90b7a068a0f4c68317761f720f2c6250bf107564038a2d0df6149404388b310b5067e0db8a3b0e5e108413a863f01221ad4237812b187e1fc40ab813305aa368c6648807146a075451b84071aa228c471a82590112002c29f8db91476394c5028de115ba28044fd8e7d0dce322464a8e230c3a0f6c18e89e70a4a168c4db88b3075620e443c87ab033d075637e83ce833f20440cf4067946e04545f18be110d21bb406984bd00cd067e40a81d4831328b43a689e703f212320abca2902ae28d41aa83570305055e0db8a3b140a09d429988b5049228ac3f5828d090202240058e531bc22b7450089fb1cfa00e4210863f06fe1cbc2378cc9025604cc61f85a7192e187451a8e230d7a28c46a883db01221ad40ab8183020209cc51b89e31086204425681890b45055e0db8a3b0e5e28141248a2b084209d431f80910d6a28d435e8d511462388c237813302560dfc2998339066e22d43f5828d1bc22b7450089fb1cfa00e41b98993077a067c1c58da30306040413983471086148440c8423067e131c2dd87e303d207940fa878702ae103a1c5c7eb084218fc35a84810112002c237812b187e169c64b861d19920f6c1e9842107d60fd41f786e703820e2a1e9c6fd079d0ef613a842108de04cc51b861503050dce0db8a3b0e5e28141248a2b084209d4048828d08de28d435e8d5107d60fd41f78e2302660dfc2998339066e22d43f58de115ba28044fd8e7d00720dcc4f1819f0b46231c0e083d31b4620741de818287a733242408089084211bc0958c3f0b4e325c3f589e30c7e1ad4005861d07b60e2c37e83ce86e709d4210846f026600e451b86150305055e0ab85f8831330fc0808373068e210c2908188877b0404421438b884211bc0958c3f0fe2394c01c81ed06e610e4052877a86e714fc6dc810104e6114c4218e33063a0fb421142718b1e011a0dbca29036e0db41b58182836f28a404381b683f3212c0fc41b786e609d4210846f146a28ac46787f1140a21fc01c81b7047724f44b341b784ea))) (q (ReplayFast.packedGroup 6 0x28e4210826307c9162e0478a2882ab13540aa44fb862224941064465945622b437e898908ca137c3bb87750a4208141b2820889d313a451d40ff81fe1f0a0d1ca2b0df614940d14165945a1bec2928164819728cc02f845d019513d627a849f09f50b161628dce8ad3234c3a485d88ac31b9c30681928abb24741064555945a194c415454f811e28a22a3c7eb0fde12821b7c36f0d8904264498a3881db03b4084453981e6202a074c86d01d114d651586fd0a9a1192298c6dd11521ee2296c48513c61a8451d429b8baa11ba08dc1210536046c10641bb837628da293c34b0afd148e5178a0502e2174420e451d81e6005c49e845900850da651588b306d1048e2f881230a691456515854d115e0482284ca3904d2057a1cec48513c60e720afca3907ee057a282c46d08d2116451987f306f9134e269862506190afe459874f0b2220e419e85210f660afa0cac16f032913fe51584df11661c14292856889f308243a388e689e71d0402044dd87f6106c1f4443b867e06ea198c3f903c505563e6834281ef055407b814a848728e413a8242856b22cc1ff41af80d214940d841758f6605d201ac8a901221ddc3fe8035111a28142938a2e806b06bc26e8035146906be05380b70e2d00d621d8a3101221ddc51c826906621d3c45483f712e600d2059c1af09fd00d651887b90f8a02cc15a8034848f05c412344e993c60ef456c859e89a30124260c90d1bad10ee21d888b098110ee21d877711521ff4048888c887721dc26042478876167a05cc21d03d501ce03980b9048d133628e884d13ce1fac4be8878849b28ec4bd824c898f045c08a8534897312144f6847f145912c651c841906be0fa2256c8cf08f10d9626f897306c907660f681d9079d00264b7800884e722bc13944a984d20f92004c8bb001112864b38a3a890b12144f78a3688ef174412e861b11b911d651980c501b60c443f585c488e3127c3558a2c88a70cf41a142818502318c0448259187e29f4632415782ae28ea08cc63d0231113e4cb8a3a85770aec51944398fda153a179c16f0eb10ade1af82f281430adc05042ab856e0aaa11dc23b14750e6e21c8a38840b248451541e9840a07a20f7c1ef145902063f3808086d30e6c515411186d204421f2c3e51471102e2058a3a825304a4519432b865628ba21fc6e9147110be51d842f087d11362278a3a8077259401d40e786ae039a222c59d145d103e3fb880487eb171c51d43d38fda142211cc2391b990ef644c8a3a877709a448543a5946a388c3054367947211bc53c83ea86b70d6c0478a2886b7221c1b3835b147628bc32e865b0db9032e0658a3286b7221c1b383a5145a05bc51783151452023404587750eee0f641ad43a7833a11e21d2ca2f110e0e942e88a2e874b28a443888668397072c51d438b93da1e52113c2270b2d0d6e51d835b14690d9e048836714510dfe09d846e86fb26bc51d437393c6210a1b3c08f010e28bc25c85ca804f034401385b086c728ec49e870686c328dc1dd8a77076d0d463e684f6868f22cc25f433b81f611a445088fc85e711f44c742399b9e00fc11c42198e820e3c3dd87d5052d00d601a8290819f28cc112805c8197086417940c98196033c06484bc86731614349405594660c8c02a82f2866f28e41fb83530b610ca6241879c863b28c41fb882885c31dac46c42c590a6216452342bf92e6238a15ec53f1b490aae050892e855322a41d241cf837a06fc0e782bd058a082a018ca310802006400d803085470114036429d945e1b8c20e42898de61bfc21140f583ce12cc01e80f5032909ce3b5832884e32814224426b99221954656862a84af045c2da84fe8493089417d40a1851a120462c894919260afc27980a0848b0d8c1b08182846f28e409583f90dd108d62e88256845f28ec22c834d0881084651686fb0e99080e64f880e83fb22cc28d884483f70d641a985a283eb014c0db4095812a081a0f9ca2b179a030c22841eb8b0a080a0f4c6a30d11078e51c834b08320fa20efcd510e71072e329859e837728ec4f188c482c71d3c484414f8b1228ea0a2c74f11661ee2055c5150e890286146848118b2252417384a111de3224164826b120a13ea04fc091011e0f3a033c1650e5100e613a8a290142027c01c80671476024432486e08143021c5154039945200e40438a2a81031dac49f40399452020404f8a3b146a019c01c814506b20d54550858d145a02ac040809f1476278c05040ab94620a4c193808d05660ab42c280a503f6014c3f589e30ade1664055846d02c2082c031807f109e1d3c24640a1813e28ec033814506b2111404087eb014105160a28a31146a0fdc21083ea828b027c0408a3b13c6027c0408a3b0fd6028404f809100ce020451d87eb135e08d4280819e816b058401e4081945228d451b834b084202041f3809f147602d451a81bb146e0d2c073818307ee28c4000850107b102062108081146a28dc1a583ea810306ec24f809100ce027c51d808f03e6327c644812b187e09640448c951956330430786291992252c1718137016a197432d8081146a28dc1a5853f1b72039c2038e351cfa10841fb8a311aa207741a08de10a660b546d18e23051a072a05ac09100ce023c37e85ca810328d40ed809100ce027c51d81bb011e07cc51b834b022a07f421088b5066e) (q (ReplayFast.packedGroup 6 0x6b438283ae835b095c04b8a2b038a0d7c0d681c992e6137c46987490926278c45986170f46072414d85910e5618620e2c1c514510ede1fc82a6838b021c51588b3146a25cc51584df0e920edc4698953071e1eec0688a31021217545148a2b09be25cc0478a2f01221bf41e786db0d6a1bac4368a2b09be048408d84e7084a0712260ca2f0c921a321dbc36d0002060c5144199833213021d9ca3707662a9c1db464b945622b42a684b18df6192a074ca2b09be03a4258463184d218c23aac88f10c90bc6518820b05e200be193802e8e9b161c4bc857a83eb11340fa474b9bb237143a2c94d0e0614ec6b745838dfa17442c146f18b0e24d20e7ca390d1611e2057c0af039e28c21ccca3506960e62146c28d12921bc445882e6824b22a409245938122164a017c02f05291ce6191805c8e6325243ab815c8e5f28cc02e8469043a01dc07981828e5311a44534361946e105c1b042af8a360aba38bc1690a4516062c0872a8b1b161c4a4450b8d521952225c47d02de112a020c8b30081132e64e857a849f28e4200850a82bb093c4a486f1116225e2093c12702ba31442c6815d1162162c6648087179612a461f86e70ba2093c4a486d70122132a0aec087179612a462c87290e2e2524378815d0e611c5e043858b19922f2c25487290e2e1a0c30e865f1296075c3978c3f12f2161c49a4731987e25e2397c58d024d1ca62c58cc9010e2f2c2548a2b0e321b5c32186e70122168a38cc4a90bf11c5e0438bcb09521aa438b8c51024e021c5e584a90d52163438a471798b225243788979187e05742fc4715987e161c4d345f18c1e17c236bc6830d52187432a86d681c712a407147039b161db237fcd8b0f4915ae6c5856a8ba736243d245c98ba6172237bc5d31ae90d061a085c88de70d046ba46e1997e24ba140c28119291b061408c9680170a04005408981123252354c089192d1a0e044800a88d71f74235448f8fba123a22ac7dd19250a36146845489030a34240424f849e115227ac3fb08360faa050c0a109e9077650281dc8cf3005433c4321864228ea30fc61f147118ae45a862a887710ec51d44f98dba13e20bac0c102e910e63b584388c7f1aa451740eb826603aa2ecc683145d15fe2bf8a388a4f149c51c45a78bb228ea2b0c1ed0ac114e60b585388a3b204c51b42f3869a0bca24cc4991455128e008863e848f0d6412341d9801e147203ec09103b101ce03e8072824f021c5e5824f090228ac048858b0dc228ec13e8d530d82169c37e85010bf230fc48180010ed2060c0938989094628da360c0871796093c24080890b1633244c286c08ddf16e464f40e9824203a2374c76b0fad1b5618284628d831b0436a46e581ce0f92370c6e1011e28bc2e886e70dfa027a370c087145517c630e85f08dab197c36a894a8daf252c32f45f18be2197a36acc970ca909f613e8089051a1202362ca2d193e127c314427d811e09f201bc03701f6052a254c24f09010f9651982d5019d09f666483db0d821b1414684810b4e17e461f827d147623a451a427d947209a430584a907ca106c51b85b504f91b3e5168c9f093e167a364ca2d193a15042cf46c5993e28b4005849f0c511b060058c970c391aee51982cd019d1aae51b834b047d0dce3a78372889b11b422c844c8593176c16446a98bb614ba164c6fd06c9080e164820283bf077c51843a59c46198c435873107490e2620d841907110b96550802b0b09059e0b382e48d4f0eac52389690f851a8e0c0879a8d4305bc0b0412581fe049234fc9731172097410642a3946a28c45198225059a0a8a101c9ab040500ae51882250055003600a800d127a07d20ccc52b0331092e4b9824a8d27028c1cb467382de1d9207ec0fd00c219cc40b40078dde001a248ca2b008e2582215c7e909210f9651c841907c909ce51d87eb13ce1132083c54d140a09ca075c0eb020e0db421546898a9e02441e746838a9a168a2bfc3f9025615fa260cda50a56130233cc183145103fe07f87b8847b0d2c13c8217047919ae51686430df61aea328c0871451149e20c85268c83201c51d437f86fe28e2225c45d06be112a286c947122614ec28640cb819628ca197c7e10911033e519832f019d16be51980cb12790c0651687050b5e0c0212fca2b115a097a04cc0150026026231fca35002a086c495463592b2169a315c5251075187e2c284ae8c370cfc51d461781a209d44c445a591722b242d2442f890a278c2174615947209a43ec41c38d4e070c51641c794761fac0e3444f947228ec51a8353089d12d626a81670969032e19780ca8c1b023c517460b82560bf41fc8a348c0b28c40198401064e09a429e429d945e0f6414e45f998a2161c2e245f184d6252a2f2c47d10c507f642681fc86431a7c1904227844e08e2162c2c51b9908fe51b823f07860d822ecc459069a17ca2e4c6350c8214ec6b944b18eba28aa0eaccc103aa32aa173c28d05cd128e51c8401096107a63e587c903d2128c34445c784f209ec49e4503868219346b984430a0514ce34585328b8b31644a44177929605dc66445bd8c0a28ba2ddc46902c109be518826f005502e651980b900b916de20d84190ba2185a2d9c4df117625dc1c745a3945e1bf4245459f995633022cec8fb106d16666b3853712a1097e515870504bd01ee2e8807a8b1b) (ReplayFast.packedGroup 6 0x1a0c31486a90d9218cc51a8a37069a14fc24283090e1e1f7c3268443074a253446f81770a8e19bc338866d0b8621242b1442d945a166c34c88c102b610b2078ca371cfe28b42a08c9d0d0618a451a86a90d9218cc3268443074a253446f81770b4d039645986e70a4a1bec02084f30e8e0834072849101e216542fe43079cfe37846dc83a480b728cc02d883d060e129a2c6cdcd1b9e165c42c84aa81c7038c4a4457f8886198a2b4c8b3071d078e46781e28ac7230408186768a7b22cc3e041c79476279c0e345399ab616646d645078a9a1bec2e5445391521dac229450389b2089a249ca31044a09ba202c4d907a909966a88a311ace14dc4ba407b8b5601ea10dc26504350a3e6b3841f0925086e019840504360a3a0e1ccb5038632ca26cc0c5018e1f7a258c01900361d5224bc55b0ac61afa249c94d13520c7a21eca3908320d2c2bf40999472061409a8099039d10de519817b05a616ba219c4d90605075629e869082ef1aa40ea8176884f12c4515442582220b6434584ac8217031c06f810a85e70c6c17944159476278c46344038a1a36b21f9cc590e610fc651689ed0b590f760b8864902f1059e51b857f12e628dc19f816707110f5e0ad87088377327c0dd8a2c856728c413082b3005d0ebe28586d71296140a100c201122d0e5e04a8a2a871b36944a6438b928e1bfa1bfc2650d65077e20f81de863f356c18f41ad946a0d4c51883f704d206b20ddc93503750d1e49a895c863f1bdc3a242e99ab6222437b874a856b28e41a985a88563109c729849680d728b400c806a849311a41244257946a12f41cc4235945a327c24f83d6844728cc3868485071907ce33386690d0d077e4a687b50e05071624f87228377329c09dc49f066504b651b84170d5504961ac834b037504163bc8222815f134c19240a1945e1534143409d80be1d4a01eca390026003c096861e803f008400f801903da1b9c01e8a28813728e42108366812f356c3794093947624f4205407383ce03ec1fc805582560562027c54f0122122a024c055012e33240578a310ed2388c3a388031b7214dc6a8809d146e0d7c6b38001017e116404987250a7e05d44cc898d1452026c21b82cd05b2368c5dd848100e631440e28c5903e628ac2c680c30d521bc40eb894b11be25346e28dd90092013c51684cd067a0ffc45980871455026e04e8a3705e628b44018747035e021c51540499c6a28dc203853f1b720b346d18a310a6e359c6a88bbb09021a0c0e28bcd18b21634354861d07b619342218661057219f4729835f03be30fc2c382ab1ab635bc4a38dad1b82375404d88351c76392c27083f1053e109c24b87911c4e01246f08891024a13d4082409380aa1d1c40180af14621da404e8a3714660adc51689e714520d1c2c8833d07fd01ce088868b074d015604b8a2f015e28c404e8a3700e608a43928a33056e28b40cc8a33056e28b43298457059a0444049868b00aa28a2039c803015e28c43b487470bd626744d18999012e027451b8001056228bc51b82d904ae127c1668a330a7e368c16c8433086e18bc5178e231b7228c451b835f009e12b462881df187e17440cc807900e6137c24685b3088a19d4425823480e728ac5e684a90d06394c6648a310a6e354451b84071c6a359c64f86c507b6193422186610a16252c46f894d1b8a376415c867d00e60fe461f8a291776030c05084030275095e51682570d1612b40cc42b1933a268c1798a2d145e1be404885ca85471ce451940938222000425682f30422024c51542578222066211ac8471179077e1fc8381056106662e887628277356c0ef88410a2236b40cc809b05d220d47138e3b0f221e4c3be40739ca6332451885371aa228dc2038e351ace0ac40988c3f12f224d465383331ab635bc4a38dad1b82375404d88351c76392c27083f1053e109c24b87911c4e0ba428881df14522eec0618402809f28dc345853901e60f740278073072d025e0578a310ed21d1c04e8a37000204ec4018747035e025c515413b945a08d41af84df11661a9417982d902760dfc29c868a846b28ac0428a2883931b9c11a41c5856a1f3448f41af91661e5a070c3fb03c502be0578985145102be22c809d146e0d7c51480af04d2042400080e10096060a057c09d146e0d7c13481090baa057c20a841b11d228b423e8001044a28cc0e2843d05b204ec3a38a2f14520c9c0ed80af010e28a2057ca2b09be22cc37e886d12660e3c45c8311022e02bc0d78392838b027451b835f145a11f433941ad946228d45198457063e0a8a060c8b307150276514809d146203042b48a35081e28cc166832300b9030605b80c10791027651a88e9013905fe6ae8506816326544cd8444813b027451580871451027604e8a2f038a0d7c4b984df0dfa02c43898a310ba21a3c3098a2d123605fc4d285e51466137c26788b9123d05fe4b98a2f0dfa137c2e8861312360244267825b134222e45148a35123e1aea058c97309be0274517816f145a1744310409d92e6025c51584df039202740b8817f016228b455d85b5075d02760e2835f013a1fac4318a32813b025c51588b3035a07dc4b980971456137c0e287490f760ebc2ba891b0f52027408d41c9838a0d7c23e83a9145a16d440181c8835b025c51581ad00d222cc1f941ad92e6025c51584df04ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1fac32488b30dce037c2cd88c10ac617ec31b8639084620fc11880ab075613b42e085590aa61afa081c33d123e1d6c08185950f6502fe5008a33138e1fac094803b0a0222cc3738a3708320d2c242899313b60dd40d38751078e02fc181859506ee23040ad8119067a118c188820d15be178a09ac66f0b8503c61d884830e35019e51c8a3708320d2c0338a3b147228dc1a5827904f6055c0f1832080cf06141f5405b945a14943218a39146a28dc51988b31b4610641a586bd146204d429383e101a21e7c02d87eb138e08444f381290e69016e5168067146a28e451b834b0d7a10f40788a0113f6016a078ca39146a28dc21e8039026a149c1a586bd08320f84068879f146214dc6a88a2d0a4a1bec32188b31ace14fc61f82590dce394c6f08a3b030e1b4c6dc842d051a03c40bb84850fde22fa033c1c7147228d451b843d007204d4293834b0d7a10641f080d10f3e09ec13c8a310a6e354437d86431ace14fc61f82591ca637840c382831b72019c3f7828d02ed019e5168525116628dc03384850b4d04d651a8a39146e0d2c35e8a2d0df6190c21e80390dce04d42ea8187088a0cac500805a8303359c32689a90681055e51b8419069628ec0c08156830b28e451b8419069628ec294810506f2112206ac087145500fe51c8a37007e28d41a5834f147209d4045839a807f023c51b803f14720bdc21886e70ba21112063c7470f2d01165188d510a7100fe6b38a39146e28d421e8c3f04b2101c1a58e351ca6378471181850d7a28044fd8a311aa214dc01f801b003a161c39b80450a7e06946dc82f7018e327c04782b7010e127c664807917960dec1ed80d50c9a252c46f89ad0cc221ac33e8307053e0bbc2708e4b11ee222439985d30b32356c0dd8bbb05410bde0438a2a834b28d451c834b0d7a10f402d80871455011601f801b003a1cdc0018a35147228dc1a586bd146214dc6a88d67087a30fc12c84071c6a394c6f08e231b4a01146dc808f056e021c66480790d520ca41ed864d088603544a5826506fe21ac33e8307053e0bbc2708e4b11ee222439981c90b2d035612c86a91796075c5dd80d4808b0114459803f000628d451c8a37030a10c41918a2d04221bec4f385250e2208343a0805f1076069442b82d105ed01160438a2a807f28d451c8a3706961af451885371aa206144fd8a011ace10f461f8259080e106471a8e531bc2388c01f80450fd6016c29f88b3022a36e40638c9f011e0adc043849f19922f2c1bd83db02ba1934285894b11be26b4330886b0cfa0c1c14f82ef09c2392c47b88890e66174c2cc8d5b0666329c0e483b3187e03642bb8bbb01a90ece188891f090a0dd41dc8751078e0abc19e89270419031e51a843d099a021c06343af8bfe3922176c2ed0cfd0e9e41a867e874b20d471e43959b8e376a1bfcdc50cc90dee34186288663183c31443298d061872005c00b0c390c26307861c860f39f434242ef9cfa181a14dce7f0d09094673f8608847339fc303422f940a28ea113ca670e5d077e1d38a3882eb04ac1984147876e28d2092c3530249027604e8a32805f00bc518410b802619e2082c4ad147102fe05f817481f30b2c1bf40b3816628b2075c17b01d5039606a846a81c3077c14740d5851a1152063c52513ce0f4c4e387eb0dce06bc41e8747103e1b6408580e480b70f4c45987eb0c9228c43738a2d0422279c37d85250936155438885ef0d3a1cd426a84c9023213dc12a895b0ae2051c3d94045810e28aa01fc08f01f203844fd8a01146a28e451b834b0d7a28c421e86e70832016c08a8045044e1f3401f4045946a28e451b805b1b72332407080f9008a39f41a586bd1462369429b8d67177628d451c8a3706961af46a8843d187e096434184071c6a394c6f08e23051a1aa41d7854104a2076c2348087179611545f18be110d2035c06a84bd020a069c1f7832880b7332451a80e101f2011473e8da513f628043248a39146e0d2c35e8a310a6e35446b3843d187e096434186e70832394c6f08a2d193a08442a089e70df61494314849b098e0f6c32684431b7200fc1d2826512961b2403c86a8807f22cc51a8a39069600fc11380c7097a135414d80d10a2d011651b8a3906961af4518850106461064024899513420b3422b805b0a521a8c25e83eb06f6011202dca37145a0bbc292811700b612f40d78751076503e60438a2a818f089c2648a35069637346e7803f044e08e442984bd018e16342fb80f907f60e52070ca35147228dc1a586bd146214dc6a88d67087a30fc12c86e70832394c6f08a3b1cfe06145198da30a7e08bc1838701026a1b4c36886cb04f609e41f480e11b720a0c0ab8a2d0a4a0a3418480f0860f28d451b83f5030f332429f8a35147228dc1a586bd087a30fc12c8e53051a359c51885371aa21a0c5168541193a18a41ed864d0d52061a117ca35147228dc1a586bd087a30fc12c86831ca628ac5e6815d0d5208bc0428cc8845f187451885371aa2359c51b8a3507b619341fa818788861b244a58265060d061651d8a37147228d419182cd11b610c42148187026a06120c3ca2d045e1bec048868c830b061c0c281ce845f28ec51c8a2b0b8e241a0bbce7f145a150464e86830c5228dc51a86a90d9218cc3268443074a253446f8177045d0c266d1842d145a150464e8c3f04b2) (ReplayFast.packedGroup 6 0x327c51683030275079626486250e4e079218cc97905490c4e51588af130d079626481e484cf1c1413343078f0e121421786d4857f25cc14182be86071c646288c3f0b0e25e449643018a7e233217fc035067d0bde252862a82130d4c08440ed826203b2172cd67083e0a6a16fc88909d60bda031c1ef1b821ccc435886f1302014417280631c66101c51a428b92aa1a040fc82df05150bde6e0886f086a0b92176c21b05dd018e176806285cb255434081f9053e0b7e17782231c461e02031c1f90436018a16ece23075d0b4644482cf91ee086a005c28100150af6360800a855b08c436042a5868e04ec26586e08543076410542498e66055c29f824881d328ac45980e88537359c0f181e913521e2a12acd671202095214cc17f0805075e29f81d6852f101c719878084e7157c1394283892a2acc12e42738ab60d2212ac38b135206ea128c4eb1352100a124cda509d508c638c84a907e508b67268250844739342df421b9c9616fa108ce291c7108066ae86f683f7394c14d41f99ca60c1a0fbce5309e107c64d6837e83df110c1bf41e9935a19820f1c56b0cc1075e2b58662838f24d40eb41bb8a1a1bfa0d7c50d1b5d069e1ac83e2826704cc51d40e581ca07c20b3c167147104d609a8a3a834b278c25c418f8a0e28ba038c0711451063610d8a3083030b8c0c04187929617c40c04185991221a43f0859c82ef28e41a586bc82eb188c31385808133026405540b383ee02ca0b3c41706960d9a0adc86f057a056a071c0e31471058e519834d08fa0f4436a415b8a5613420abc2990729055650085a082a71af41a58a38828b20542f540c79166200c063413989aa0d4209ac353089104ce1ec819e81a303445164115946a0fdc12b41038962140a07fc4b109d503c616a824881cb28c41fb826304420ab414b40e3826212ba06ac3590bc1034632b8300819325cc2ba40c189be125448f40bf83d20ffa055c4810bf1019e51d89e700cd01fe360865480cf1fac2bc403f94562f3406180e4804f0954106400780fe030401f854d14721f9c51a800714760b7c5028649020e0d6416e8139146228dc1fb826908320f9a003ca35007e01fc51c80c101aa28c44568353004e00e4055810700ce05543a7854d0102280c4fe88db0dce1f9c22f822301920d4c01380ab020e236c456803900ce05543f3845f04461d3c2a68081140627f40958175056a25cc11b827b062605143df852d0f961f241a2804107ae038c00380be8193034423f83f50b6212140b1810f07f6212c423897301921a9c0a283d70d8e1ab4003c557000d038e37a8201017e1e1a06ac8e9146902ae01c8353115a28b432186fb0e3e009c4748a31112203543a7866b07e202aa06aca2d11d228c408383530e3e28dc23c80d184f209ec189823a8183021c51540bf92461ac452340ad810e28aa03fc03f00fe02b40438a2a81731d3c060409982ba1d5c071407f946a28cc51d803f00fe026451c88db06a606b4516866b07ba27b438f81650cb21b0c30884528133021c515407f947628d451b8a33007e28e446d8429145a02640dc403f807e28e403f80390dce03441e98a35017e19244f187eb138e00240fd86bd01fe28c419f840f00760c0c36c85950b1e1d3c4f187eb03fa22cc2c4848d0e1a212c05c8119118102fe068803f147201fc01c8a35147623a43898a3080ff28d403f8a39146602fc16582cf033a196205fc07f146628d451c82750646196418c81370266022c0c182a5067102e6290843d0e9e278c51c897302ce15a42f384d5072101fe068803f147202fc51a8a3311b601fc1ac88d311aa03fc06a407f81e20344459803f0e9e28e405f8a351466236c4f180b905a20cd416582cf0a42067403f83e10a02106c20c83890ad212d42f340b9947202fc51a8a330646022c04680b881ff140435e8a3081e328e401f861701a103564598785081903460438a2a819307e42cd836f118102fe01f85ed010e28aa055c4ef0e76137407f407f94620b9435e406385de0a7a02dc681074e101c71940519c4e0e9201fc03f01aa016c51a86e700ce192403185d1147228d451b843d007e28cc028852706961af420c83e101a21e7c51880d500b6019c4e387eb025222cc05f81c90e19018e2e8808f0889014651a803f01aa016c0338a01147228dc1a586bd146228cc4e387eb025210f420c85d5017e040c51a8a39146e10f401f80d500b60d2c35e8a3100ce175405f81331402034413c868b00a228e451a8a37007e035402d834b08fa233c339405180a228d451b843d0baa28e41a586bd146200fc51980d500b6019c4e3827313ce149437d803b0fd6192428088b30dce06bc43c83cb0e8e212c181859502a6230434b81190d35014651a8a37087a175451c813706961af4518803f1466035402d8067138e1fac094803b0072140408a88b30dce10640288a35146e10f42ea8a39026e0d2c35e8a31007e28cc06a805b00ce00ec3f58649022a00e445986e70832166c46081db014a063c0c686370c72108c055883f108608b43e48069092e1d4428b81ef01e1014619e891f00061354264853d0a2e15c43a8874707820f0c1df83c7097a256c1d883030966018c02881db014a120c2ca82ff0192230435b807f0c7a08b442781350155040e2e683eb0baa1fac51883d30dce040c2ea803b138e)) (q (ReplayFast.packedGroup 6 0x3ae51487fd02b2193c51680eb0fce28ca0acc8550ffa05c4400820f02b228ec22e86cd112905663f38a3281d703ac51d4147977611420a1c535010e28a209ac0fb0e5103ae0b7870710c2022c25d40a3839a160a040ca29000e079c0958081147628d407d83f908b20d4c0ac8123014604d418d80eb054104d60408a3b146a028c1a982370475028e0468a2881030204516865313ce028c515864b115a1bec0a140a3810e28a2040ca29011e028c0b5816d02de28ec51a8135146a28a400380fb0e5228cc051816f147628140b5816d0d1605c404084390aa210ec2e78a36826b148c0c6839681470c5c09a8a2903ce04ac51a80a301f60fe421e8691029616c451b8029017d04d6514800711e228d2051ca3507f228a400e8021014628dc0778257042e060a051c0a3145228d41aa83570305028e5148605101a028c51d8a3502462814282865b08d228cc2078342824728d41fc80fb0d261d8205fca29101a28d41ac83530b0a28ec0b68a0513c61ff427481f4813715bc0c8846d02e215e203ac7eb123d005e3fe8a3a802b099c51d84a304ce28ec008801509760a3c5178367140627f4518801704ce28ec008801509760a3c51783670836026c20b8a37146a0f7c0a384590ba2069403a84a104e205c451686f90b6a048a00bc8a90ed6004400a8a3b0976005c18d8253090a28d41ef845909420e7c09a8171146e28b427e874f017d048e39e876702461572133ca29140a023c5174143945a1ff4292814283a725cc51584df0dfa14542c140d3908e22941a4409f88b2314461f89791912098c2c38299046a080c5f18be10afa034c0e988f5013e32743508c5112f2098c2c38299046a080c1338956851f023c514428380721832067c0cf04d20fdc318813d0b4a0c820e5ca3b13ce072a0c3c26b030d001e0038a2884c70574628858706310846519821d0545070e0e184710e7506e66b381b883ff28e45148a37048a11ca0fbc587054907ce5178a05031d06d614686b9125a32240da82e68373354432682de836b001c628400d88b20032051c3df0146051a0d4c21104460b741584007811e001c517417586a612820b1c459026904ee0478a2f010e04ec51584df145a02441b4413b80ca021c5158713146e058c043813a82c70fd451a413b811e28bc51586fd0689028610d8297044500f601e808f037228b201eca39146a0d4c0d48171036a1f9c0ba808f145e001c2e880651122021c3248a2b0dfa22b413a88db027600f403f81c909a60c1a01ec08f145e01940438a2b02ea06a40b88649036a28d446d813b0fce07dc0b8839d00ca023c51785d10142280c4fe8ad700021c9421581f3108e058c01e818283ef152c323413b946e090c09d41b5946a023c51781a90c92236c51941b3945e1bf42e884128353023c0438a2f14561bf42a6868c82eb023c51780871456001c19e8a3708fa0d7c0ba8315133d05d6517854d0dfa1a320b1c8c10812217c0ba4049809228d209dc5d1039228cc51a8891146e105c1a9827502c617340f2410992020422093c0e10a762532084c38b0a8606ea058c1e90f6a078a04fcc51065501fe1c082b480cb023c517806514761b9c2e8808714561bf404f4065811e28bc03286f90c861b9c048848a80cb01fc0328347146228e4131837705ae060a03fc08f145e001c0d986fd1c4628d46dc8d531462049c6648c51187e09642c385c500fe252c1a085d11472019413183470c0204240af8a371c66106c26982830b2e02c46d181d10352378404382b310d62f2c1ea867d02760c7c399888911ee086c0fb829f0472024426041a994660c4451783d30fde28e41a986e70b7a1764456845f02e219143c3820d090a0c1443a848703520ce2058ca3506a628c41fb8493016106ce0438a2a81630ed402582d280cb023c51786e700ca190c37c804e80cb28c451c808f145e001c1a38379036628d41fb8269027a14246288c3f04b2161c2e28e230ba20b34519853f1b4636e416d8de1024e354c6648a2d00fe252c1a081d110d601945188a39011e28bc0038347146a0fdc134813d0dce17441668a3305b606d437e88b3016221b445c88be836b021c515406580ca1bf443688b9123e121423f406598a230fc12c85870b8a01fc4a58a3906a6359c6a98a2b179a04ec3c5828f0e662224035835110de370403284eb1c6612c426c88f707aa016c1b741b385ae28e4518826906ee060a035ca371c6a101c1ba4065945a11f451884eb1af635f416182c702de06d422d85f300ca01ac0ff81b286f30c541a3437794720db426143758cfa23dc1b7c1fb06dd0bb60fc82ec856307dc1584347811e28bc1a38a2d0df2190c048868c85630ac414f43479472023c5178a31068e18c451586fd0122130422742ed85da0a7a1a3c34714710dbe10d8239053d0d46028805b03f60a7c11c821b0446390c1d18780868f0d1c51a8a3b06a61164224434d8bba21ea1a3c08f145e28143738592868b023c51785d10dce027a130ca31064e00cc13088fe868722443fe882f0dd1050e0a183cc85bf1e2c518853703a2099439982de815f174437e80ae8213042451c433d9456153423240278ae6009a19cc8ad09be25cc3a786dd0f890cd628d84e30725032645784df12a61f943a187af0686032408d432b987e1d32190c8a912290c0e31288ca8277) (q (ReplayFast.packedGroup 6 0x25c4f187eb0e9e07f426f86fd12e601ec3ef801f145228c413e83410cb6197456e8e23146a14fc0bf838b03ae0a6418082b901b6278c3f5874f03fa137c37e897300f628e401c80ae81b7359c298850f1bc2034e295867b0602260414580511c66016c20382ec81a3146c06940a388460dca01bc269064e0fdc0f3812b006603dc478803680f7036c06f807a812b28b45158519012a17ba00fc01f1471027e6dc853f1261027610e809c813328ac44f8a2c80db2eec04c403d81a2011a00fc01f010e28a200fc091003e16e45164011822e1472007c00f0022060a00fc09f14560a3c51786fd007a28d4048816f08b2174400f83ce807b028c03680e3146a001c04f8a2b145200f451b828f145e024438986fd05060f3c51982cd00be089a071c03d146e0a3c5178091013e28ac05180e313c6039447686fd09a603b406d869e81db28ac106851b1166050441f40e593422694297406d8146027c515803d146e278c51a835314520a3c5178a3100ca06b41fb8269064e1fac22c86a100da08841058003123e057c35e841b10d9028e14785d1145d027e0438a2880ef07042b7406180f2314466482e70549012651786530df2096a01eca351452021c024824314560a3c517803d0c921b9c04885a2807b02441478a2f14561bf401e89911316172a01ec04906be105c514845902de05841478a2f14560adc51980390dfa17441e7801f01ca1d5423e876501da37845dd853f1b46127c6dc8cc9007a11640b7828f145e28ac37e85d1079e038c413880700c2278c4038a2b00ee196c15f407794662b7c51586fd09a6278c22c80fd057d0186030807701e6060a01ece35047e1cdc5e58c3f02ba12a43548c8904d6252c2f882630b9207446288587040608044a68733111210d451586011aa2027c6e0886f12aa00f417585110dde0a12030c10d1466018425b88d708ea226c424884b014504364f1897102a903f61ae830f01fa06aa072ca31064e0392076c28f145e28a40488a05061606cc1c280150cba007c0ee80e481d71cac2db4095827e1262024c28f145e28a4046808714561bf426f8095083628d428482f314620854280804881c726744d1852e812b0a3c51780951452021c51586fd0ba2137c18184cf056e28cc3f580e3051e28bc04a8a29010e28ac37e85d109be0adc5198303099e1fac4cd891e81c7253c4ca891e809328ac1478a2f11660124064c0470ace082205fc08b145102560b7847d06be28d43b280e7119e0b640e74081947628cc21b870680d728ec0358a3104d20cdc51a406b862a28ec0408a3706be01ac13d8279047628d2035c0071476183418a8081146e02541af828f001a01ac51d8081146e0d7c3068315012a094c23e84850122102c0b88087017d01ae51980390b6201ac4748a3480d733243b588a904a6121451d8a3708fa28b464e8a331b46224429f8d671b7214dc61f8259191202241948d510f3e0f6c2fa81c30c9a167c0e8894b04ca1ccc31d8d51146614fc6d18a371476094c23e8c9d1b7214dc6648c3f036a0ccc3c584eb1b82260421a8a3500d6388a05fca2d145605940d1409594760d7c129847d145a220c3f387ff0ff628cc36c840b02e2219a040ca35062a28ec147835302c61a542508a2d02e205f404088830fce063c10880951455020651d831502c628b405c8087145501fe51d833f077901be0b5819680870b54108403d8d0206a2018c14510850036006862d145100360218a31080200f40378a37001a0d6413b400d9452010c0328605007a28c4193803100fe05c40068a3b0ca628b407a846d00de28dc2598a0501d6050c03488e503620434105819b11a101fe0378a37008600f45148a31064e00c403284010c0a003451d8a0502da28ac37e854d01d60c5c2ef87b106b2072c2b68a2d08da1c5c07a406f9452010c03281e71462100418b832700660a4401e80310c0a003451d816d14561bf451a808d031a174403781710ca628b447c80bf11e2014c17880ed040d01be07d81e7140a15342ef84130a0a1f440b9806e808700f418b8a2900fe05b4515854d001a28ec5028a29011e005437e804311a617442a58850808705b4515854d001a28ec5028a29011e00540a18043146614840ee407f946e091420b8366808703ac0068a3b140a072c516816d14561534514808d0116079c18b805f146a16140e6403d807a003451d8a05010205b451586fd0a9a28a40478245002a28dc1ad80c8807b05b451581430a4202040b68a2b0dfa153418988af007a0d340068a3b140a0c5c021803d02da28ac04084df0dfa133c2ed86e30dba0aa2021c2e11462010c3ba812f0539010e51584df115e1ef43dc81a1023500f618b841b06cd005632d863e801b02040b68a2b0dfa15340a18317051e0034189801502da28ac040800d0a9a0d7c2328a36802b148400a84df115e1bf42a6803d09be176c37186dd055100f62728881110e1b740a4825a802b106c1b3400d945200f40f3828f02da28ac37e854d01d60c5c51a83df07f21164006835301f617441538229002a28d418b807e802b0054209865313220f3c0b88a2d00ee010c2b2882d04c100561a984a10ba205c412d801501c507361fc833b0dbe023c143416d810e28a204dc1bf00b2026a0acc40f026503ae514808701d628ac37e8883110a0a3c301863f10a9) (ReplayFast.packedGroup 6 0x16e40678a34813b28b40d58a34813328a422e82cd051e112c1af818f145a05c437c83fd0f5a174404e876f012204e404c409d877602442dc407b8b0a144c07c814c80eb0cb403a405b865a28a420a844d0139014e5148053146a28e402d808d0b09016e35e8a3480b328a40438a2a805b0cb44398a35089a28e430b81a6805301640168a29146a05d404e8053005101660168a29146a28e41ab8182805b28d451c83f9087d00a651a8a3907f203ec0f38059024604c401486910ca20772014c14b005a00a405280f4806321cc19688a9098a00c4446881100f501467118a3500a2016c05081ac80c3161c03041e58a7e258a0dbc31f0afd02c60bd853b016105ee6dc817a813b03ec0f388a1036d016602c809c83bb28ac37e84df059222cc28080c883b3021c51541cf8a7e15fa039ca2900e628d208fca2b0ba214d408f841c838b2224115801e82b737040ad40c9819228aa0c8c38b049105ee0f481f10a7e0e320b6c3f704d20faa00fce23146a28dc71a8407003d057e6d28db903dd03b661f82e6817f28b464f81c4814f1ae405340a994660b2c10840a792be161c2bd409d837e0642040c087145101c617b82f480ab21ac053401f8cfa02fa003ca29146a027407282d905ae05ec514809d000e28d407282d901da28ac1a98459003e020c0f383f901f6015418d81d900e2057a00fca35000e027407284251c6636e41a9816d1b4628cc29f81dd0a6e02a401c8d6701020a3c6648c89145201ac16c80ed039a1d3c1c38de1187e02e44a582650e6622245dd8db90a7e35446448bcd0952022418483db0c9a07441158c3f007e007a0bdca2d011a07aa0afc1230415007e711801e813b28d4514817b02de28b404e8809010e28aa04eca2914660c8c166809d0305038e514808b14520b3422e800f02bd029e33e80a6817f0b3c0d6408183ba28a405480bf039e28ac04684bb010200e4071816f101228b20eeca29146202fc0e78a2b011a12ec04080db02de202451641cf810e28a2065c0871451007e47b805b003e06b4199832f0435029e16881ac8027004c166845d02f6057a026c20f1462029c519804d14520b3422e84370196073c009815f1471073e0c18a28809b28e451481cf0bba1bf42a48a31041e029c2c5813f03da0194519805f011628d42c283e50326013428941cf945e023c514413b827628a20d6c1cf035a07e20e4ca29068a28ea0e1ca2b066a28ea0d9c2bb00c906c623180648353104451c4015945e005451d4139810e28a2058c0b10535036e06d8a28826707940324129839606a208ec12900c904660e58821147504260e5868c816f042412a40af83920192054c60d1451029e053862d1451029e51c8a31015e28a405480b7014e092c516816f01b502be26d89730bba1bf4267832d10e61d3c0fe80ae80ff136c439874f11660464280807f1471046637e85dd12e60c3426787bb023a070a078c32700be03c203fca31023228a2018c74f10e60cb401a81b3026601fc3ba8030823328d435e835506ae060a013c8b30e9e036426a84c902320e3c09c8969004d007e71188f71462354429b878b09d6027c3c081b1053e088c00f41198232228c25541d79452021c04885b8839f007c14f41cd85b619020e5c08f145101960328a28803f0bbc00f823881b7007c06d40ed803e03b2072c01f01c9038e00f80e2806f00dc51d40a3814628ea01ec03d1475020600f808080d7007c035407580ea28ea0e1c7a1147501260248a3a82b3056451d41c193ce28ea0b1c01f02c506d60f98a3a83670bfc51d41b1803e08b20d6c01f03f5031e0638a3a8127007c04941ab803e236a0d4c4c11475068e3448a3a83430dcc51d419b853a28ea083c1071475065e1238a3a831f007c126407d80fa28ea004c009147500d601a8a3a831b007c1b1403b807628ea0c5c1dd147505e600f823a82eb103c51d4173803e0fd20b6c01f02f1058600f847e82bf007c44a415590f228ea0a4c01f0d5d051635a8a3a8287007c2234141879228ea09fc3cf147504be32e8a3a82371fcc51d411793f628ea086ca01147503f656e8a3a81ef196c51d40ed947620245198707001e12ea06dc0db146a03960ba8a3a81b728ec134828f145e0b6c1668a3301be28d422c83f706a623a40af84470dbe106c24280db146e1d3c42185911092160c0438a2a8173096404486cf04d602e431a40e381ca038c51d84591469039651d836b06da060a071ca3b088e110406f80e512e628dc23e8a2d0ca2038a072ca3b059a28cc16c82d705b612141478a2f0ba209a412780db146e1d3c23d88430b22135c424884b0622211c39585ab0bd224e40c58a35118223a4375847681c702442dc40df916612fa06dc2cd14660b6c242828f145e11f40828a2d0b4a06642fa40978902142c36780ab0112001c644407b947619743fc837c806f278c3f5874f03fa22cc26f8973146228a451c82690dfa194c5168649093e327c6448171146a153c03d8cc9006e28c4193831d0b7609fc05780390f7500de240809700ca28c405580370e29025e28586b90ebe0ccc04b88f501b600e405740db8a9e2eec26f86fd12e601ec2e889e30fd61d3c0fe88b3146204343298c9f145a19246448171146a28a43dd84e70f420dcc05780410f521f6c42580370aee22f461f848f04260f3a04bcda31aa6)))) (q (q (ReplayFast.packedGroup 6 0x2860548a288087007451480e71466022c02183e0813f36e40584099810e28a2042ca2906b203540fa8584810328a40438a2a8083010400e407f81c2015203bc12700a90086444802080ab00340e781e500a9000651c803900010086006802080eb003414c87df0a1e19ec028400180ea17444b9825d09a6000203aca29010e28aa032ca29026a0072030c00f1451010e09b80430339013e0228062809301dc00e403d991207da01aca29010a28aa006c00d1bc100c607f8928801b28a4006808f145d0076514808f003900be6dc8da3009607440e240258a7e36e40bf81bb03c601fa00eca29003a021c5154021813e014200fc075146900765148087145e28b40638a2d007a16e200bcbcd0e3100566dc817b03220152006ca35147200342e8809100ca0054516854f0091005651480351c4602440278c89002e31441408c3f04b2161c2e2826b0062019400a8da3004228c46a9827d0a7e153c6648061003a252c2e4831f053206dc0ab82b9003e26046dc8dc0803b174400e402180622244048809900ca1ba200ec04900b900565148015010e28aa00aca2906460204027805f0122174401880650dfa0784010801d11f2153c00a8025062e0344017401d806a28dc0188a39003a036451840819452174403280a101021bf44a740819452021c515407f83ca071201ac0310a9e024404c801700ca0204515811f03a6005401a80db0dba029c390405d8b0e322466480ed0469013e0328091019500c60188a2b010e28a2018ca2914660c8c0188a2900ca17440f0854d019628cc37e805f043a008a018c31500b9008e5148183129e05c40c9402182e205a42e540179452008c00b8a3101b228cc0108a39146a28b4073808d05aa08440c140239452021c5154021945200840438a2a804328a4052808f01ed005e51a8017145a029451c81250d79005e0328a3900420284027807f1456153451a801704d21b7424e8023006205dc51b402387ee03cc083820f00461e3417e84f8820f28a41fb8a33092603ce3728a2880ff021c5144021804201942e8858b08390086514808714550076010801d146a088408a407581e60d5c289405b84a2080409381568003000403a40418002016a01bc001065a01fc020852102b200dc0cf402d800200b2014c001005100c6000803080230004089801114750416000832c820700040ba40638002018a01ec0010079034e00080d281470004051409b8002026a00ac00100290126000804881fb00040e040f9800206e207bc001036903d600081c881d300040e140c78002031a033c00100cd0396000812881c700040d140dd8002068206dc00103350366000810681ab00040cb407d800201f2004c001001100d600080348077000401d40d18002062a067c00102a9032e0008118818b00040a740c180020512057c001028102b6000813e814f000430d40178002005a052c00107050286000812e813b000443940998002046a04ac001022d024e000810c80e3000407e4065800208ba027c00101ed012e5198da3063e0792003cdb9000d011e6448a2d193e127c05340138b163322003c24902061cca002c50f035e056a001cd671462354429b878b0321000651c8001008e05bc06d8a311452000c38980871455000e0238a3702e628d2000c001146e075c0094001946a116404c82cd1466073404a8071000217541478a2f1452000c03280af0dce00140498099059a28cc04a8071051e28bc00180af000a0c440328a3506a6073400085d51452226c44e808714561bf402586fd0dce02bc0328a3301ba047400389cd116e102402786691181012e192848513ba27ac0a1840902e2012c1864093836206cc55c89d3139a1cb439280ad0e161bf40688007116e1024460830d0b2a10ca025c273021100161478a2f012a000c51a835300e209d400085d51452031406c813309ea160c0438a2a800728d404c82cd14660734038804b000217540238005051e28bc514819502c212cc00180ad01260c444b9886c8133011c0b18a34812b011c000838102c628d2025c0470002012c5148a3502c60b5c0c14093808e28a406f810e80e3011c1478a2f007228cc0b780e28003000451b804702e628d2000c00106da28a41b581828003011c514800102de036c5188713010e28aa000c0011456021c514400184ea11bc00080711466106c2108a35051e28bc37e85d1034a151c26980c080e305bc023406b946e28d4711860110d63544174801e808f28b4514800f8122260a003c4d309f500165148005146e021c00980910b71001600389730e9e28a406f800f146600141478a2f010e28ac02387e9055e160a023c973145622cc37e84df0592011c10280e8800f001c51b806b04f209ec51a835f02220c6c0bc406b800e28dc51a810501ca08f40be81de802728b40b98a34801f28e4000c28f145e28a4000806b013228c43b5800f010e28a2007ca2b09be003c04882cd0896097c516400f946e25cc0e987430f8e2382000c0cb14560b34514800f06460a3c517845d00be004c0a4848500e228a40078149090a001c000816f01c500064b9828f145e0b2451685b50a3e092c0008749031a024c06a4071946e112c0c78a2d02e205f437d83fd0a4a05942998091084e025410684f30e8201c204cc099059a027451b80070ba228a4048819913da) (q (ReplayFast.packedGroup 6 0xf405f4003804628e40018011004a008c514801b005e029407e8cc90666019461f809d00ce207441e8525177600fa009ca290026021c5154013802a2f2c00984df005500560438a288027004400d8001000e332451a8065187e096404483290026197c2e4841f003e28c46a887130f16005451b402b9452008c4598a35013a0244022826907ee010c020802b01e2213c06e40458022006c0038bcb0122332451a8065187e096404483290026197c2e4841f146235443c58041002a28da021ca29146a08941fb8269146e0d2c1cc808b011a01ec1d083ea8083000401780230e9e15a44b48009007622cc04e80410dea028a020c02f0002008c3a7856912d214040818009007622cc04e80c90bae03040514015801a38d451a8407146214dc7118014807b30fc03c4023805e1744514802f010e28ac37e8a39001e28d45148011005e01f4519805f0142008a01ac01b145230fc0ae80bf011e3322009ca29003612a4044815d04d6252c0478cc8801f006c01780451c6a01045e584a90112010c38c826b006a00f426f86fd0db60ca40018da5012602540238d510c6636e4514801b000200345188537011e0244009800f0182252c05f82c501f1011e017803d1166137c37e8041008e02440904047946a28a4000802f04d200f44598045146e1bf426f800314660c8c1a583f7044a05b409e821901d50116000802f0086010401e86fd09be00d44b9836511661c4c3a78105009a1eec05780e90f521a7a021c043008a000400e8003007a1c4c0838a34808b010c51b81531469010e00e8001007a28c40218713146e03bc0ff810b0d15010e00d8001000e28a4518853700822f2c25480890652023c6648d5107b6193401e80031b4a1c54135894b04ca057c021801b1452023c38a8cc900c202fa021c04502ae00340008a310e260712020c087145100f65148087145500d62e8802e8007009400880010036010c64f8331146a388c00180651b4600f40128011000e0034000801b145228d400180651b4614fc6dc8e230086327c1988035002228a4017801b0002001c0218a350006001462882810d9e027406f80dd1092031403481050e9e16442e8826900ca368c1fc8e230a9e01240238cc9015638cc4a580bf030e01fa01aca311aa214dc3898a2b179a00d406184a9199202241ed86cf0c9a252c1328063008a01b405f403d946e38d421e840718a20a043678041030200f402a82650c2a332405580be8083252c2c58cc8800b00bc134809d00e2014c30580408007001c514802f0002006c04e8e23146a010c61f85d104b2022436780030a9e1d3c0828cc900f2252c05f8187083e001413483f701be031406e859100d2213c42480471c66012403b8da3003e0894078826f0e260162002c00d000e006c0008e230a7e30fc2c380030a9e01e412c80891992061c02186cf129602fc20f809f10d636e45188d510a6e1c4c3c5838b03ca2224028800511d608d2024c001145200bc424874f12e6174404a8e4307da119c14484d711861a7c1c7829306e21af2023c34b02a605b434f83ad075202ca001c0430006023c5144003803600340008007002228d451b8c3f04b20224367853f1b72332403c894b017e061c20f809f038a079400180b702a6314402e4043801e28a201ec0070022107c51a8e2300ca101c6d1807680731494067402f9452023c5174025893e007200dcc890023000409d40079ace000651a8a39002228bc04086fd01ea00745148001146e0d2c00d8a330022105c0b68d510072314404c8bcb04620af466483db055a09d41b3858701da071c4a58341177611a40508da5025a00f418f815f000e06f40378182800f003451480390b0e30fc0008c510e6e0b040bf80070389006e00e8a29003605ac01c8c51002202645e58231055a09d40008a371992105c1a5812d02da059c6a88c3f01da161c0e3894b004a0d841208182804b003400e8a290072314411882bd07b60d045dd816b0a7e000451b83c50e6e0aac017834f0305006e0088a2f0036020437e85d100f9006e00e8011000228dc00d8011145e020437e809101ca28a40088cc90072314404c8bcb055a075c367894b01ae009200dc01b090628a400e8cc9007231445178099179608c41568001146e17440238c8904d6252c096834b04da1cdc0eb80248037007451481db000204b402180570036161c39b8049002228bc04085d10dfa1b9c07140498092017c6dc8011199200e4628809917960ab41188147038e252c15e82e319120a942e4853f1b460744006800100d5011e04086fd0dce038a012c00d0072314404c8bcb046212a466486d7028e011c2e48001146e09d40b3860100ba3544100802480af004451785d101021bf402b86e701c5015e514801d001a010c01c8c51002202645e582ad04620004664853f03b604b46dc8c89009202d413585f100be11844a58da30b0e1bb40a382a50b920744035404384ea000451b834b035100460478a28800328a4000808f145d00060088a3301021bf400040119452020451c8275064600441aa82cb043a0404082805f08d2028417d809d0311004604086fd0ba2004402180570ac2038a021c183145100465148183003a174404086fd14720d5c0b581cb0ac21cfc05685490a8a029c0084039945228e451a808f145e00e421082750085) (ReplayFast.packedGroup 4 0xa341354019846628a2004c001000e008c4a5818100fd001600d8023000e00340008a35000a38cc21e8c3f04b2022419480130006368c664853f013a388c6dc80b9129606040a980e1009d00160098005187e007c00d8001000e28a4011825901120ca4082874f0006368c664809d1c4628d405c894b0302107c03b8025005e008c0008e431c8a25044a2803b00320f540108009004d009624481fd03b1008651480871455007e00d8001000e008c0028c3f04b2022419480130006368c664809d1c4628d46a9878b0172252c0c0841f003e008403b84eb00321012010c0070046107c3c580031b4633247118a35003e00c403b401f8036008c0068da30a7e02746dc80b903a2252c435804b00410016011801d002228a4082809d146a079c07d83f9025600145148023005e04ac51a83f9003e00b40438a2a803f00740178023002204ac014400594620c9c13480050fa200cc04d81d4802728a400980871795005601188b30071004e00d801d00460004514802f0022000c6d18cc9013a388c51a84a901120ca400981e701f6018404b80bf1296060438c812b00e6003c00a8a371c661d3c082809b125200dc02a8a2b04ca020c13487d1010a05443e940158e3210f451a401380c200d2001ca350006004c51c40038022006c0328cc90006))) (q (ReplayFast.packedGroup 3 0x1c0178023000a314414080130006368c6648e23043e002405d80cd14562f2c27f8719193e025c0c3894b01c22eec0e7818510d6240402d8889038a25cc38985d11aa621b403a4009804628a4004884f013a002c3a78105091a1fd2005c0010036001c011800d0006368c0098cc9000a00244278015129603840f28db90a7e3144005818105ca071200ac01b18a20a04367826b002a005a004ca29003a008c00d81bf000a314400582810026000c6d18cc91c4628d400c80bd00d228ac5e588b30e3203141358a371c6a101c0044005803628d40028a37080e38d400980031b463324711843d187e096404483290012) (q (ReplayFast.packedGroup 2 0x2c5148009010e28aa005c1e50389002600d80011452008c0068011000e00144b981050e9e388c0018da31992314414080090156061c009826b129603840e7886b001e14fc04e8a351166137c30b871303fa1eec0308a311aa60be438e83270f160a54275803301a601742874009803600440068a290002) (ReplayFast.packedGroup 1 0x162c51c80070036003401180010006368c664800518a20a040558187002609ac4a580e1039e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x410008080000000a0001000000004000000084000000020000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x410008080000000a0001000000004000000084000000020000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x410008080000000a0001000000004000000084000000020000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 86, 91, 122, 156, 173, 175, 207, 215, 228, 234] 0x410008080000000a0001000000004000000084000000020000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
