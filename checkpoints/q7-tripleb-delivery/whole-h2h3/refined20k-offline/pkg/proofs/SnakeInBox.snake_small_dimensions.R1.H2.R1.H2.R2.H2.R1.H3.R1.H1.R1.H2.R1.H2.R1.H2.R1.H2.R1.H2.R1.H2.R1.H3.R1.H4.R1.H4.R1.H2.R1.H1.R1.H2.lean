import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234467891)) (.fork (leaf 0xf61cc31833) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023c460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0x12622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xa213c2684b)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b23544a855)) (.fork (leaf 0x101177) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xda1341680d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10e1f5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4888f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822e45b8b5) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca19431845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2c45788f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2d452835) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xea1941a825)) (.fork (leaf 0x1822c456831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be33c4784f)) (.fork (leaf 0x10716f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12223c46889) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1d239c728e3)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31843) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722d44a835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63b47586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3646b897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x19e32c6384f)) (.fork (leaf 0xde19c2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c632c61883)) (.fork (leaf 0xda19422825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69853)) (.fork (leaf 0xf21dc39867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x14620c11803)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a3144684d)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e29c4b837) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a432849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3785f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762d459893) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a228448889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb355f2bc)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7)) (.fork (leaf 0x1622b44682d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac2582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14e29451883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1b235464859)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2e45a835) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3b47586b)) (.fork (leaf 0x11419b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e43b859) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x104147) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc5a8b3)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1b434865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722644b889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1161a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2444688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc4b837) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x131832))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da394628a5)) (.fork (leaf 0x14224446889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb155b2b4)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ca1a432863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c638a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d439855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2d452835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4568a9) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d639c71863)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1a233c668cb)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x15222414809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1151df)) (.fork (leaf 0x15e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1da394568a5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844f899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0x2022043c871) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c66851)) (.fork (leaf 0xf61dc39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d239c71867)) (.fork (leaf 0x16625449883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5563234)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431843) (leaf 0xb8569236))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5)) (.fork (leaf 0x17a2c45682d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61bc35863) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1822844f821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10c177) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1be344678cb)) (.fork (leaf 0x1de1bc35867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1181f5)) (.fork (leaf 0x15229c52889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec578ab)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x202304588a1)) (.fork (leaf 0xda1a432845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635469893)) (.fork (leaf 0xf21d432835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134838))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc59897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32849) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4781f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x104a07) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b448831) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10a16f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239452865)) (.fork (leaf 0x16224447889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1f63cc758e3)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd219431845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a23346588d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c678af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f636c6585b)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2d452895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1bc33827) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc48831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1de39c678c7)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22844c889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xfe1dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12222408809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x10f18d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21e434865) (leaf 0x123896))) (.fork (.fork (leaf 0x102139) (leaf 0x1da3ac668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1722d41c835)) (.fork (leaf 0x1762dc598a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e2344678cd)) (.fork (leaf 0xea1cc31853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x110a1f)) (.fork (leaf 0x1762bc5582b) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c718c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xb4561234)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619c31843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e2644b893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x4e01c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac738af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1be3746d85b)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba16c2a853)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14227c4d88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43a869) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc54831) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x128820))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d6394718c3)) (.fork (leaf 0x15e27c4780f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1f63cc5d8b3)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1a432845) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x11620c05803)) (.fork (leaf 0x15e29c4782f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2344580d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2dc4b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x105603262))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2d459893) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c437851) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea39452865)) (.fork (leaf 0x1a224446889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb255d2b8)) (leaf 0x1f62f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x118a2f)) (.fork (leaf 0x1ca1b432863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x6a054)) (.fork (leaf 0x1622bc5382f) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b435865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19623445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023c440871)) (.fork (leaf 0x1ea2f45a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13e26c4781f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf61cc3585b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214427811) (leaf 0xda19416825)) (.fork (leaf 0x1622b454831) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de37c6788f)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762bc568ab) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11018f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1f63ac6d8cb)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023846f8d1)) (.fork (leaf 0x15e27c4888f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1de39c578a7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x20220438861) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1942a845)) (.fork (leaf 0x1e62dc59893) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e2344678c9)) (.fork (leaf 0xee1cc31853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16625c49883) (leaf 0x139842))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb6565234)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619431823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2644a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c234467851)) (.fork (leaf 0xe618c29833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba14426845) (leaf 0x20238460881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61b43582b) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c48821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646b859)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2cc52835) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca354668c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x108177) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc56891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1141f5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec568ab)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ca19431825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae35469853)) (.fork (leaf 0xea1cc2a835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc4782f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b232462889)) (.fork (leaf 0xf21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c456891) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0x129822))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3a472865)) (.fork (leaf 0x14224447889) (leaf 0x1378be))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1de3ac738e3)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de39c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234466851)) (.fork (leaf 0xf21d439865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5702e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba344668cb)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a835) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xee1bc33847) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1ec3986b) (leaf 0x130830))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be33c6588f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1be35c678c7)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b432845) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722844c889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba35469855)) (.fork (leaf 0xf21dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3746688d)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21a432829) (leaf 0x123816))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3783f) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1d439853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10ea1b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1a22c448889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11a804)) (leaf 0x1f62fc5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619c31823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x87)) (.fork (leaf 0x1da2c45682d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16629c51883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b23544c859)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722d452895) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1a433827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14227c4d897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e43b839) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3446784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x107147) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17e2ec5b8b3)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19631c61883)) (.fork (leaf 0xd219422825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22644b889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c69893)) (.fork (leaf 0xea1942a835) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1171a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2dc53897) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d236464889)) (.fork (leaf 0xe21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d62b45588b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da39462865)) (.fork (leaf 0x16224446889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xb1d5c2b6)) (leaf 0x1f62f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xda19431825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6704e)) (.fork (leaf 0x1622bc5388f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x114a27)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2d44a835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da3a4728e3)) (.fork (leaf 0x10d18f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1da3ac668cb)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x19e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d636c668cb)) (.fork (leaf 0xde1b43584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b859)) (.fork (leaf 0x2022043c841) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615429843) (leaf 0xda19426845)) (.fork (leaf 0x1762dc59833) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61dc39833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62ec5588b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13625c49883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5d64234)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619431823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa25449815) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x85)) (.fork (leaf 0x1da2c45688d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1c22844f821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10f19b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e43b869) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc56831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e23c4580f) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f63ac5d8ab)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1a432825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422644b889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1d432835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2bc5588f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac2682d) (leaf 0x12689c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1131a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722dc59837) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b234464889)) (.fork (leaf 0xd219c32829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1be27c4781f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021f43685d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c456831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10c16f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a224447889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10915f) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219431825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1dc37867) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4781f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1ec3585b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c457831) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d639c718a3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d432845) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1322240c809)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1141df)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21a432849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x2022043f871) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc59893) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c66891)) (.fork (leaf 0xea1cc29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c718a7)) (.fork (leaf 0x13625449883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ce38c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4f01e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10f1cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63746d85b)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d452835) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1be2844f89b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e434839) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c457891) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e27c4780f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba354668c5)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1d436865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x1ea1d432835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12620c09803)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44888d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21c434865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x720dc1a833)) (.fork (leaf 0x1762d4598a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c436851) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16228448889) (leaf 0x138840))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb2d5e2ba)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xca18c22825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc32835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x79072)) (.fork (leaf 0x17e2c45788f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a23346288d)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba3546685d)) (.fork (leaf 0x13623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x16a2944a835) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e25c4781f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1f61ec3985b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456891) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de37c6784f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e4748b9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3a472865)) (.fork (leaf 0x11318f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235462895)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023846f8a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844f891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0x20220438841) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xde19c27847)) (.fork (leaf 0x16a2cc52895) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c64851)) (.fork (leaf 0xee1cc29833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e460881)) (.fork (leaf 0x1622b45288d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb6d66234)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c521b4c3ff0a0d0b2e27182ca86cf2c6c265833e86cb24a449883a8865f0cbc7cc4363865e3e5a19cc3fb06710d7e2878b710a0905c658c817102ea22da1adcb1902ce05a445b413396221c44099870e86871dbc3464339963e14e4195432d95a60cb219bc7410e710cd63a0874516550cce7a584691e990cc67c1852d1f090cbe7c981f91f290cb635f87b2813f04ac0e440198032027a130c85704c10cae58f81eb06550be617c8b1c8657147c286432996360c9c5bf833e864f0d0c58d432583f21542191c3d91635026604c86231629027658a862301390c8658885af0e861c5a18fc6bd037d0c7658986bb0e610c6e0e986950dca1a32187c96717ae2592186c5390a090c2e29d8ad916290c0e4b7830286130f0c1d5830786fe0e040dd4305958e213451d8a2085f30be44a4830392e60722180cb130e762ef439a42ff8222044c0e142fd923a24840df42f9963a25140b7894885d70ddc1b981ba85d30d241a781c285cf3ec47e0421b84363822171c21b1c0d0b8610d8e0485bf086c70142db8436380207fc0ff1a350b6607f8d1885af03fc68b42d581fe3452169c0ff1a2507fe0ff8d0c85a307fc68542cf83fe3422166c1ff1a0d0b1e0ff8d048403080467742c3840233b215ac20119d50ace1008ce88557080467342a7847a3232152c23d19150a8611e8c88853f08f4643429d841231aa10fc21f18b50a6e10f8c58846308c4626423f8462312a102cc3d047e08146174297847e30aa14acb070d4909f658585d684f32c2c2e9426196120b1a04ecb090139096e35a8738849f1cfc34d8714849b19fc3408b2a846f386c42b8e1c843737f40008dfe84171f043e187c50f8e0724103c911122a2caa0e2c1c51625080e5468b1300b22c6a100cce303a633920ffcd011a0605763608b1302ba1b0c58a41fd99e22d7c67940ff9a1e078468840f181e232e2005c00b199232e40fe800b047208f466480ff18fa323464f800b1996329c65841fd99222d5c64940ff997231cc5a78c748017093407f823d191e08e4640823718e2087c630820103fe080c103820b03fa002c7df8fbd17e1002e0058bfe83fb07f4606420b8416305a103c2071849080e1018c3483ff07fc62242018436314a07fc23d0472082410f8231194632946488c93191a31f463f8c7318da316c62680ff040a08046168c2f185230740688c1a81ff30f461b80fe849b329c65a423f847e30640e58c1a847f080460e423d990607746424239841208dc6374209847208f41048205040230fc6208c39185a30bc6148c1d019a306a11ec231189d08e610f8c5c846f08dc118821b18a108de10f8c5e8463311c0018c48843f31540e78c56843707fc1048c4283ff080c0ff8c328407081c1018c22840f082c1038c148417082c10d8fbd1f762fba10dc00b17f9082e0fe8c0a841307fc1028c3083ff080c0ff8c208407081c1018c12840f081c1048fbb1f722fb2104c00b17f5081e0fe8c08840b07fc1008c1e83ff080c0ff8c108407080c1028fb91f6e2faa102c00b17f1080e0fe8c06840307fc607820104063ed47d98be68407002c5fa420183fa300a0ffc1ff04023edc7da8be88403002c5fb41ff980a07f65848c0080172c145f9400980122e8c00541fb80122e8400541f980122e7c00541f180122e7400541e380122e4c005400780122de40054005800a2cec00341e1800a2ce400341dd800a2cdc0034003800a2cd4003400180022ccc00141d380022cc400141cf80022cbc00141cb80022cb400141c996162c1c59341c396122c1459241bf960e2c2c59141bb960a2c2459041b980162c0c00441b180162c0400441af80162bfc00441a980162bf400441a795f6002a0d2cadf0015067e56e800a83372a84005418d953e002a0c5ca9d001506264de800a830f21ac003417590d2001a0b9c867000d05c6432800682df218c003416d90c2001a0b5c85f000d05a642d800682cf216400341659062000a0b1c82b0005056e410800a82a71b5c00341518daa001a0a4c6d3000d04d6367800682671b3400341318d96001a097c6c9000d04b63638006825718dc00341298c66001a091c631000d047e3178006823b18ac00341018c52001a07ec625000d03ee2f9800681f317c400340f78bde001a07ac5ed000d03ce2f5800681db17a400340e78bce001a071c5e5000d03862f0800681bf168c00140d78b3e000a068c59b000503362cc8002816b001c2cb80048167001c2ca80048163001c2c98004815f001c2c88004815b001c2c780048157001c2c680048153000c2c58000814f000c2c38000814b000c2c280008147000c2c180008137000c2c08000811f159c00440878a960022042c2d5000901ee169800480ef0b440024075859e0012039c2cd000901c614e800080df05cc002406d82e20012035c16b000901a60b3800480cf04c40004065825a0002031c0b500090186059800480bf02c4002405b815e001202bc0ad0009014e0558004809302a40024043814e001201dc0a5000900d60378004805701b4002402980ca0012013c029000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x389216fc4531c650b5e2288e4085ab0b5416b82371c450b5e2298e3085ab114471f42cf859e0b5411b8e2085ab114c71742cf88a238f210dc21b059e11b46f642cf88aa37ea166c2e3059a11b46f542cd88aa37e2159c2e1056611b46f442b388aa37da14fc2df053e11b46f3429f88aa37d214dc29b05ae02fc67c82ce8537110c6924297852e0b5416682b319ed0a5e2218d22847f0a7c21d8449053608fc14b845a8a1f00fc586450d9dde0f1477643e387c62c6a1eac61f0132185c1ea43e792e225b41f38302864721ec43f8323075104de0e9818102aa04da243c3bf090d142e0e786030c0114260e786070c0110de589873f086d01f60e7808300f90ff60e983fd027a04da283c1cf0172025c03e438f83a60e3a282ca6b14fe2992127c24f1621140e58f850d172214221bbc377021502de0ee80b68a031cec58944fb8a1a2c7a27cc505163d13de2878b1e89eb1eec58a44f38f6e2c52278c7b9162913be3da8b14800f001c41344ed8e722c4a275c71716210e161c28b1c8003000441941f983f22b82274c00510d907ee0fd856889cf077431c44e592962c72271c9471639057e0ae8b0902bd0a8e00082a289c3252458e44df800617d20f1c1e3138113764608b1889b722fc58c44d583a604da1c3c3871639134e0e7807c81d703ac58640e581ca2c32074c0e916190c461888b18805b072c01644d183e213c20e3c1c7162506660cc8b108327064c5884079800601e20c7c18f162106560ca8b10832f065c58844cd83a61a32123c247162909261248b14848b091458a4299800e0a62125c24b16290cf619e8b1a862f0c5c58c431386262c62264c713162113163868b1089871c5458844bf916e2c6225dc70f162112de45c8b18896b22f458c4345868a2c6a19dc33b163512ce5548b1e856b141c58f42a1839e1802118c7f9162d0026004857480832c443708a750e2500fe020803f163216c458840bf856a02fc66b8ccf199a2c3408c40bf85422c346538cab0462324405f8c92877b3b0c1de8ec48323064458842ef85de0bdc0dd40c78192031c0dd44a5879226641d644a39aa61d1c6aa4403880606ea12dcb130e7e096a24ccb13060204b43a181c888b7116c61d433186623e22249c3311f0d0a861508cc288931124633443b887631da248cb1d1086267c4a2448f8e662c4a245c8bb163112261098b61042d121e58e83c307922c64421894c89033db45478f6e88ff0514037821488fb39c41a88e7288f736943e48da688eb3b0c4ba8ec488e736943e78da688e32c4c40985bd0e7511be3aa81e5039200140e1446d9bc608f46f0446b9b6636d46d28da71b322ddc6c844698f662c521c9c3a916a60eca18cc4cd16350c5658c8319167e0c520acc15902ae2c544068b1286bf25c44b68b2a861b247c491830d163d0d0658a825104950a96265817b09290a7643e85ab11710a4e37286eb037d08f658b8293102e2c4a11cc35f163d082658986bf07ad03e60a583e481db2c6407680f9116d08061c98975163907fe1a08b1a83fb1be437d81be81ff072c2d240f18dee1bbc0df40ef962a1adc3e187b6819739c41b08e72801707f423480ff03fe087c67f8201054a0a740058209047208f466f8ccd19c2324465380ef1922333463180cb161903be6358c7f01e232446668c7301dd03c66468c7b1916328465880f119890a7614e8c9b194e32ba152cca7054a32c4663800b19c111a62218d2883fb34f469d84691a5607f46964469843e33ec16882d90587110c693421f858611a41508cc7043e0a94659446999ba0a846608cb919b6333c5ac8ccc8543087c6538cae8463081464b421f840a0a7464e4205854211a4235821f0462116c102446b889231a2234c43b18f1116e61b805d187111566f780071be1114e71480051c55114658d8e3705ea38e21efcefd07be3bfa227cf6507b63d9a198c3311f0a14847c1433186622c7a226cfa103f63e8a153cfa900123eaa152c29d19420a9c21d823918f90a76152844d08920a72226c43b18f511266318b0d011a3192221cd1d162e1bf468f424384862c5221ecb150d7e20343dd42719b4a09c46d3443b98e6026463a443983ba070a21bc6b50e6d10d64ce899b165510ce5388a64885f29bc532442d863a06fa214c943163904b658983d7025a1cd2213c03b00920842211c50b163d10864e689cf037d106e3888b10882f0f0c58c441580a20cea206c1e703d206ea205c46508ce070a1fcc413082206ea1fbcb1b06820d145a243f5921e24640e443f3963a25245e8894a87e3251458e43ef84aa070a1f6cf4b146a3d321f5c989131607221f4cb1d0392180c181894a87cf1d3c59543e584222d2410a43db896629dc58c43d78e622c4a02ec05d16350f5608681c9000a0bfa1e6c7630ebe2caa198cf831f0a0cc45588b1c87971f443e58b2a87831ce45d38736877b26144bf81c8805f00bc58643bb93ae27540df433f867e2c6a1d3cd591add0e966d282591b4d0e8641e81c8873f25a45d78962873b2c5c36e87f88733253458e439787fe0caa1c8c9691762259a1c7c6970d190e3635d8a1e87172c4439087270e210e267ba81f11eed0df67a58f4d1482290c0e4437b839220f44a64377969a041a1b9c3ad171a0ea21b8c6e114c90dbe74a8eaa86db3c2c0f18f0c86c73e3c1b1436b8f7a)) (q (ReplayFast.packedGroup 6 0x19f65678ad909ed19ee0b9816912d10a4e58881bf05261a542f84679806200b233ac919065119ce34a84ba8ce32c644868a6909b901160178045005918ae537862a811f110421f808f08c119be245816d096d19b60b9816912c505ae0b58a1e8cd719ec33c8b2a80db01b40e144b3938a12ca32dc61f0f7d19661ab81c2849f2c4439f869b049e2e94275407f812601fa329c4971651194639f81c88c9f3d142b985e51ea63d541998f3b1e7d1936045862483b7354c0ed8d5485cf36943e98da6840b329c102423f85ce00fc11f464b9c9e3992324cd530eba3552320cd5303aa35520e6cb110386073401b81928c730f9c0f18b2a8c6b0c0c1cf830f109a18d231bc303073d18d630a81c88c6733cc0a58cf082a32c4c35a8a2702a213b22e6c5af0b9a1762318c9730c2a2592317cf2f1e7d18b63eb81c885772c7415b8b05057518ae53a83db0c422c42300c601162517fe58982090d7e17fa314cd7b1b05189e5898b150d6613d40a484ec8c4b051c10746239b4a1f5c6d343eb9d860fac7624621828e1112097c4f1025e11a21f8c39902460fc2309c2f305da06ea306c095016d182e70582b91c19059677681651ddd118e70582b71c19118623184608c0f210c4f746018d7e2a3410485ff81c613b22fdc7c10bf5049e58a87c30b4504866678ccd0242049c0e145fd899a06fa2fdc7c7165517e675d8ed080ff01fc26945f79da23b922fac0550b150b1616282a28be70efc1d545f1897603cc26145ef82ba11a22f6cbb7083517ae54682088bd33d0c7a945e787b20e4a100c20103851796294843b065e124c1618363054d11862308b288bc71f140e445e1875e2e141d545df9b0636622eccb190b5e17622eeca750915176653a85d789162f3c25a45d58c0a0a822e9c609129d17462d581be8b9f16bc24585cd81f6106a2e5c5a901fd172658a86b30f8613d22e2c153026213d22e0cb1914de210c07ac4b701ea13721bdcb1d05f20c0c304837a8b7f0c0c0e4883d09c916ee29182b4854b128415245b5897212522d9cb150d7e187c56984688b27164c58a4491963a2aec24845b18ffe0e722d6c0c1018606ea124cb19094e00f41884247848e2d8c12445a5837e168407f45a38d6e13d20c9cb1103262d740cc45a18de21bb40df459f82fa06ea2cec6e70dc606fa2cdc5ab01fd166609d815709a9165e09d831782ee1352189c31316f60c5a1c7c6e3071d16564e389c9037d164e30987c50b230dac5df84f08b1f06ec20681368b1b28c451981c88b031834285440385ca030c2c044018802100a146c285051a2ca22c5c031018605e4016458983ee07d40dd4587963e147c0f782b48b0b055426a41cd839a07440e1458381160e122c0c033030600b21e7c63b054105961e7899f1639058e0b18165143d0ade15b884516310d464878351163115fe7958f3c85c33c7c77982e08afb3b2476e457b9d3e3ae22bcce9f1d6515de73b8e8c846f08dc73045759c96398222ace4b1ccd114622a84508acb36ac6e045279b56371a292c45b1b2914866bf8d9488db35fc6cd4443888635ba155c2ab1a95114e6988d4a85b70aac6a242cf9a62351214fc29f08da39e214fc23708a6398a11bc237053e0b3c16d8e12846f08dc726429f8a420a7c2938dd88a4314642928dc28a3314442908dac8a23116c28c8d9688b7116c2888d8088b7110c22d8d7088870b4c2218d5a85a70aac1698d4685570b1c1558d328ac70f8c4da446f8e9a077c23743438dda27240e986bb0d320d0a227c9bb1371113654d85de87132bd42ee42c995e62b0214bc565059105862b2816084eb158c13a4205840a32f414b844f19a90b1e10282c7089a32fa198c389066114a629483308ae73d247ac45719e8e3d622b7cf491ead15b67a38f568ad73c9c79c45699e4e3cda2b3cee907bd155e7608ed68aa73afc76b45519d823b522a7cebf1da9153674a8eac8a9739b474145499cde3a122a3c2df1cad086e6e6821a8a8b373c10d45439b4636da29ecda11b6d14ee6d18db885b335dc6c5400b8016359a168c00b1ac90816168820519310b4664a8cac854f3e6c15342c39f363e7a05fc0bf1a9d0a6e05f8d4c801702fc0058d50843f0a6c69a40bf8a760b0c16c82d1017e087c67e453b853634e2296c29b1a6d0a9e7ce82a6865f3e4419743319f020cc2249cf7f09250e267b183888a533d841c444499ebe112221dcf5d08910f7e77d843a85c73be4171436d9dee0db41ef8f0486db0db4789446d9cbe114e11b8e4885bf386416f42d79c2e0b5a16ace1505a9114670882ce846f0b6c22884531c1e08dc70f445388a638b2228c4511c75086e6ef821a859b377416642b39bb60aca22acdd7053d0b6e29382db08aa37542368de488ab11546f945279b7e14966d485219b2614666be85119ada116e6ab84439a860b4e1558d2e858f334c14b42ab889e110c16982c719ea3344155444388863482227ccbb089b3254654423f985208fa173cc27047d0a9e17382a7089a3e9a153c2a71f5d0b9e173844f089a3e92227c2a71f590e261c48f73089e3daa1c4c3891ef511262248f71089e3da2224c3891ef110ee21d83df1e1110ee1b68f1685c70b8c1ef8f0685c70db478a42e185c20f7c78142e186da3c4216fc2df05c208dc71342e188a638d216fc4511c850b5e16b82df046e) (ReplayFast.packedGroup 6 0x324027802c8c53273c3804467828a119c22241239b6611ac23d862881eb048c49f893901e91d666a987651aa91d5e1d28dae8a37146c0fd4751943e2f84510473b90361afc3df464f9e963d34521864e8a0339c473980cb0cb10c6628084ed00ba0c6419d473989d61cde5d284c28e6b1ff44018b2a8e67094407c4731800a072222fc4c108bd19ce18186730c2e0c3a306c0890c19150e2e1854284a3095c1288b28821b025408646118c22142a397ce7107ea39ca396c80d162d1ca635e84cc88c7374c1408dd0817f118c05f87271a9102fe05f8d608e4f354c6aa8d4116da34fa327cf4b0c9e3d3226cc4d9163517ce1ba85f28e4b09ec0cc40bb82fe02ea1cbc397163d1c8631d863f037d0ae658d805907b20cea05bc95f17be258202fc99505ea0eaa02bc05700be0ae405b471f9d4e3d4c75d8f431da21c1c366471b9a5a114c5888d5d1abe190469f82ce89c3138427183c5878a2c6238ccb1301e20f5a38bca8d05321b8439e469d96221cfc34e84c28e2b269c1f183ac8e271afc5468a1e8def080c0e246738606072442689688b8f171c19d45439626206c104453b8a8614ec6d28da71b3a36445bb8d8e8ad739c4739847d122e2c622b4c6791622072c01681bf007e19ca15bc6f7163d05960b282b687bf0f7c15b42d587be15a2159c2b305a90a6e14d8d6088c702fc6b142b7856e15aa16fc2b71e690b5e16b846305be396233fc2d71ca9160e16b8e5285c73b9c17144d9951a1364589428185022c32295cb1d0a56160a05dc0bb0cfd16c62d88b168e231dc430283ce8b3305dc2cc429d853a2c62387c52f157d1a0605486808c9f11e432744e389c62c722ebc5d716310c4e1898b1888a714642294109812a0422369c76d0da51a5e34b8b148e1b222c44481be87f32c7c1fc82b48e17210c58c44b3963e247c56584b28afb15f479947079dca0b8a382c9d913a60ad2381c05500591c0634c84cc8dff05ac0e446fd80a2042a37dc84d0c02072237bc2b509a61baa376c681037d1bae202840703751b4e30286d2876b0f641da46e7880e06ea340c0a701461dac34040c5818a2c32372c1091686042a328c1650ad10e5616986ab074e190469f436d872a11d458e410d82122d1408642b98076012410942479d9a018e15c8ee106d901861238b1480bf017c031821280af015c030821285331d0c32841d983b20a62371c7770eea06fa306c0230042006c1f7860c872b3b0c1ca8ec48243008c0108121161917de02b86e28afb0adc75d85f705c50b862be82e08dc7018410846df89e22eec27942f585ea2c6a02dc20f00b6085236dcb151b1e11ec36ccd991b5d0b1e5868ca7058d183617f860c87df094c1f746d796261cfc35984ec8dab2c7c29c81eb0a050cb61968b148da724ac30e82a088e736946d384730fb22caa368c0330621194e24e865288d736d42358d8f1b310b9e17386230391058e6d281631b4d027e09784f1013e258a05cc0b9017606ea327c4770386290432746cf9da23d4c7728f4305c61b3615b8f328d9704ec588410582062d4408246c9810a070a363c80f08d11b160258376811b023458646c38096042a360c13f041d112e26a844b0889193e00181c88003214c00046338276182e13d820e8bcb0d7459445b5909a258a021c1070086040a240c3bf06f2178207ac4dd01ea12022b3cb19108629bc26e85c1090305cc0e441df892e16d208bcd531aaa077c0f281c280d7083c0358212822b045408b8b2886d32c7c28e83688887018402b820c858f0b1c34142eb85d617ca1c2c52307090b6e240864e847f18cc69f8b0d047e329c16d8b13074e1a24221452d890217920b2c1650acd0b86305816505c10db60b2836c8a3318cc296445188c6114216ac46305a91436319850d0a32371a16bc46305ad151e2318546853718cc14d421f8c66087a155c50d0c660aaa05fc633017d08de286863308c608da292c6330a1a1492288c6330a1a144214fc50d0c66118c14f8e8c8d5f143431982da8d5b143431985191b811aae319850d08850b4e319850d05a50b1e319850d058d0816319850d0409116e319850d08b6366a16cc00b05b114a624085288663120419844498902112221dc481087515ae305856a8ad3182c2b442e382ca0b8a1efc1651dd60f7a15cc60b1e450ade3058f2483230adc15c8b1c81d72c34089803701d500d60c88035032d1a9e1d28db282c71f943f081c881bf1dd43bb8b13101a1afc0b181bf0b42037c10444e389c62f3c27044b3955612ca352cb1109d62ee420d46a3963200cc18945a79b4a09bc6d3434d8c2e258a1a5c50d0c660b4c1d3844309463502074c34b069a2ca2072cb0d01ca2d2407440ff8b6e169c07f464d8a56193234dc47d1cca3914727469789de2f24234418b8316063451346938eea2c5a1d9c3b30bc20bb42d6468d8abe2c7c5758b1685a30144016400b8c660b443498d3f0d1e1a3400546938536002a347c6411a55182e78c89d91e35143611f8b0c88c7118c3058b1c82cb2c34286816516311a3610f80be8b7f16fc58e463d8c7a1864150416d963216ac14e816d09151a2e1fa83288d13128c6964687962200c42508685828e0642023cb130d661d34276402f808e00bc0164683999e0464666416b82d6289a2f5c5eb16251a060df83bb0d7a0c6a33fc0510cf1))) (q (q (ReplayFast.packedGroup 6 0xad20cfc19f0e1d0a8e15f82a2812318742ea4081812202020bcc17902ee06ea356c6ad08a11ed616e83c30f6a22565c887aa905f20bc7a5489394723d32447c9a30bf51f9658a8ad3101a1f92420c3811081223612180490495210618386eb0f6d1e6e6d78526895f12bc3cd450d8606163442081c88567143415948319d7620c226dc4db17b612fa445cb1515a61adc3b9815309e5222628f86eb0569206e0a8881a8b6b2b4c2f183030b69221e7a6837d13ea0d32312c51f0c4917a62b685e8910b0b1405b48838f0e20740df48818dd613da43fc6eb023521de1d3846c90eb3adc76883948acb14941d2856490df170c1eb471395a6214c4ea87129083213442084e88fcb1afc34b4195832e2cf40ca471b8e361f8228bce7d0fc912be4378dae888f111c5ae8440850710142d641fb895e145c1e3828303f5162e20386eb0c26162a388c6190e2121ce5e382308b27164c09381c890e30784280486f88f636423beca6f13861df221ccf4b1e9a0df423c847708711de653787788fbb1f7427347b782ee1eda436c28b02051d5e3ab8b1490d70b7c7a1477b8dd61dea358c76b0d6121a616e8b1a90c334b45888b131a82190443048678f7a0e946d743418a5e140a142cb15050a0d02432cdc90ebd1ebe0a387ae90c735743f0446f88de355231ec6050c790f3e04683ce8c1f39ec3f2450b8c1e142a430c2cf074d217e0f781f3037518f63b6863c90bb07cc309485b978e299242cca6f13862f1c532424596de0912417c82f1e990e563838ecd0729155e2ab88319da219443838830907f39fc2a787df0ca23a9c2b68ebb107d08461088b5b042521561d38d84872b018c1ca4851874e1482427ce511cc910b658980f10859212e75b88499cf61f9475143579ce20d5c73948478bfe1bfa422c7ef000a0b9a3a6cd531aaa045c0ee874c8f7b36143de483f8d9e14b241cc2b31b0a37143decd8f0db636643de48379d6e091a41acdc50565020604084d290670fbc10c46ff82a21bfa418c56d0d9a17a62f4852c905f11dc23c81c28e033d2c51a8f4c8d631af4380469f908629bc34f46918512041a266c6910d6213323dbc1f50f6d07660ec84c8905b1854187482b95722ad45954829860e0ea207ac3c314de2aec24884870c0a1e1c07a4827837e15de30d8710893318d431880af093108de11b829f0aee209623e8e448b7f16fc5d6837a90470f1c59448218a66145427d469f8d3e27ba40fc5750aed207641b800090372b4c58986fb0e25205e4b984e286232c641e1831089c30bfc1bb4373875a0dcc2704369963e0dd41b4425f9b4a097c6d3431b8d760c6a0a7c84d102d04e609c814e903304fc26a449984b62c4c0e485bd0931205e5208a20902321341cf4801908610a21a6c97306991fee5638b2a8da30f0c36847f995e22c5a377c54f0ca118a637786b90c511fde14082308fe307bc3ce474d8e9a1d540e447ef9b4a09ac6d3479d827613522ddcb1f06ea16ea023c0470dae065a3c1c1dd039115ce51c8a3f1655124e30f8ad3016d0d8e24983628a272c7c289853309f511ae2978abb087d0e56235857286f31e0c3ce839484370de4235821a85b711ac16d423f8f3a1e0c11f434b8f061e741a5452d88d614b22bbc3790aed14363ce87830a1915361bc854c86df0de41b742ab8f3a0aaa11bc79d0f0608da292c79d0f061492288c79d0f061442357c79d0d5d1ab63ce87830d591aae3ce87830d550b4e3ce82d2840b1e7410243a78f060e9a22dc7830f3a116a16cc78305b1002e3c1800b1aee3632197c46b065d0d8e23583628fcb0de474847e38f0635d23f0c7831ae51f7e1bc8e9289ef2c7c27b8b7305691f6e58988130e33170c38c47d98d6a054c3b947d18d6a28cc3b945e38f86178a143c13d09a9046e0a3851f087d0426143811b0211053e0a784d48f9f031c1d4424996320f0c124429f8f060de43ce8e5d053d1f2e1d28d8e8f7b36c46bd85208f77099c59447b98b6e172a293c527056511ae7c58ad51f190de674383791d0e248c7444379963a0de4744426f9b3e11aa12fc7c904be2c52135c26f04d6070a3dbc13d0b091e0e6b481ed1ad51a9e58a8d911b3a1a9a3bdcb1f0a3a0dd415a41ed962e1dec0f68b1486a339c41a88e7289f32c7c3c184f888c73b3423147b587860ec23d9c6cd1e850dc653a83708b3f05fc2cf47b18aca114212ecda504ba369a3d7c51f04291eb61ff851f0c411eae1ec80bd07590ec61ec80bd07611e9e3ce8cb90d060b4a3d0c383075104de09f81368f3f2c6c26582f106750b1e163879d99220314649479b9b0a36643ab47998b0639a21b4c51d07fe0da45b984f68f2704541bb4621894218823c8c3bf017a0eba3c3c87910fa06fa3c1cb9508451dc63b78771037d0996174826501d11df65ee8a648ef32a344e18a64899b1be42664773944a2f5c5134767823e0fca3b2c18103060c1a3b1c3d307720eb23b0c17f02fa0c1a2d9cb15103616ca204cb1f08121b5238fc2b31b5e3712231c0631e5d0b3609e843e8567118c159421b88c614ec6cf821b1b66151c6e4854b059a0dbc2c1854f1cd2194473f856d1d261c7c296445188c611423afc4630599151623185448ebb118c10d423788c608da14fc463053d1d6e200849f092915ce79d82df1e860b6c2b98f2f0a5a3ca41f68f52809f) (ReplayFast.packedGroup 6 0x20740e587630306194c13b80d481ff2c542c0880f07c62b4c40e853102a6190c37185ab0b3603fc09982968c872c54569861f101e02f4363812f113a057403b849c8b030bc445d8ae714ba2b8c28f82a5163229d43748b15101e187c2c08b190c7618fc3fa889d114116060a98503061625944b883cd026604bc2d587750eee220a298c7f5113a1c82220c76506fe147c17882a5163229d40c083070b5a0154017802d094a143c25b85d7097604cc421868b029611040ee840a893b20640dd40779632072c02a802d11420cfc287858100ed0a3642f881883b3027c564873481ab132c1788765092a12740ef837f0a3e0a9409b81eb06561dac29b83070b5a015401687630a1e094414686530a6203e406a81d88c6f2c5430f8b1911162b4c187863506be24542ec45c791760992162c38305e222ec00c85870a3e2c3427b82b507262c540f681f307c619f430f80b7058a06ec0e5889d05f916661c9830907c622142d6405787de015c0e1413783ce04da092c3ef024a094211ac23504520f920ebc1d703850f364b683030b5e0f322b4c06310963b32298cb2904a209dc109401980322bac58f406b81ba01aa28ac8570c6d0a5e18185c710ae0e7a136c105161909a632186d2838b0dec181851483070e0c2bb811103a60c1c2d680550ad1044617e882680330bc42ae801880e7057439581c480e309b413481c28033147c1ff8aeb099600645bd84950306230c0f98765056900663fc807315d62c34265805907b204441ff82650f221eac03887650576077c24a82bd084a006414b859907720f1c3b28381017a147c1ff86d503020c1c02780db020e1b94148809d0092014c348853106491666130833a8b1f07bc2cc4431922e2caa1e6c3cd08350fde27784f317962c5203ec1f300f9099617885e680e701cc586415383da08c2039caeb09962bc4178855d07fe147c45f82a51632054c1c0837f07061d9424a8a750dd210c445e84cb07fe2bc42ae82f102a61d9424a843107020dfc1c188bf16322bac039858f0db2072c3888681114101ce2658af105e2157428f88bf1632054c3b283ff06fe12542188aeb101e0994569861f101e0e0c1bf81ed03de07ac278889d060e16b40e58055005e2284039863b0e221424135862905020832132cad30c3e0e0c1ba83f707fe147c28184cb0aba0bc43b28495093a077c1bf818108b2099429a83070b5a01543b1879f16520f8c4638a1d12bd0fde46483e307ee0aec15e829704c21e7c0268055060e20640ae84ef0d2e232a45ecb1503d604dc1cb858f0a6e16b40e58055005a1d8c28788bd0ffe15dc25d86951141232e13583e491932b4c30f895f10ae0ae2463c4ef0d2e099c1f2415395e20bc42ae839307b101de1fa85d680e701cc03b81fe80af022402b41318262054c27746d983d60e5c114851f08620f921fbc07300ee0fda1a3cd830db220d2037c14507ca01bc2224181830207bc0ab8818822301cc03b8346821b044408648c580e601dc19e48c184a62302449c8931e951f3e1ec87ce91870ab43ad8181037523060a283e48807015420148bf8aba0ffc5bd84950306060415685ad061122f624e8497086209441f248bb8abe2bac58f475f9b5e1d7a45cc7d30e6209aa3c4c6290f12164244ecb1515a62272456c2c7115922de41e8428916702642c8c59116291e9e5868ca70f4d073600e801b003e0732457ce7f0a991496356852508f61ec2456c45310c5150e2a18b12894f0f6c253870b8e1612da2e2c46909ea04042e2446f8c46169c23748ab8a020774397442f8f0e10ba438c3030ea60d7a342c27b0d091716513816b0b8a0722296c56d1d4614b475e86ce9063153c41845fd962a20343b485fc90df2aec40bc609102d180e4b9860309c50b8e76682e2876b02f41da483b9626204c43747678cfe39a23a5c8710e5d17f658a86b30f861d2a2e9c9730ba516863b384ee8b2b16842fe436b97620daa172c58d0b2a289a000c83b0001092658c82e504910b0e3b485e30f450a9e16182a691532c5c3b4880d04611d2e1b58bb10b911b6e36d88348e931d243a58b2a914f182430b84e6914b2e6415a48a3840a0b3a439ce7f0f791f8e72287e290cf35ec6c1846d10cd208675e8ed08fc7115428b8e5d0ae91b561fd851f0da91f7e0f082fe8d5b35ec28887b10f961ab228acbad09c9099629885150a05098e132826301d11eee6d28da704e21eea237c46f1aa5025604a8111021d1f6e0e4830309cd0e461af83908a8b029404d87da899b275c3b784cc85af151416b475d8eba0b5a2a3c5450a8d0cbe3ae854685870cbc161454d8fbe15323f0c7df1d511ef63ef8ea685370a6c3f140bf817e1f8a3afcdcb0ebd1ede6af87e08ef71dec58f476b90422c7a31ec9250c79155620387b683f715540fd46b193921ac2314c873162d15963b58628871f1dd44e486bd071d09f602e827c852b052c14a427980ba09e2257c4af0f7911462b2845089230efc24848a18776220a2bdc80d0bd50e567518ebd1da215ec1ca479186ea1e42348c1150d222ca244fcb150eee1874406832c8d8b044c362489d8d7a1b1a107c1f30106083a2e5c5b90b95141e041850690372b4c40d489b823208f4083489986ea0efc2f045738ae63d32363cb150c3e1b1a32dcad30d7a196a2eacb1f03d6210444442bf8a3e)) (q (ReplayFast.packedGroup 6 0x36746d9409f8dba027a385c0fb0e79131617884c48ceb1d6433a463d8c7a1ac438646f9860620b40e446f795d62c7a37ac1c90bc6185c3df46df962a203c30f812e8db32c4c35a883a8dab1f4458944c585ea0b7426246d389ae0022360cb1b1cba14042a546b18df21ac2356c4d90ded0c9e54687d085532c6c16e8326829f053c0e442a385520a8a355c0b3015e02d456980fe8d4b247c49182be8b472c543e985a286371dbc4eb831a8d3f147c36044c590b22c6212fc3590669058e12f816280b72f0c2624017827e005c42f851f00b5040627a810108d1110656a8acb09f109762d5844082c711ec0b18b15000609740e14417815e02ac588829908362c342d784168d172c4c2de874306011a1e2f18303114e0722342c60909cd17964ea85e48cfb07ac1f246758c921e0c08b43bd877a000c0bd466f88260c1a122cb13151a096a121c24504850ed62ae82f10769108e58f88a508451676588859d09751986406839c8cb32b5456983971629193600c8b10876b0dd41da437984f61932022c04503750d2e1a5837916210afe15f8b1e823b04ac08e84ee8c470e943118b14884306fc2e185a4881b1084206429b8536354c05f821f1a5a34ac5b58d548a7f2c5456b853e8c8b0314322405380a62c4207ac0f51639018600a8060838b071458e42b38d560aca0c0c1811621013e0278b1e8ca7222458f464395761a7a31bc3ff13b22a341b8409192420242301c6031639182e40b8b1c8bf721bc58e45f595e22c5a2f2c91d1039176636f8b148a4f0bd4293436b962a0dac27a44eb847a13aa1a6c3e30699173e17985f48a0f1f5c45c42f783d2141a05dc2f70175171e36a8b1e8aef24842bb417b82f63b0a0cbc01f0036045a010c0250042045a09ec3db027a065201ac445006a065a1a2cab3156e2caa193c2e916360c9c5a383448b332c7c42f85ba881b2a3435d840d13c2289a2c0c3ff0549100620082a4840307f40df87870e42166a0bdcec506da0802036c17b162100d601a806c85732c6c17882b882cf059c0b484b48573132c15c457387b20164021421583d6094410a44c3962209ec0a384c316ce063a039c07316ce071a298c3bf0761046608c86768a4f215c19d451191762c5a257cb150bf61da42c844618dea2c5a1c6c9d7151a0e32159c2b31069116e145810c86a70d4c128427185de09c2206c6bb0b29015e13d83ef00ae05041f2420b88c2242c10541239b061a9c6cf8122878b267c1e242b3858e14646a488631b0a116c25782b2879310ec1e4424f96221b7412743b5877e0ed2030cb15081a0fbc030450f8ae63d2a04bc09710d906560ca8b10879b020c1e644d199721a0c35743c986620d8c45d82a6866b2c6c19e8b87064d015658883350dba015439a873680ab2c4436e833500a9076e1ae84d083af0f2458641179aa6355408b8b1109462c4c0ed81d689d70264330810289871a1458844b7962209ec343449d994e2c3465c86830d590ace16385191a92218c16783a710ce35ec28882b30f96149a24bc5af0d4911862fd890d0415110658c8a7d0e1510c648984308807230402b43cd828e182a1d5c7bb06a6099a1d0c55d04c90d9e09f83e486b30d8432c40b985fa2282040c1bb10be02e40404075867e01d419d434d90ae0cea039c23d00e50c960f58d8e86170dbc2a742d188b23cea162c7d5039101c61a4834f00e1024e148800880c3024c03042c387de0d641284271817606ea133cda51b4e09c43f7826706b2179214bc5ad0755098e3248759039108e63ff86a1098501c6038826283b3182416141818b9e2c6209bc5ab0bad035629b83e10011027e14c873c8003271c000408f8e86132200cc01915d62c7a02ac73509d50066578801880a725c41e6404f90be0afa00ccaeb07fe2c340ec82f11176295c52e8a6109961d941c18a5100aa0f6402c87b5017a1eac58c84a5026e07643da88bb14c20a5c02a81d90f6a0bc445d87ab017a1d8c1e38b1907b2129453084cb0eca12541c18a510dd2016400c82810ffe1f9c3f580530f6a2c6417883d9017a12943b28843096e143c0278181060d014e24b818101aa147c183802f009e143c06d848b0cde1b94083867505720264144829110ae0b0404f8691011e11841858071028a014c1924137830608e458a837701b6013c09b8306852f006437483d90881014e02981c284732c64569828d143e1adc1b383f504710a36569834c847313742ec83a083b322ec1328b0c8307215c15c405595d60ffc02a40ff860620440e4405580aa2c3203bcb150dc61b1a02ac05508060bc445d84cb00ee1d941c0875a80ef015420182f11176006411c830b0a3e161c27b85990c3e2c5202acb0d05e222ec15284cb163229d416286e90b8e0dfc3b2838114c2297407f84cb11760bc437482c5163229d42e3838106fe2b9c52b8a5d15c629843b282810ffe1ff43f687e70fd6035458a81830c3e0f8c4d18077162a1d941bf84cb05e22c6453a8181060e16b402a802d094a0ca419d850f10ae175c3378675122e076203bc88b15a62274363815d00ee030c14685ac80ef01dc42f849c83070bc43b2837f14ae29745308b1914ea2c5402c863703020c1c2d682d10a1e175c5698b150c3e18c41ec812f0d1503fe07f84cb05e21d9424a837f14ea1ba409b81eb06561dac29b83070b5a) (q (ReplayFast.packedGroup 6 0x3abc38986e303960c1c1bf838307022c6437987770eea1e1c3fa85cb0ed21fac6dd81ed1cba2b4c35f8a8d1e76203476c8f7d117627644e18a5d1496221c7948f5b0a3e04fc27d88cd00ba170c06685d707b2010c7228d7b05b232e443780bf0a760cbc391888b0246360c43285830f320dbc2a786510bd21b343838ed11d7621cc3de80cb1cca2114727871f1b32363c11a8b0c808713b420d88410b2e05340de81b700861cdc1468175039204c404c8105161905460b582e7143e215c5138af115d62c7c1ba8b1d08ea3a6475781cb060e0e0c1c087691af636ec0f68f3b101a3df45718ae7117601742e180cd19720f6443780bf0306222c276881b02a2360c0c581dd12e6185c3728b0d017a0f341ec8d7b05b22a3458c8ed902260684012825f0d5a147c035425f8ef229941ed851f0dd601ba0d0ce5d163222ac12f8e45163229bc5288f291eb6068212fca6504be175a1e6c3770f6e13bc27181a502b61f5c2978b2b086a0f940c485170d950b3639e83d70b3616945868b11007e075416643a3961a0ad60e58b190f0e2c7c28f82b50ca618dc1e68b10859b05e409d8724834310e410d418390ae072c183837f07022a3458c82b90ef20dc45328b1107b6147c375813f02f2165c166844503421094586404387b2215c0c1833d0746010c1ac48cd8e7a0f5c2cd85a5161a2c4401f827b03aa05e40c9405b96220a640e485af00b5232e0df81fd0e5123265758b168a5714ac58e424f96221ffc12748c783ae0eb222ace5108a913ce140873888c300642e78b10830b06142308b1280e713c42ec807309e51cbe6dd886488fb1cbc58c847d163514062808b1a85d7030417548c39632070c1748038917f0b1c3b28d2c80730f0c01c48518946228c428488b9a7e222a45ec67510a11bf63de8e5d1cc907fe0ff8b8506791b161ec86c485632c641a482b08193032437e48b990aa1a2422947b781fa047c1fb42c7858e218c3db8727059d22d616e8b1a91632c641e182dd0d1a2bc43d548ad8a6614dc074403980720c4a438c8770e3e20d41d288a68a570efc295483b90c61a3c102452190a21a3c290460794fa181a3a4c05907ad097612e8b18896b25c43a4887086bb2c4c378883a82e7116419d416f82de05cc25a423984722c42161c2c306ba0fba1a9c86510590b0e1a982c2882b1e7435342ef96360bbc20a81ba83f307e44c0897d0391229e6c788508d230ee434848a5962a36441d2875f9b321d7a444caf11111081610288630f6e1c9c45148899636222458f87b4911721bc6a487b70eca34b44514885962234ac25188ac8aeb114c42a8d2d094615d4695471b85b21c6a3f0c46d0f3a14ec3538884855721bc15547bd9d021ef233fce810fc11536740854c874f19fc1d3487b8cfe39aa2c1c583074d21e62c18e6a906b36c441a429b8536361a3e1c29b1b11002e14d800a817f02fc6c3479d817e3622236c0bf00150d2e1a5846c8a430d2c290445386963612163c2c708a514661638518840b081422940f5877e03d23b6ca7d111516d63e185b488431c842104061803601820e3ca8d038d136e43d84da88271e7458e415982fa104a0abc15702b113962728b1e87fb05dc1fe46119242184200bc00f002d179643c85e48003247400040918eda0242450c5af116a22c40e2488b8d4216344218abb13dd22265758b168e3714ec38d488590ca1d7238dc71b0eb9220e58a8d91074a14f2437c2050a3121b658a8d91074a1c42433cb151b1e11ec388473b8c3e2b4c39d42b185620c52430ccb90d060aaa425c3d9075920fe14d8d7b0016361c29d405b80b62c42400c53704a101b600c806c87fb055c1fe47398e722c42356c2f10f55080e1ec8800838f080c26c8b13038e2d9c3564073962608f40ae807290731554309480796260c7435d84ed01c61bfa369c4a10b3e1252326c1eb1181001e4038006854b0a9432643e185220f84369463383de18ca35ec6bd08d101ae17f80d900d5200602c80968dcb02c405586728bef0054006885f079914c6544820a89b70bd42988b1a887f136c58c44278bee109c3724035806a0216042843e8f3b2aec400424985fa0e7a0c8c191108609222eec0af0156203435f809e8aeb1904589451796321e1c2ee44c992622c7a219c5171cba15d20dcc1970eb221120d7c9c30865001e0dc81b1035e06a43a08735000d016e02d84c88827104c3ce47d39622029404d8a7d0b5616723e7c7d304b22c52208c2f1163e16ec1ba841308221f3a416ce5d16360e9c2a588250b05078e4d181e28cd3199c33483d69053044c025810e904f0d541a9481d8a622c7240cc3c305ba1eaa3b2cb131a7e128c3dd471b824621922c7c1d70bc105660ae815907ad103e207858e8a930efc14b44e58a3e0fec27d43a78a92397473443259b660c946ce423f89ca32e4102871b047e34b42728cb9040a1c6c3b28b110c821e9c1d3423f961a32e43b28683047d205e1ec80bd0ff12046116823302051396163871b0eca21840f681eb0b650b3e16382ce88d713940c8846a8ff3184c2e788288fcf0164215c3d902091096212842b03291f462c1854b1cd20dbc41f47cb95a61bd23abc7571069179e17a887b0bce2c6a3ddcd4910c51e0e6dd88648ecb07ac6dd88388eb72c5c409839c8e6f288c5f18a208e572c5c40786288e23) (ReplayFast.packedGroup 6 0x36440948b14856b114c347885480732c6416e834f00710a562e7884084db21bc20a82490c8234ac22988a484bf10543f088650fa1025e2aa80970375092642a88a484270bc42ae8580834f069c3fd40c7818e080c0dd42119d3621ca0fcc60f0cfd07c62d6889883c7080c41c41c7963e1474440419b9c9e3d0c0cd857c812714d41ee809282ab05540e341d58ece05420c3ce4f0335058e79d8e991e523abc3cc88731d763b440c387070c1e1b3473285e91c9e3d2c7a6871f08ee29040b141c1936e158a0d2c8b50611038e07180e1083504a642a81288347215443b41a18aee02e20cfcaeb163d066e43d86fc83331d44794412b8ada21cc095402b86b201e2014c02900560dda0cacb110376167c25b41939a7e2c4c44586af1171062e589874308e1061e58e8e9908ea3a8c43a41838aba0da20b5c51f08050546439869b0f7904f61d28346826b07e4595412b9d761b3c1e441299b3204661d2871e822b35ec438410f962229f434e8299092e072207bc08b070903464338d7b0245027e727887880872c7c1d4858710ba0afa020cb19101a2bc45758b1f15c62b9c37988bb0e262a3435f8ad300860104068809f01ee043c58c80430082027c07b805d11762bac06889d90776227c08a83bb113e18744eb89d915a61afc3898b19163e1bcc3908119163e213439b8187073e04a41c6824882530e0c0818b1c823309642f181eb0b76147c58e86a50a1603fc2848149026a122410884f2822b0f64195823b048209b2087c5c502d61f643d482590bc6072408f81eb021e2c3428f80f907ca1ca4465813f0e42073c15086110c260e0c40e410f963e20345468ad30d7e171458c80d102d6178c0f587d9039204a43e6811f0256289c0d2825900ba1bcc13e83d90bb60b240878a7516221ebc13d8b0c821f046417a810f022a2c32087cb1f033e2c3405e810e82330f6450f8857144e2c64532879f08220cd42768b1d0862062c21a863909ba2554421819f09c504561ec80bd0f221eac3d081d707e5043e3d083728207147427b40f791762bac5738af101a21afc379880d151a0f5c5698713163e2b8c1ec813101ee2c3405e810313b20eec44f80cb0655040e50f85c502d6215c1bb881104b2178c15c810305ea1eac28f80d901ba084a07bcb0d15a61afc1ec80d10de62034546873d02921c4c58f8791163a03dc4eb83bb05fa1c8428580fe81ef2b4c35f86c70c3e1bcc4068a8d0e7a056c0a4871302d6289c0c582590bc607240d28129165607ac4d186770c76165428f80f8813f22ec5758ae715e22c64021804101a22b4c35f8a8d101a2c7c57186f3015a02ac0578601021e2c3405e8899163a0f6404f86f3101a2a3435f804111762bac5788b19008604c41ec8b0d163e02f444c8b1d021e180456987130b7a038408c8a1f10ae0ae408182f50bce149c1d6838109ae12f40e081b3078e1a443f381070132036c196802d10221bac289409f8e7a027c0ad80f301ee1d4c1f38b110232289c0d28b2b086a078c44c8b1d151a2c6421a81150c72287c4ad832d0aaa080c3fc41038de62a3409883d906e2299458883db027a0cb444f80990b2a040c0a581ad0346065209ec2030aaa205a08cca5b1496175a08aca5b1496122a087c0e70e15034656986bf151a2034379843d0f7e1cec04c861d0c2e0eec423828b0fce2c32020c04315a61afc5468713163220345758b1f0de6072c586810f060e0f6405e8131022a064c58c871300862c345758b1f021e0e0c0e5830706ea2c7408a86f3101a2a3435f887d026202f41ec837f07022b4c5718ae7117603442dc80cd00822c7c52585c50dd6032c19540418bae082c42f804115a605240ad86730336062459583050589010627681190f9e04d4020827b0f5d046608c884d02a104660e58b1f06fe217c2dc8375163a0e0c58c887d15a61afc18181c9051a040408f81830196138c4ec834081a31bcc58c8a8d008621f45758b1f021e0dd458e81cb060e2c3435f880d0e7a0f5c08c80d10332177407d87551622175c0bb813c83332bac58f8b1900862c34578810f06fe072c18386f3151a21f41c18375163a1afc406873d0292046406887ed07ae1c4c08a8131017a0e0404d80a315a62b8c57386730332082c2f185d7149605aa0ccc1490e262c6440686f30332217c0a4817702761b9c2cb8585029a06dc1ea832c83332c4453a80190bae16743bc8189052a158c22786a8832710f43df88110196026430b81050516206c4ec851f0a0505460ba873682331bcc4068a8d0d7e0f5c39e887d0136028c389859b0b4a2c4401f817703aa18a41408192822b21f404d80a30d7e2a3440686f30a8a18fc21085c3007e16ac39e8b1103aa1fdc09d81770331043e58681cb15e22bac58f88bb07b20e4c176885f0de6203454686bf026222ec5788b0d017a17841e383d90136028c0218aeb163e2b8c57384f902a214cc11d82410a6e032c087861f0e7618fc2e18115056a04640f8888e82a3203419685b3013222ec57580bd03962c7c08580d90a3e0ada098c05d0e91032e11d82410205010e3898aeb117607b43b487770eea1b8c1d187130dc6072c3bb8b190eea1e1c3fa86bf151a20345758b1f0de60e041bf8307059a2c6437987770eea1e1c38986e30fea172c54686bf15a605445788aeb163e0dd458e84751d32))))) (q (q (q (ReplayFast.packedGroup 6 0x173c1028f5b0f3a219c2a3807307020dfc183858b1d5e36ec4328ca70f4e160c11c836f1c9e061c2a78ebb0ca23b4438386cd05b63cbc0318ecd1d6e3a8c3f185251a821f9442f8597013206dc3f34073962a020458d8b1115a62bac346876907b20e4c17680bd0bc2173c0fd8059162a09ec0a3851f0086217c37584f90106134c10c80990f92021c03984bd09ae1a42040cb1b00b20f640aa8b1515a6040c34680bd007a3b64340808107020dfc0ad85cf0ff205e42c580eb0f0e024430e87f30d2e05743f840eb82b636ec0008f291d32363c65c886f08da2c5423d853d1c8a329c430883b0f3a219c2a3872f0b060dbc23a8eaf0a9e194400c8f5b0ed201640938aeb1efa2b9c571868301d629d42f28b1515a61da444f843d026e1bb2075cd410d5e0ad46cc885f081e165c0a688ab02c63972040ceaf16361a341ec839305e60bb405e858f0646040c74c8d8f197221bc2368b1508f614f40aa8e45007a329c430883b0f3a219c2a3872f0b060dbc00c8f5b14ea17945758f7d0d0611d476c80011e5203bc0d28d410d5e08e40c38ebb04f6147c021885f0846101c3758f3b0102020c2ab80eb105d03be58d868d07b20e4c17982ed017a163c1918a750ffe01640aa803d0bca2c545698aeb178e1da40c0804310be1bac0e7808309a61bb404c85ab02da03bc25d8687113610ca09bc20b026d056e0008f291d32363c65c886f08da2c5423d853d1c8a329c430883b0f3a219c2a3872f0b060dbc23a8eaf0a9e194400c8f5b0ed201640938aeb1efa1a0c69584531b763abc72284751e521b6c727818702b634ac7228d8f162a3974732860f06a211f46a086170fc9056e75d815a824f2c545698126834b1ffc58a8769113e1f9435f8661101a1bb430b80d702da1c5a0adced107cd05563da8b1a82071a3405e88991635017e11d822d0a0500f63468b1d017a226458d400180be056c58d85cf00020bd41c682690d1a2bc4081803d00be1a3458d8af102b609a41c680010b9e040c58c8555034904d6155886282070e3408181d3060e179a081c38d08c1017e1c68b1d06ea0efc0ad8b1b0b9e0004134868d15d6017c06081c680032bc40ad8b1b071a09a40008b1905ba040c01ecb190aaa00f42d641038d1a0e3458d80011632056c2e782690aaa0692000c3730d1a056c58d85cf069e2bac134800101821752000c10310b22b9c5718bc70d1a104c1c6815b08020554000838d02b61a342e785550349000600082950b1d00064218a6f00022aec4e185c109ba163432189ef0392159c34c890b08521c843bf87950f1608c440481a702690556101828b02aa205a1b9c38d0d1a056c58d85cf15d609a41ba88990182071a1a7caf116360e340ad8269163a173c1ba868d15d6226406081c684d32c54358837304d215dc1a782f50c7a1e1c58c8b1b08c602f21a7cb150ed2187c407859102062b9c1c68b1b0abe02f41ec834f07860b7457883ac869f104c4e18b1914de210c571834e84d30dcc58a86b1071a0e1458d826908c10e161b98ca716362bc402c83d90206104c28c815b0c822184431879d10ce02f43418cb915d63df423a8abb08da363c58a847b0a7a2b4c3b489c3071a3d6c76c87b516323914537884310b2151c72e84d9151a2a246a084d110aa1114416868d15c6226411c8e990802393c1b78187070a39942a8860f1d463af4768870707be0d3c03984eb06d636ec50b89ff072a27bc40f86a10869118e1e1838d0abe212a134c2690e19118617a87b5163221f43c382fd0c0a1244227c895076110d66968524869f2c643e387c1086a0d3a209c9c314ce29fc42d4373963a0e3458d855f017a0e34578889886af0dbc2a842398c8221546dd86da83b334b4163415b95e20e342af837316362b9c0ad88b0831b0d5c44c415b93862c44538838d0dd21ffc35085f103b207ac5758abb047217943e988430eda181c3b889730c12063451787a302b610d42e9841309020d5e061835683b32aec35087ff162a07643b68b190f690dce1c6855f071a2c741ba83bf1636178405e425d83ae0f0c12e4103820615741c642659c9e0dcc22887e28207040c1ff838c8207040c2278b1a82072c4408180191635040e58e82651192040a200c9730c1217ec20989230b1d099658a8af10ac21da423184b316360bc4132846100320e042008b1088c72bc42b08b1d077e1ab458d41d981660762227c2130719111658a8d8f08f61d7a063c2ed05e6031a1f0c55b0a6e0f82081cb1f06ea040a219c78f116601f2095cf290a8e160c3cc836f0dde3ca4280882f02550ace1598e4e8863002c44144258d0632e42688520882322f43d841178c921d6408b43e78e0e3a8c3668eb708c60b6a074c0e906250e164e183a9070a11f21eec2cf02510c46390872a85b7157c16d403d807a12c41568310808b184c02243d58a3e119a1e6c3890c8e19121e4c025004614021d4c0ab015a11f205ac0b3016a11f21d1c01b003a14021c6caeb163d045e3988116824f049c27580ee870b163432143258f3a0c943c140e181ce038425f437386de061c2a886510a590da62db81a086af1dec060889886a3183c219835106ae19d42924297916a0a5a1a7c85b0a6213721a3c10103910d0643b8118861310cc75142cd9a9220ea093cb1515a6049a15ccdbb04bd0ade0c388308253) (ReplayFast.packedGroup 6 0x21cc07b41c58ae20712162c2c510e617e438383df109e212475b824710d615c40aa82a702860fb416c41359af604d402440f78ada17e40aa8707054e1ecc16c8142812f0ea405a8096801b003407b41d58a32075410d42cd911621bc166414d9eaa05320f4cf5503d10b7e7aa844885b73d4c0a642d99ea607a2169cf311e7d0b16728887a82ab3d6c0aa4183915e060a161c8af0a9d0ae62a6854e84df15342a8423990aa09ba09ac13504710a863b482a0852f0f0c14b40a9814602a208ac1350229049e371812684db09b458f4237898208da15bcacb0cb101be0378b0c83ff07fc58d4093899e024a030c02300c104d609a857480e704d46a086af0aea2c4c43b868f00e50a5648d87a084bf0b741db825e8327064c14a42b58e9a149209ac1350435090e121845085670bf41464115822a190402440979ce239cc2b5809707960b14595416f90e6061c1e480b50e9a04a201ec03d1b31059e0b78167073d0aae58a86170f8a1762150cad30d7e203437a42959b321d5a149c7cf0c5908de26c84cb0da9088611084d4804334ac5888e45163208dc40f80210c9222aa136c55d07fe13da132c40b04ca070a134cb15037e1b8c35c836a84cb231422340499af634ac1638d83162201cc169871f0b4e35ec438871f0c46045a01dc4430216012401d820c84bf0f4c1d6425383da07ac363417186b605c4510417388ae05ca126c339163d0546439815107920e8c3f7871e849303c42a14243879202d43a6423b8c4e0d1a0d2cf31034908e611c823b06821a24039423b823208e66c78d99162a1c7c23788708437146445f42138f861a9a0e2cf5b0389082e65382b31cc9080e12681c883ab075416341e99eb610ea0f1c0bd0d890006578800083ab1a3c3dd41c79d6e0ea44244135840a1a3c09a41c582aa3d4c153843b028506c62b881a106663cea0c6cf2f031906a62bf8f50834f0b7c2b741a585be3d120d0c6cd0add06363668f4483073aec2a941819d763b4a0b1c46d0a79056e16c853c82b311b429d400b801614ea0aacf7d0a5105367be833082873df41b14137811a0a82095c1d70d1a263c1d740a98152029c20641278776232a00cc1e90031040e4b684b481ef004c17540938ab6024a077c0f7163903ae41382c2812f06c40d489130f9a0f2c1fa4061801a0182041c183163d02061218b1480e700f41a5406383de0562029c1d5163500f61638452800300045758b1e8003157c00040198286147c13d808304a60862000c07300022c4458d8295003201cc0008b1116360a542aa861305ed00661c983d880032c6c0008b190f69000658d807300a600042e7884107260f62000c05314ea00f42f28b1b00323d6c37487ff1d5e025c79d8aeb1efa01cc031857708ea3b640008f291a56087c040837512460e041bf8e9901d62b8c53a86e90ffe2b9c05880ab12e6182430a860b061e2ad41f189a301de074c34a89d70b5a12ec25281c5112e141433587dd165503be30a860912e629d42f287ff0aee068410085ab0caa16743c684e681d703ac0518695099a1a0414984bb08fa0df44508e5d058e391415c40eb94ea179437487ff15d615dc0d08201039616ac1b486eb026603fc56a832a8103014c58d839307b1014e58d807305e6014c20383070dd60bda029cb1b15d601cc17682f30b12014c42082be80a72c6c000803d15d601cc17682f30b12063474c82dd1c8a0bd45718a750bca00647ad86e90ffe3abc04b8f3b1efa018c573857708ea3b647948d2b043e03ac0778923060e074c0d082010e4216ac72e859d0266014c1638dbb0102040c30a860b061e1e043318230820711f41be825e81df2c6c575807305da0bcc2c482be81d729d42e6409795d6171c0394091943628741cf40818ffe1da4340831080e72c543b480630c3e203c01e8073018a1e22039c55f162a2c6c3b4861f101e1644569889d15ce15dc03983c305ba0eb41ec4073963217940d0878703fa1c843dc85930b6a213441e89230926163c4d1867115c612ba031c06316321ed458d406380c60a2c05e8b1b0d8a01641ec8107040601cc0f182950b9e162c1d8809701b2037415182ff02860202039cca71a561e9c039408183d6147c419407380e6397417a8cb910de11b4430883b0f3a14ec58d87b51c8a1a0c695845304de00f458880191eb6018c1458001017a0434362882f1d5e0f645758f7d08ea3b64794868d113212943d08e99074a171c79d8dbb10ca086c0958e730752078444881c480e732e4437846d10c220ec3ce853b16361ed472286831a56114c1378547007a2c4400c8f5b14ea018c14587e7000202f408686c5105e3abc5758f7d08ea3b64794868d11323a6404880bd163600f458880190d1a34ac7ad8063051601641ec810707c22bac23a84d9151a35040f5851f00e6101c06387ab067e01d41e380d901ba0b0c04082fe8123216c4ec85c700e60cac79d8727048209246c8882d1b3236ec1b78119056d02060a2821880e700042e38f3b074a397405e88991d3232e4437846d10c220ec3ce853b0f6a3914341845304de151c145810d0d8a20bc75787e71efa3b64794832b048236441368d99105a04ac6dd871f00420992031cd8f197221bc2368b1508f614f4341803d08ea3b640008f2915d63df40818e9902aa391458d805901022c4469686410426)) (q (ReplayFast.packedGroup 6 0x64a045cb1700022c4c406808a83070b0c0c18475042104f658a8d9102790dee6958b11058e0b3c1bd40c1961a2c7428883f9163603045788b16818322641ba80c101861bac157804e87f31bdc58b43bd91560ef42b442c588e61ec41624269901a09a21e8cb1706ea2c34379877909b50e5600085cf10be0de2045cb130d7e211a01acb1d0116148c1ba83bf00690b7e58986f30af5088609f822103cd0b4e2bc82e1028505ae0f5816a80cf07c4033844483530a043ad414385a60e540a1834703520b7a006c55d161a00341e842b3871e0aca03ec07d16190f462ae8b0d06ea148c00783f880fb030403e437b8bbe06e2018c00114de00c2077cb0d000203ba124c55d084503d61db80f5161906361c8818c814b029404d8248829b0edc2488b0c828705340a1415582aa050a1b2c999118d047608e8b1c8487090c15a402180422c6a096c12d16250bee2c58b0c80df000403742f78002109a00ac37b076d004e009801507020a5a15cc3d108d90a5615c8b1a84b70a541b28b1e826b096c5894115822a04d2147c2f7161905fe17d817e81ab0a3c06a43b5876a2c321b4c369076d122e30583b6890317ec1db447f83d60e443b54323880e0e442c3424f849e0eda0fdc1fb1619058e0b1832287070e0c26444778dd60caa1a9c1230e360d4a238cb0d017908a60e486b70dd604fc28f83e50876104411484ee88df00042aa87af08220fda188c6b714260c42236c4ad04fe146a074c0d304ee09fc07441359a7e2c4c357813488d71ecc153c56d02aa0b640a1c143054d05963838165038a1c040f4446783de0c1a231c383099111861f18991075911566a08b13000220fa229cd41162600046bd829a876f0edc58641438722050a1e5c39107950a8e1c882a285b70e4416d43e787220f9a136c39104d90ebe1c883ae872b0e441ca41b1872206c20e2c391038903de1c880f6829b0e440a642c587220b120aac39102a90cce1c8833283d30e440f4424d8722093202fc39100bd010e1c8804281070e4404144518722139215fc391057d013e1c8804e88970e44329444987221752223c3910b8d11161c885ba88870e4427c4409872210221cbc391072d0fe61c883f8887b0e44281432b87220caa21dc39109f50f2e1e58b1e886b21241b344158a321054436821b017e00046bd44338c2a0e121c8caeb162d0e1e58a880f0c3213c2077c5cf04f607ac28f840307a6155442086eb01dd01fe183807f03750d9e7578475106d05f65888037098501be1e9840f037500c658883d30a3e0f6c26180310dd621fc315806f0d9101ee2018d8e806b01ec1c340118a3e0ffc00b8b1102fa00d2007c00f00220bec2a44035961a2c4413d803485ef0e0417b42bd81760c1a15dc13709110a8e3b5879283cf079c1b3422396261afc0b084ed06322a141c841618e861cfc339415f82261b0a072c7df01c9046e1ff851f010a128408d81470f5a15742cc82bb0376217c15e806308961ebc23f81610446057a0bfc17f018619e2042c4a1028e021431040ef8376184c151407b80f603ba18fcd7b063d053e2ff86270202053a079c0e1091e03ec079436386c62c4a19cc18710e60ce43cd439190ae0e42214c78708431744210438592da268c187434f878621a438a431f90920d3c1c24077962a2b4c18f807688470ffc17882a5162d04b6546812c81e703cc25f441184b20a4c58a440d9332163a08ec11d162a0a5430b85a088172c4c3a180e10601100658a86b30f9e13d219ec66d0525091658d8b131e760b4454682450d7e1bec4fc845702620c0c0e4833d107a0fd427443e783623cec22b84e48757199c13e43638e5a17aa1aac28d07e900060008b0c84cf0eac1aa8266840b08145898d3f09460d8a157cb1d055e14aa1c6c0a507190f7624e82f882c7058c0ac847b1af602fa01ec1210b4e00f21e9c51f0bed00060008b1687970ffc15f426d8a3e09b216dc7b305b50f065788b1686df014c72e42b985861a6c15c40d58ab2131c06a42eb9a7e0dbc58942db85b618bc17543b7962e2c6444443b190261da435f86ab0f950e5616d82eb85d60e52184c2e31d5e3ada121c84904860c2215acd8f162a212418483c9016a0ad21d7c35710421944383856d0f66055416c839582860a9e28882a6871b2c4c04d8718870b213c17c882510910dce0f2807883633ca41d3830b0361080e335820286df2c446958850838f0f7432541b18ca23ca402981b083033a640c3864b1d322c742fc8181038e0faa1b4cb110b5e1d0c2f6808e86c7228c19f40358942051c01a8620811f2c442d7808e86b72c4c3708a8d04b503de794847d06fa03da19bcb1310160cda1a8c47510410d3e1e480b5067210420dcc71f03720cfa1a3c3ed1e51002e1a3800a86971f0c005434783aa1f0a1a0c2cd0f850cfe0d181198232229c41a433987920e8c3f7424996262a3412441c58e0e21ac0e243339db21c1c1ef8331834e0554153814305b221ac2e38f3a8647364458a83a502c50c4614681c8807b00f438f42fd87822c4a17cc455061109be23a826e848f2c7417c830308d506c632585f90e0e07a43d9824703623adc0aa8849054e0e8c0a1843905b107a6794818d831a06c40aa82a702860b640f483331e7618ba12dc437174e096a081c3030e9e040a0e2c3df03890bae7a782de81ef) (q (ReplayFast.packedGroup 6 0x34b411f81d90542087c3258325016a20b43cc81810306212438382d506ce07a2018c02b00322c5c00082df00ba203437981ed05922c640a48b1b01822c3445485e50172049c3c282690cb608b4119842a8057144400c8b1700020b7c02e801d1e520f0476c8dbb05923914005832f1a7e11ec40681ed1cba2c6c0608b0d014a035c65c85b1194e1a0c1ec80bd0f2221bc4458b111a5a08fc4088e99064a192c1d381870f3209bc15a865106a21c1c1b381e8803b0b2458c8149151a270c00e4019962e14441648b19101a052406085e501e2006458d86bf151a0f640988041005305cc228401d8aca2c5c379842e803300645788b16803300ac588803100520bd41648b1916361afc5468b0d05e62c5c379880d10b2007401e89d907f61bac1e9801915a61da4080808a807b0f6c28f86bf151a18ac21e83d508f22b545258a26803b0bd41648b19151a2c5c42c8f29101a1bcc6dd8b1b170a3b6428f802b1a5a087c01880291622050400e81e11c8a052472e80c114ca27641dd851108760afc22280fb058e07945698eaf070611c474c83eb0f3a0564197803d03c2030458688c10762032a01ec0d1007a21944fc89f5105a1e6479d828d0616194407b403d81820fac7948dbb162e0b247228b191cba1afc5468b0d01a2219441687990616194402f80c106060fac059883d109a13a41fa80f714420b4401e405f82260722015c2f505922c640a48b1b0d7e2a3406086e106e229d428889d90776147c21d85ab15aa175c58b872d0056243c0b48175144204c422c803d88ae07fa018cb17161a022417a86bf101a147c02f803d04f6189401887690f920daa01ec2f500be363c1648b19151a216428f880d0de60db40ee8e450292397458d80c1162234ac57883710c6e00ac10f8ed90a22275c4ea843d088a02bc0b18b8505e6108416384711d323abc6538dbb031e32e43ce80d1007a0cbc17b824510ca06c202fc2c916322a3428f8b0d0112008c00d814916360fbc0188b1106e218dc4eb89d500be108405e810c806309ec0a3821880530bd41648b1902922c6c35f8a8d01822c34014801f000a11d458b86f3101a00ac2888af1170a0bb41798ad300620b2458c8a8d10b22b4c6dd8ed91a5a087c58881470a3e20343798e4516361afc58680fb108a0b1c3ce81e502b20cbc10780b100f60a8411a83d30dd610ea03dcd8f036e03440808e9910ca1da403d420f95a6147c40686f316361afc5468b0d041e03bc126838d0dfe276405e80cb0879083e5698dbb101a1bcc58d86bf151a2c340db80d11d3221946c7880d0592391442281c900f61da42e44031877629940188601041e03042f286e2841f08ec126804083cb2a3440686f316361afc09841b7872a0de43b4823a81f70b2458c86bf151a030458685b90c0216a439e803101f6175a03dce5d0f3214042a5882f0a3e3ca458d8b0d1af60f4c2ef86eb0e3e3abc03d83e704ca3cea015c2f505922c64546851f101a1bcc0a48b1b0d7e2c341b88a750c6e14444eb89d507761c1421e8b8505e610842d5838108e20c1c56a818f0262032c015811303920a642fe86d707ca08a420080990fd61f9c20d81ad036e0a1a089c80d0d7e02c430b82a109de1f5c1f2402b8b721772014cb1703860bd41648b1902922c6c35f8a8d161a147c5c2851100520a0413d8b1106e229d431b89d713aa0eec382843d084216ac1c1847115aa078c0af859d03ca02643f280f880530b2458c82f503862c6c17986bf0a22063c5718ae705da2e1428f814901822c34014800107ca083c30986eb0896074c21e838308e202e456a82350bca07945888179039900a654686f30d7e203427682df05922c640e1800302922c6c0608b0d005600fc01b8b110e7e1d141b88a750c6e275c4ea87050bae10f4210838308e22b54339802902be062404c84af09de19b414983e48057017454686f309da070c58c80c1161a044c3a3837114ea0eec06685d705fe00aa0f2c80d00062c640608b0d14ea10842d585d702be026419e84ee831f147c5468147027e2c44183870506e1044e02e84ed01822c3458881e5031e0f6c53283bb019a175c1ac811285932c5c5788b1b161a1ed20d4c3e30925052658d86bf151a030456989210c3a05242138b170de620343bb889f0f7e2c5c26280c1161a02f41ec8131089e05340d4828101ba08c431d837683532c341ec80bd162e07ac12c82bb09120f3c1bb414d8c0a05320a4c1a90c3a03044908ad301362c6c35f8a8d161a11ac58c8373017a2c5c379880d0eee0b7c30084ed0f7e0524181851115c622644b185b50ce61bec1d587d50c06176c16483910e1d11ae58d8b0d0f6a0dce5788b168353000428f861d0182248456981cf16361afc5468b0d162e1bcc4068777113e1efc0f5825903ce19f43098147162206a405e83d902620a2c0838af105772c3422780dd01b212220d4c63b03520aea089c03702260dca213caf1162d0b8e0a8830b0bf20b5415387b305c60c7c75b44238b56145a134c26916290b1618582c480f72c3413d80c108ea3abc28f8d7b06f23a641858651054e1ecc38385f902a221cc2ef83c9074601ea1fcc0c108ea3abc0a8831f0bf20d9c184818c858700045888b0d162e0b0c20783d30a222bc458d881685871bdc58b400b800234fc00542119e7611aa0c9cdbb0002) (ReplayFast.packedGroup 6 0xa5438382d503d20d9c6538242803b397458b8af116362c3428888191c8a004c3258019017a226474c800b000e34fc2188dbb065e030458a84751d5e3b64794801d0aee32e4445821310ca20b43cc836f052a17e4328870703d20d9c42483a90362093479d401d9cba2c5c5788b1b161a144440c8e450026192c00c80bd11323a6400580071a7e10c46dd832f01822c5423a8eaf1db23ca400e80c1162e2bc458d8b0d0a22206458c801900162c5405c8787017a226474c8e45000e34fc2188dbb065e179423a83d91d5e3b643798e5d151a1c84214835d0db21ee46968303058e084c43281b11e760fec048830d0f4207dc0fa8612803b32e4445821310ca20b43cc836f052a17e4328870703d20d9c42483a90362093479d40138a22006458b8af1161a2c6c05e88991d322064722800b000e34fc2188dbb065e2c640608b150bca11d47578ed91e521bcc72e801d197215dc0098b17018200640058b1516362bc45868511003a32e42bb881310322c642f28ae315ce1bcc0038a8d0146275c35d831b099a1dbc18e82fd0cd2165411f865f0cae1974081830f0462118c3c2844308821a1429c88068027044439084290f0e1ee45888d2d04360b3c109812910ca065c416879902de10e418585f9088e1944009401d961a002c3418d91194e064a009c707042100260cd82a6800f006428f8b1700162c5458680190002193428881eb15e2001c58c82b907862c6c01c82dd003a12a400480c300661c0c35181ad03560d24174888d080609dc456400996320b741e18013057207ac375844b06560c1c29b81e700e22004189825f01a6033c34f400780162c5458680190002144400383d30892173c58d4007803200040058b1503d6144457880311d3200b41d18003018211d47578dbb1db2093479d8b0d0c9a35ec6c883a502b634ac10f80bf10da219416b8b1b1cba20b4185803d13b2101c202800708c60a5c72288850f3204f443981b10c9617e41f68327077a0cca003c51100162c545868019000200b45888b1b15e200f431b82f5080a101c2d6876303c635ec695821f017e21b46c883a502b636ec43282d7105a39740f580311d320e8c06084751d5e2b8c573824d1e76010456a8ac708820e0402281ad035606740d9808104960a1404c825904ae0e140038019080a2c3420385ad13b2002c58a81e30006030420c841d064e076c181830f07c61c540048822800f3ca401b8f4b1e9a224c2878a431482080c0034041803200f42028af1161a101c2d689d9018214440058b15000207ac23a80311d323abc6bd8d2b043e02fc4368d91074a056c6dd886505ae1934016882d06162c6c0f18e5d0746006c0018ed9049a3cec442813d00a617e402080c108ea3abc58683ed0c9e06c4318834f1c89010601b8f2900820c9c28a403d8182144400c800b162a00040f58af108ea00c474c8eaf1af634ac10f80bf10da36441d2815b1b76219416b8b0d0c9a00b4416830b1636078c72e83a30036000c76c824d1e760cac3528ad5009a215c442813d00a617e4020803707da193c0d8803d0c6101360058b150002144400c832b15aa07ac06086a508ea3abc1268f3b1af62a341cf89730606193c35a8199006d010672e8b1b1d5e3b64288800b162a0304794834713860ccc19383bd0c6a192c01ec3e305523912018cb0d007a2c6a016c02d004620bc1e480050182144400c800b162a00040f58af108ea3abc6dd86f3049a3cec586864d1af636441d2815b151a2c6c72e80ef162234ac53a821f017e21b443282d7105a00f474c80371e52270c26281af064e210c1458059017a0f641f0844f0ec601d41b287a1078e12f40de873304a2092c047805b0082002c58a801915e22c6c0778b110e7e00046bd8d2b043e02fc4368d91074a056c6dd886505ae20b472e80c10a2211d47578ed9049a3cec5868885027a1d9c0c180310bf21c1c0b283df054e1ecc79483d11d320ef43258e451031010656a83e907e21ce43c387eb015100f62228899080e0a0a01bcdbb043e02fc43688651db22c341858651054e1ecc38385f910e61e647228818806307ac43981f91d32192c22283751c8a101c2028296805b0304288801900162c5400081eb15e211d47578dbb1db22b8c57386f3049a3cec586864d1af62a3420181c300ae0fbc14081dd162234ac33e80f90642087c39c80bf0e3a1cfc3a28299082a221423e830510ca1c6c09e8055074e242c2868f29163639743b381830ca203dc74c8445080a019a00ecb19078600e458a80010a3e19340f582b1003a230c1f7827704fe19f40f3802d0a6e14cc45680e9062a1a8c156807e805b2c6428f8b1503d610f403086eb083e1b42015c7af01de03ac588801f009a05f40e880370956049403c401d856200e40b540198dee2c5a005c00b033e2c5a005c6bf151a03045868b1b02920b2458c801903da2c5c379880d001607cc0f58b7103de2b4c2f2836b065a1b1c04c81310056006458d81ef03e62c340e5801d10be0dfc30983d90a220e4a015c12715e214440a5861307b202f41d68393021604140af846701b2037406d820d005a141c0d68600803b2bc458b400b96360f04586851100322c5c01880c511323a64015801d1e523b646dd82c91c8a002c19786f3101a0004300847b1632052472e80c11d5e179405c86ed099a)))) (q (q (ReplayFast.packedGroup 6 0x147c65c8b1b002e1bdc5788dbb000e114c58980011af635040058cb9059a048c4328b0d03fa2c6c3da8e451cba1e6405e88991d32030423a871b0b063abc18583810a3e01641ec8ed909fe0f9401b8b151b1e177c0a885f90e0e0f7c01d86f7000e2c4c000851f161a13fc1f28a7515e21ed457380c1039621f42d585d70082039c0228279031211340e040458dee0e041bf81bb161a001c58983d900b2000428f84ff07ca00dc58a80bd05ee13f456a80c1070619ec208804510ae19cc35b83f709d6168c3f5867b000e2c4c02c800101822c34372867304520784099809906b20c5c3f381b503fd011604386f709fe2b540608383000e2c4c02c83d9161a02f405b8969013213ac18187e703c20a2c144829104e6168c13a87eb0a8204cc1fe853e8083030443e8af10dee2c343da8a750b56175c23a8eaf000e2c4c0008dbb08a635ec6a08cb9059a048c4328e451cba1e6405e88991d320f6402c80371b1e177c0a885f90e36160c1858ed90e0e0f7c58a8ad507061a0c2cd87f50fe6329c2d184d1022a192c18f83f906ce3ca41a381c510b23cec16884d9142a0d540ff403b837e074c1c788171e5234ac45181b90075005e02081bf03961bac42f843c80132c4469680090c8209ec0a385cf102e01bc17d817911460fb419f801710be3cec3f8836f0c960f9403485f90a020112021c32300860e4c1fd8613018e3cec1e98b151b1e2c446958eaf0bbe228c23a830b037239741b7864b0bf20c7c383836707be07141a3818c808b10d40e240419b76001c2298b13000235ec6a082cd0246219458687b51c8a39743cc80bd11323a6406084750e36160c757830b07021a0c76c81d3102e34ac451804103d62c546c7838f0bbe3ca40dc86510075010672e80c108ea36ec0038453162600046bd8d41059a048c432871b0b063abc1858ed908a23cec6538073022a01041c78b15007a00e2020c0c108ea3abc0038b13000239743cc81510bf2160c185870707be192c28f8b0d1e5200741fc864d1b1d00ee32583f8806f0a2c11281048013114c58980011af6350465c82cd0246219438d858306163ca4328851f161a2c4469682c30c8209ec0a3817911463cec01d81cd034604644178008801707f400580a3008201da005c6f703fa001c58980c1161a02e4390878703961ee428f800b07060e0418384670dd604fc21d8ad5008a1bdc0038b130002030405c81cb15e2002c233851f07021bac21d8ad5060e0e0c5868b1b017a226474c8dbb08aa2064722832f0f0e1c840fe87b908ea3abc5738d7b14ea08042d5865f0cce199472e8167070a18c431a830f06fa08a40f0897512e22c54306824d0aaa1d2c3608f3b1a5604cc01b873508263ca2022cb1104f6210418b8b1502ba187c355846e80831bdc0038b1303d62bc40188e99018211d47578453161a275c28f804110da11546dd886505ae004c416830b163600646958e5d049a3cec76c8d41007a0b1c16780391c8a1ed2020c0010d26203c394865b04b203e201ec0c108ea3abc0038b13000235ec6dd84531a822c3458d80191a56087c3ac87bb06a60c2c09188650e3602b472e824d1e76147c3268ed9027a014c2fc870707be00f472287b4807b030423a8e5d00a617e43838b1b0c9600741de83ed07220cc201cc00708a62c4c0008d7b0246219422a832f018211d47578d91027a014c32581b10bf20c7c1f6803386ce0712016c3070895006600083d30b9e1122009c007162600045868b1107a611242e78b1a8017030405c8b1b15e20f6458680bd0f0e1c840fe87b90dee001c589800106460e4c021861313b20f4c1478b111a562c5453a8a65058e397453a86f715e236ec0038453162600046bd812310ca1c6c58d81cb018211d47578ed9161a002c1fd8407080a1bac79d83070b5a07c442f807d0bc2103474c844304820f0c0b68d8f1c8a0b9c2ef871f04ba06c2005cad3101e2bc437b80c1161a002c0038b130002147c30f8ad301822c341c1830708ce1aac09f843b06220f9411a801280170afc027825305da284c0054013882213ba005c1a90725001e00989c3162e1bcc58d8019151a03045868007076e0f041a18779085e0bd4490814d089d001e0168007162e2bc476c40079b76144458b8b1b00322c340198e5d000e34fc6bd829b0016364458a83a50e22219421882d7105a006406084751d5e004c1f689c3162e1bcc58d8a8d161a1df43bc82f5017a17cc74c830b1a7e35ec14d8d91162a0e9438888650f32030423a8eaf161a147c126864d064e22ac43985f906660ef4325821b027900ce58c8af10f6900b60098b170de62c6c00c8a8d161a391c722877d0f69004e58b8b1b0016001c69f84310032364458a8b0d0a222bc440c8ed91d5e2c6472280bd1b7622641978e99002635ec1d284470a3e0a6c3888f3b0c9a219400e821b0279007679480c108ea20b418586511cba2c6c325836f036217e40568707077a07a2009c51100322c5c5788b0d163602f444c8dbb10322c64060800b0bca0f647228ed915c62b9c3798007151a004c00e80a3014e275c35d831b099a1dbc2ca8b111a5a00b440982fd0cd210b408185bd0cbe195c32e830f0462118c3c287970f2a04ac45b87da805b39743258e991a7e10c419780c108ea3abc7948b0d0d06364465c888b0426219441687990302) (ReplayFast.packedGroup 6 0x17ba00cc009000e2c4c58680210032026430d828b0fce2c6a00cc0071626000437b802103d600246dd8af10a22026c6bd8d41161a00643718b1b00562c3400e80bc80573ca4126851f118200c479d8e991cba00ac0ea813c80573b6406084751d5e001c22a845310da21943ae83a70616194458680530bf21c1c3d9818d054e3d2c7a68a4300560ef200ec00716262c6c0108b0d003a0a2c1ec80590129007628886f715e22c3458d88991d3239740048dbb000e114c589800101360064371886d10ca030423a8eaf1af6350400e85f900a6075409e401d800e2c4c00485110dee2bc4060802100322c6c76c84751b761154229800101361b8c43688650eba20b47578b0d11323a6418583ed06660d9c72e8d7b1a8200740ea813c803b2c3444c80071626000474c80c112422c343da8e450c9621243a585010c0614bc3264019963600240608ca70066184437b8dbb000e114c58980011af635040ea812310ca1c6c01081eb124211d45788ed90a222c3401c8f29049a00640188f3b1a563a641678683017a1ed472285830076001c5898001049a3cec586851f03d623042298d7b0246219438d8eaf007a001c2298b13000235ec09188650e363abc06086ab003a098c19f403d827a007201dccb908b601243278117030e0f741d740398dee00840f58af10a2200e40188e988073397400480c11242329c01981370c221bdc6dd800708a62c4c0008d7b1a8207540918865004207ac1d284751d5e2bc42888b0d007a17e4029813d0e3e00ec6dd80071a82075458980011af600e4586403b80e632e439587b505023914244879904aa00ea01ec0c108ea001c58980011af6002437b8dbb08a6350465381d506a63abc18583ed0066184401083a512422bc476c8511161a0ccc1b3803d0e3e01046dd80071a82075458980011af604f40608b0d19721aac131833f059e00646954041807201ca01ece5d0012030465380330c22008457886f7000e2c4c58680bd05160f6402c87b51c8a192c42480950e9500ee3a588728073048408b833f059e0064695403380121bdc6dd800708a62c4c0008d7b1a82075409188650e3600841d280c108ea3abc5788ed90a222c34062863b197213443418115074e00cc6c884250f622c6c44c87b51d32391418582f906de0d441b3870706660f7c1f681e880672c6c00486f70a222bc4010800716260a2c00081eb039e2c341ec80590fce041c065822705760bcc23b40218182002449084751d5e1bdc6dd8af11db22f1c5718ae70a22026c0038b13000235ec2298d41161a2c546c786e30c3a2b4c65381d50246219458d802114fe39741a9803b07da00f40038b13000235ec37b8dbb08a635040ea83531cba29fc091886515a6030423a8eaf15e23b645718ae70a222c344078805017a32e4268835f11321a0c3da811512c63a6472280530072192c50a85f9063e3cec019403d825e11a40208a13142e031431d82b312c63cec44c8cb909a2109423e896d1d321a0c08a82c480772c6c57886f70a222c3401d8e99007a0f6201dcf2900422c6c0608009162a329c569861d01361b8c23a8eaf1b7600ec0038b13000235ec2298d4103aa0d4c72e812310ca363c2ef8af10dee2c3431d87f31972134423486830f6a04544ff8a171c8a027c3258f4d1e760b8a01dc3d91e522bc476c80c108ea001c58980011af6002437b8dbb08a6350458a81d500420d4c757830b0ca2397453f8b1b0c3a026c3718d8f12422f1c5718ae70a22073c5868611008208f440780bd0ae61ed4327874b1c8a00ea020cb1515a608c423487fd14260d7c4b140219636001c6a080c100122c540ea8ad30c3a026c3718d8f124211d475786f71b762bc476c8ae315ce14440e78b13000235ec2298b0d004218ec3958387070a1b7c1ec86111cba0d4c3fe809701fe143c2d78041018200244908ae315ce2bc437b8511161a210c262839306ea11c41d68365078610fc1038ab312e20e62020cf29007a3a641858651007639141e182dd08e20eb2010cb1b00121bdc6dd800708a62c4c0008d7b1a82030465381d5024621946c785df0e3611d47578af11db214440e78b0d197213442128683017a0f6402c87b5022a2264722809f074e3a6419c80390bf21c1c1ef8e5d0c960c7c1b381e907da13140e281a7089e3cec0aa83c701260ca416c8267034a1ec417080290af207bc40b8020807b0dd41df8323076500ee6dd8453162600046bd8d4103aa048c43287991e52177c06084751d5e3b6458681510bf21c1c0f481a106ce055442482d90c961ecc1bd8f3b017a103c3fc4039830e0d5a01bc1cf0c4a112c1c181368057192c72287b4802f07ec00c855b000207ac588827b00550026288800880172c540df86e30d79002637b8af11b76001c2298b13000235ec6a0800b19720b3409188650e362c3458d87b51c8a160c05e88991d320f6476c80c100861bdc0038b130002147c5788dbb08a635ec6a0800b19720b3409188650e362c3458d87b51c8a160c05e88991d3201641ec8ed901820e041bf8eaf08ea0c2c72e80090016397437b8af1161a02f465c8b1b11323a6406084751b76001c2298b13000235ec6a082cd0246219438d87b51c8a160c757830b1db2005c0a58147027e34ac18388a30396049c58a824d007a3cec01c401780161bdc578837f0702)) (q (ReplayFast.packedGroup 6 0x2c5c36e889f162a1afc40680250e8617ac06b827d0712191c3224025860213b406b8a49082e0f3413e401b8036157458d8b0d163202f417880328037058454684ec80172c5430f87130055000e58a8b1b003e008458b801905e2157458680bd07b2096c36e86bf101a0014001839b0016008400f839b162e2c6c58a88030ffa0092005c99115ca00940b0833706022924071838b0ce600fc072400380422c6c00f8007197234fc4458f3b00463a64002800308ea3abc6c78cb910de058c6dd834101a2219416b8b0d0f6a39142c1830b1db234ac1ec80bd0d06128c58b8b15101a1fac00e4003804211d40118e991d5e363c65c886f02c636ec00f8d3f0682222c068886505ae2c6c58687b51c8a160c18582f11db234ac2ae83d9017a0d9458a8007162e227c00c837f0702096c36e84a30d7e203400288a9073a35ec3ba82eb040a061c2fc870707be00a401880030036012c0af809d01420b2c13083190e7e0c0c4b1833510a60d84211800a806335ec586868319723cec23a8eaf1b761fbc3d882f906ce21ac2b8814305c215e4653829e805311d47578dbb1a7e32e41a0888b01a221940c385f91b1e21bc0b182d70b060c2c38383df1af62c343418f3b162a1e946d387b105f20d9c435857102860b842bc8ca7053d00763ff832d1af60074653849d0132061c17c815f0bf20c241b387ef07be21ac14f857105a50096178855d161a02f41ec825b162e1b74406844f08c22ba4111401985e2157458680bd07b2096c58b86dd101a0e844cb8ae90796054c4c88ae50ffa088a003c0250aba2c6c178803716222c5435f8b170de6008400f880d08c6001c3558b1704a6062c1ec8019025a01740144019803203fc3348a150519001e0038af1162d001e010855d006a2c6c1788b1508e20f641b28463006e2c4453a8b17113e1bcc011880d000a2c3422780390396001c01085e50069001e134800b0132057c064826b01ba0bfc06c81e1028a00c400340399636157417883d9003e2c5c3798467162e2c54406802900ba17aa01bcb171636130400f82f1162a2c342fa82df00ba05fc01b830700c611741ec833a806f2c6c58683a0806b2c3458c8b1b0f6a2bc458b403387861182018cb150ed20da415585be804b2c6c58685f50741008e58d83b480432c7458d83b4803f2c6c00f82491635007e58e83b4803b35ec6c78b151b760dea002cb1b0a3e00741ff80850009005e5898b1710260ffc2ae86f305e22c341ba838106fe1d841838b1d0da616b40e586790aee136402e831d0171004e58682bd074100260fa8286800b005c5898b170de6008400280310042001400b8b13162e1bcc004880d151a0822004c017162200840028b13162e1bcc0048a8d086d002600e8f290bea3b642ae8b0d1d5e007c012817b076a3a646dd80171a7e2c44695821f0eca0d2c40c8e45065e084c4328583061619441e48013076a3a6458685f50aba20647228b1105e2002400b8d2b1d5e3b6401283bd043e1d9458984a31a7e36ec72e81c68027004c38385f910e61e6472e4013803a3ca400f8023105e068458685f507420dfc1ec8021000a0ffc00b8b13162e1bcc16d8a8d1e760b0429c846508be10f40ae822b045e16241eb8813002500c658b8b13162a20345468208804300d4586400596220174010801716262c5c409805d0aba1bcc2fa8b0d05e2001405e83d90cce1e8403a84d9026a0062010ce5d002e34fc5888d2b043e1d941a5879d1626128c2fa855d161a3abc178801f004600744178f291db200940bd83c91b7632e4341881907b20ed44518e4500ea3a6411c832f098221943608f3b0f320c2c43986510bf215b438382db06ce082c424401d802e2c4c2fa80050aba2c5c5868b1b05e2007458c802108c60dd41c0837f163a210c05e83d9089e0d941e38a6f006202c4055897309020fc41f483f30a5e023407e811f061e00cc588803700ba199c03a84b9098e12142f2829d04d207ac1514037802e2c4c58d82f1004215745868375003a118c0188005163200dc3798b16806f2c741ec80bd06ca210c1f8852f016202ac1f48a6f1622270c5468363053a2c5405c84090d76278c3b940338c6609c2018cb0d0aba2c6c178801d00420e041bf801706ea2c7405e85f50ec6113c2318005006200e425c84c703922c341e3855d16320f6417880bd06ca210c5898b170de629bc07082df00662c5413881d301ea00da01cc005002e2c4c00e802116320dd458e855d16360f641788b0d017a0d9401881c90bea113c1e3876308c62c5c03a805d00a20c1c33781d314de1bcc0198761092a0b7c07a849b162a035401bc27b0276147c10a40339632210c0768b131622043c14c85af0816200c3fe84df102a24441038915068a25c42434031802e2c6c17883d900420dfc1c08b1716362c4c37989c3151a0c9c11b82c100ea0bbc02e8157086e018c588402b9626204c58a832d014a1b8a010cb0d163617d41d0401d961a2c6c2fa87b480331a2c37c4017961a00d41248b1a8027014408240099632127c1584007841a2dc410b4001818217940038b13161a1bdc00c8b111636000400b8b148003002437b800700322c4c5888ad30c3a026c3718b0d16362bc428881cf102e00645888007162605dc37b800103de00245868b1b0b9e09ec28881cf00261bac01b82870fe6) (q (ReplayFast.packedGroup 5 0x2c5898b170006093c1ff801106ea2c74231800d000e00545d68483048d00160078b1100060edc004800b1626001c0c28a7506d1000e0068003000a1574586867d072e0fbc10e8225017a0f64414401184da000a007c00700061d84136400d801e0edc00482f1000607ac0068b1d000e01940a5800b16260614002855d162e2c341ff82b704da1a940a2814706fe0c1c588824f0b5a009c3ff873906421d143a0801101fe18d42458433136220aa008c3d909c1003e00482f1000607ac0068b1d000e0194002855d161a0ffc15b851f04da1a940a3837f060e2c442d6802707b20eb40088007030a00240058b13162e204c345835b001d00460358376801f2c741788007060618d41cf848d0699002e178800700062c5c0368b1d03d60032004caf1162d001e1ff8b1b00160bc40038b1d0006157458b82a5001e0edc004826c801f003c0058b1705e2001c58e855d054a2c4c40986f3151a000c58681eb0a3e0e5c13686a507020dfc11082b70b5a065438a81350931003e2ae82f103be000c0028b0d16a60ee41e3800f000e2c7458683c316320bc458b855d054a002c001800904d9003e0f5847f0a3e0e5c136853710020e0459481e7005a09dc017816a80132c4c58b800903a60c6c00b8b1080132c5c2bb85e51626204c00181110852170c5888b1307fe2a343b0837f07022c5c3798b0d07ae0574004827080170bc42ae8b17161a02f457887630742113c1e381df0aba000c23f80d507b22c3405e800f03c60014005400f83d6000a005cb290546042402881c302720c1a003c08300072c6c0018b130492157458b8b0d163a0dd40038af1001d001e58e8375161a001c157885e800f2c5c58e8b1b05e22bc40064003962a2b4c00f8b1b162e2c544068b0d000e1afc0018b110bea09ec0098a8d0016001c2ae8b1b05e2000c58885f500262a3409d8b0d089e075c3da8b1907421d841ec80bd04f62c5c44f8b150d7e008c010801f101a0644537811d0ea203cc172884d0de2072411d8209008e037c06684a6801700443d686f30ed2053a001c007003e2c5c0058b151636007c0108b1705e2157458680bd07b2096c36e86bf101a006c58a8b1b003e00840038b1700320dfc1c082f10aba2c3405e83d904b61b7435f8023101a0d9400187610bea09ec54680bb14ea1ed42ff86d709da04c4339870902e20a8414c828d023a0d341c8811a80072c5458d801f0042001c58b8d8f197221bc0b18dbb1a7e0d0444580d110ca0b5c1ec8b0d017a1a0c2518f3b00463a6423a8eaf101a00146958003132e3b643da8e450b060c2c01287e90039009600f8b1b161a000c4cb82f1089e) (ReplayFast.packedGroup 1 0xb170dee000c58b8001076d000e58d851f000600441ba8b1d00120bc458683c5089d000e002800f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000804000000000001000000000000020084000000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000804000000000001000000000000020084000000420000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000804000000000001000000000000020084000000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 86, 91, 101, 156, 206, 215, 231, 235, 251] 0x800088000804000000000001000000000000020084000000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
