import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16ced229c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xbe1642b817) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c4b857)) (.fork (leaf 0x15623c45883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433865) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f62f45d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x87)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b617c2e85b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f636c4d85b)) (.fork (leaf 0x14224446889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca1b434865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1181e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1776e72a2)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xd618c2582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1121a1) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xce19431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d42a835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2b3)) (leaf 0x1722dc54839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722a452889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xee1a433827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea35462855)) (.fork (leaf 0x14622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x172ede2a0)) (leaf 0x1e62d459893)) (.fork (leaf 0xee15c23817) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844e891) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842f85d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ca38c62865)) (.fork (leaf 0x1422644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x72064)) (.fork (leaf 0x1da2b45582d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1568fc)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b616c2981b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23746689d)) (.fork (leaf 0x16625449883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3346284d)) (.fork (leaf 0xe21bc35867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1181f7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1422744a88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e636c698c3)) (.fork (leaf 0x104a07) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17aeee5da)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642b849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b234464889)) (.fork (leaf 0xe21b435865) (leaf 0x12681c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc33857) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc588af) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x10e1b9)) (.fork (leaf 0x10815d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2744a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2b45588b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2844f81f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15224444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc48831) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 57 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16fed829e)) (leaf 0x1762d4598a3)) (.fork (leaf 0xae14c23817) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee35c63857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19a31461845)) (.fork (leaf 0xe21a433849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f891) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5b036)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b61742d81b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a228448889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b633c6584b)) (.fork (leaf 0xda1942682d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x179eec2a4)) (leaf 0x1ea2d452895)) (.fork (leaf 0xb215c2a819) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4788b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b232463889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16629451883) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c234466891)) (.fork (leaf 0xea1942a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc5582f) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2bb)) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742d855) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16a2744c895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x2023045f8a1)) (.fork (leaf 0xce18c23827) (leaf 0x122814))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 57 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1518f2)) (leaf 0x1762dc59833)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e324638c3)) (.fork (leaf 0xde1b43584b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x105145) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844e821) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021842c821) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1722644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc2a835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1578fe)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622a453889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1bc34867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235462895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xee19c1b827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17def45e6)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b21842c855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f637c6d85b)) (.fork (leaf 0x11518f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe61ac31843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23a472869)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846f8a1)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b45582b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123816))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14227c4e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be3646b857)) (.fork (leaf 0x1922a444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1942a845)) (.fork (leaf 0x1822c456831) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 58 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14f8ee)) (leaf 0x16e2d459893)) (.fork (leaf 0xee1642b817) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15626c45883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219c32829) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f899) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x5602c)) (.fork (leaf 0x10d1ab) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15587a)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2581b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224446889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b42682d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b432845) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x152874)) (leaf 0x1722d452895)) (.fork (leaf 0xb215c2a849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14e29451883) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe61ac32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x2b7)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722c454889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x118a2f)) (.fork (leaf 0xee1bc33863) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x14624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x173ee02a0)) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x20238440861))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1aa33462845)) (.fork (leaf 0xf21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227448821) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1021842e851) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22644b889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc32835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x79072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x188f0a2ac)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a625c49883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2bc53827) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2ec5783f)) (.fork (leaf 0xee1a433863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3345686d)) (.fork (leaf 0x1ba2844e895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e634c49853)) (.fork (leaf 0x1021f43683d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1538f6)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b21642b819) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f63746d85b)) (.fork (leaf 0x11018f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43582d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe619c31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23a472869)) (.fork (leaf 0x1762744d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc4782f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1171b9)) (.fork (leaf 0xc217c2d81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1141df)) (.fork (leaf 0x10e195) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1021c428831) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762b4558a3) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be3646b8c7)) (.fork (leaf 0x15226444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x150870)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2744688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0x124818))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da39471865)) (.fork (leaf 0x117197) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x6704e)) (.fork (leaf 0x1da2b45588d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b617c2d84b) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da334658c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7a0d416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed5d8)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21642b819) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23646a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15629c51883) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1a233448851)) (.fork (leaf 0x1ea1d432835) (leaf 0x12d82a))) (.fork (.fork (leaf 0x107151) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5388f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2bf)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c4784f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x129822))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x110a1f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023045c8a1)) (.fork (leaf 0xee1bc33827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x112a23) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822c457831) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 57 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 7 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x176ee62a2)) (leaf 0x1e62dc59893)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x10e1a1) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xd619c32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da39452865)) (.fork (leaf 0x1722844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c234467851)) (.fork (leaf 0xf21d432855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18c7112ae)) (leaf 0x1822e45b839)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2644a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22a453889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x17e2dc5783f)) (.fork (leaf 0xde1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3646a895)) (.fork (leaf 0x20220438861) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x154878)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b21e42c855) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1b634c6585b)) (.fork (leaf 0x14224447889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x19e3346588b)) (.fork (leaf 0x1da1b435865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2d45689d)) (.fork (leaf 0xea1b434865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239454869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1b635469893)) (.fork (leaf 0xee1cc2b837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023846c8a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ee3646b897)) (.fork (leaf 0x13623445883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b448831) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14f86e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xb215c23817) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ae34c63897)) (.fork (leaf 0x19623c45883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c32849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x4e01c)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x181efc2a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61742d853) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16224446889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b63346588b)) (.fork (leaf 0xda1ac2682d) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1d436865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e635469853)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee15c1b817)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1776e75cc)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642b855) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c23646a899)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1131c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1141a1) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xce19431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ca31452865)) (.fork (leaf 0x13e2744d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11620c05803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x2b5)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742d855) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2744a893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1d22a452889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1161bf)) (.fork (leaf 0xd219c23827) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1aa3144a855)) (.fork (leaf 0x18622c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1736df2a0)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae15c23817) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744888d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844e891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1021842e859) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1722644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc32855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7506a)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1887092ac)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625449883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2844e895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e636c69893)) (.fork (leaf 0x1021f43685d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba15429815) (leaf 0xea1941a825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x153876)) (leaf 0x17e2e45b837)) (.fork (leaf 0x1b21e42c857) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1111d9)) (.fork (leaf 0x10d18f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43584d) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1c61ac33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xda1341680d)) (.fork (leaf 0x17e2c45782f) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1111b9)) (.fork (leaf 0xc217c2d857) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de37c678cb)) (.fork (leaf 0x108a0f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2b45582b) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x18e31461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c69897)) (.fork (leaf 0x19224444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c4568a9) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 27 1 2 (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1706d929e)) (leaf 0x1762d459893)) (.fork (leaf 0xee15c29817) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744688b) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d2394718a5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x5d03a)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1857032aa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2581b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e635c698c3)) (.fork (leaf 0x106a0b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a6ed2a4)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642b855) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d432855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x12222408809)) (.fork (leaf 0x17e2c4578a7) (leaf 0x157ea854e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bd)) (leaf 0x1722d44c839)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3446784f)) (.fork (leaf 0xde19c2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x10ea1b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2023045c8b1)) (.fork (leaf 0xee1bc33847) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63d479873)) (.fork (leaf 0x1be2844f897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10ea1b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c457891) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 57 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1766e52a2)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2744680d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac3184b) (leaf 0x12581a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b22644a889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d439835) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18bf102ae)) (leaf 0x1822e45b899)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3746689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722a453889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xde1a433847) (leaf 0x121812))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2744a88d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235462855)) (.fork (leaf 0x2022043c871) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 56 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e6f52a6)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b21642a849) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1ac3282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239464869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea1541a815)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5589b)) (.fork (leaf 0xfe17c2d857) (leaf 0xb4561234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61dc39863) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x123896))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b235c63857)) (.fork (leaf 0x11e23445883) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c456891) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16f6d729e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c4b857)) (.fork (leaf 0x1962ac45883) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f891) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xbe15c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x5702e)) (.fork (leaf 0x10f1ab) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61742d84b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16228448889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10d19b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b635c69893)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1528f4)) (leaf 0x1722d452835)) (.fork (leaf 0xf21642b855) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a232463889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629451883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d42a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc558a7) (leaf 0x1576a754c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2b9)) (leaf 0x1f22e45b839)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22c454889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023045f8b9)) (.fork (leaf 0xee19c31827) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba15422815) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x151872)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2444680d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a432829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844e821) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1021842e821) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2f45682d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15787e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3546685d)) (.fork (leaf 0x16626c49883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e4748d9)) (.fork (leaf 0x15229c52889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd219c31847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2844e88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xde19c17827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17def42a6)) (leaf 0x16e2cc53837)) (.fork (leaf 0xc21642a819) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x11318f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b435865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d893) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469853)) (.fork (leaf 0xee1cc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2c45782f) (leaf 0x15aeae55a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xc217c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x116a2b)) (.fork (leaf 0x10f195) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c631461883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19226444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda19426845)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1508f0)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae15c29817) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0x124898))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10aa13) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13225c4a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d439835) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x6a054)) (.fork (leaf 0x15a2ac4682d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15687c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746a89d)) (.fork (leaf 0x12e25449883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x19a32c6288d)) (.fork (leaf 0x10616d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x16e2a4538a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2744d895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e635c69853)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda19416825)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17aeee2a4)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1b21842c857) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16629c51883) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d88b) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x15222414809)) (.fork (leaf 0x1622bc5382f) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x63e)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x10615d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762bc568ab) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x202304588a1)) (.fork (leaf 0xde19c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x13224444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c457891) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(finish h)⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x176ee65ca)) (leaf 0x1e62dc59833)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e2444788b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x19e31c61847)) (.fork (leaf 0xde1ac2582b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1101a1) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe619c32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b22844c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e234467851)) (.fork (leaf 0xf21d432835) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x18ff1862e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16a2644a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1ac3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622a452889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xee1a433847) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544a855)) (.fork (leaf 0x12622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc56891) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1548f8)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xbe1742d84b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1b43584d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xda1a432845) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x202384688a1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7)) (.fork (leaf 0x1762bc5582b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3646b857)) (.fork (leaf 0x15623445883) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c456831) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1256127880f0e7a1cd2249cb2b161912460ff82b0891f10a4212823e83a7074c5c3448596ba2c8c5698b7088ef2e545898c69161d11ce4c8898b048d114630a899112b1112e24f858c88931b8c5c14441895a16e42c043cf941e11021e6c3cd079e08da222c3e313d611065098246887f1b9c5c1442d97e220aa1e5c58107960f2411b4275971209d45ec8270881b26145c643e3971e279c0e889ea87bf0c0c1edc3bb076e08da181c34f06050f5e1c68393047d0f5682f906e85db0bb475043bf85da3a7a1dec2ed1d390ea61768e9a874f0bb474c40db81b636aa1c0c0db1b510dee06d8da686e7036c6d2436f81b6368a0a8c1511b390db60a88d9886d705446cb436982a236521b3c1511b250a5e14b8d7886930a5c6bb4343852e35d219fc2971ae50cf614b8d708677002c6b4433985de345a19bc2ef1a290cd61778d1286670bbc6884331859a3422191c11119e50c860888cf085d30ba4670431d85d2337a175c2eb19a50bc61758cd08533330c178829919690c6e1788cb082a72dfc0a9408f96f6023a18ccb2b0cde20aa18bc0a9090e03d218ac3470a590c2e4dd89c308fa1152181c46708ad0bfe5c387d718621f5217dc6bf16d2229a17cc3c5046d0bde5c6855f05eb0cb41bf42f38fb61d0c3d042ed9d2a000474b41cf839e2e1a171c0f5005a03ea16dcb850f4230a43cf42cb99d233ac046c671011a2e3a14bcd6d049e35ba0a8cd8f1b22053e0a7875502a22e220a7c14f170d0a5606d8dcd1b9e36ec6de8db71b52366c6c282939af62f446be42879b5a36bc0bfc17f031a2e143b98b8681b7367c1308da081af035c6a1400b8016354c6a1811300160b341778d5301b6341c68b8d29001635546988d3c8227346c5e48d1c81b7350c67c8bc119f5002e17980db05de34641668d0b05da33dc1748ce702260a4c14a829705960a1c005906d20d631da005c00b19090a1e1438c9285970b6c64e4297859632aa14ac29719750a4e1498cca82270b8c66c40db85de0b3408882e905d634b46978d1b1a3a345c6838d0919f233cc6708cd301b60a6414a8cb3196a32bc65181131941036e66180db19790bce6988d4085e30bc464f824b19410bc614a8ca285df343412f8d0e859b04441768cf482230bbc17882cd05320a546628cc7197e32cc65a8caf1946044465042f185d63352177c2e919c50bb617682eb05c6335a176c2e919c90bae6668003199d0ba666d824d19b90b8e14982cd19910a4e14b829319710a5e165829719510b2e16d82cb19350b6e16d82e320d641a463a42e38016320a16dc28719210b361498299196d0a4e14b8293194d0a5e165829719310b2e16582cd20d2419c63942cd80163202165c287191d0a66149829519490a4e14b8293192d0a5e14b829920ce41946384299801631fa14bc28719190a561498c95052a0a5c831906118d90a5e0058c7a852b0a1c644429385260a54832906318dd0a560058c7c8527322c143cb7f190d002e5bd8c7880130024613800a84d30024612800a84cf0024611800a84cb0024610800a84c7002460a800a800f00245fa800a800b00145d8800684c300145d7800684bf00145d68006800700145d58006800300045d48002849f00045d38002849b00045d28002849700045d18002848f2e045be8b9c847f2dfc5bd8b9a84772df45c08b98846f2dec5bf8b968457002c5bc8008844f2dbc005422596b2002a103cb55001507de53e800a83e724c400341d1925a001a0e6c92b000d072e49480068393249c00341c5924a001a0e0c8fd000506fe47d8002837b23dc00141bb91ea000a0d8c8f3000506be477800a835b23b400541ab8ed2001a0d3c765000d068e3b0800683431d7c003419f8eba001a0cec75b000d066e3ac800683331d5c00341978e66000a0c8c73100050626396800283071cac00141758e52000a0b5c725000505a6350800682cf1a7c00341658d3a001a0b1c69b000d058634c800682bf1a5c003415d8d26001a0adc691000d0566347800682af196400141418cae000a09ec64f000504ee3258006826f1924003411f8c8e001a08ec645000d046e3208006823318fc00341178c7a001a08ac63b000d044e2fe8002822317ec001410f800e17e4002410b800e17dc0024101800e17d400240f3800e17cc00240eb800e17c400240e7800e17bc00240e5800617a400040e38006179c00040e18006179400040df8006178c00040dd8006178400040bf8012176c00540bd8baa002205dc5d3001102e62e68008816f126400440b5892a0022059c493001102c619a8004815f0be400040ad85ea000204ac2f100010206175800880ff05a4002407d82ce001203dc165000901e60b1800480ef0584002407582b60012039c157000901c608f800080df046c000406d821e0002035c0bf000901a605e800480cf02ec002406581720012031c0b70009016e05a800480ab02cc002404f81620012023c0af0009011603b8004807301d4002403780e6001201ac071000900ce0378004806301b4002402f80d60012016c069000900ae0188000805300bc0004027805a0002012c02b0001008e0028029000d00860028027000d007e0028023000d00760028021000d005e002801f000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x40548098fd307a5089681990251ff63f3c4aa8957122a244c4c6898f1f7e3e7c807849d1f963e8c7d684cb09e23f647db8fb30a0e158c7e38fc31fbe40147f68fd51fa63fa47f28ff51fe240047ff900b2012405480983d2812702ac054815501da00445c4824b004e00ac0148041007e00f45c1808d05ae2e1c3a98b8509761d4416f82dd059215e40a78019006600dc0018025001a1b7426a81d10126142c49d823b048625544ab84e1121226345c7849d044a16ec1584225836206ec1f08b451415024e5c18579011a1b740e88b89170a088c22a8b8f078e102c20484e10afe27ac4f6823b16422c6c486881d048e211c24e870d0e162d0c27884f50b3a2e842b18551044902465ca85cf08222efc0498bbd1712024426b85d305ae1b7c5c386ad0ea608ec27084ad171e164c209c5b70766162a049c09317051046526854c880f2e245a285bb108e05a450543d3a0424074817902b2076156a112c5070b69088e22a83d308b107de5c18579170a22cc26b86df0d56115422c8c0b171e12ec270823b0eea07660b5879a82ab2e0c046803d170a00cc0208029005600940138bbf02a715e4049c57d1166138a047c9cb0475006e0ec8b8680232efc0548b8902a614740558b83011a00f45c2803f006600dc0208003005200ac0128027049615e42be88dd0446054c013802500520104019803d170a2e0c0468bbf005600fc2bc857d05ae14740548b8911ba03bc05580030496003417b84bb0022006c40e850b109621045a1820708aa0ebc5c7857f117623042ce895712ea25cc2e4401b970615e45c48b85003622ec46188c10552083c42588411686081c2ce8957127225d44b9823b0eda1f3200dcb830af22e1436f86dd0a2628ec2cd4011804a00ac055851d01522efc0138029008200cc01e8b85170602340a985790afa0bdc16e82c905ae03bc00c801b1712009c0128029008200cc01e8b851706023401585790afa237401b8003049600442098407168a125c1c38843103a206c403881f04760aa44e5891d1272230c11c8a0b0dba07dc0b38225035a1c6c39085ed10e628cc436810f0fb6068c5188799120a12aa00dcb89004e00940148041006600f45c28b83011a00ac01f85790afa237400b800d0976055445d88c311820aa41078231109621045a182070b3a254c4ab893b08b211541d78b8f011e245448980930036127423784c90996148c29b85310a0e158c23682630b6a2e820aac02b005200fc01e8b8504962e240138025008200cc5c1808d0af215f446e84bb006e000c00686df0dba144c0aa881d0a16212c0b281a308aa11cc12383af12a624345c74155897615e45c482430b3624ec4aa8957131a0f8411d881b0e6e05544254223972a02442e785d304460e1c20884090b99145e4ab85170a2517565c4884b18a6210a2e6c20d0b2a161a111cb830dbe1ab428986dd172a2e2449d89571316172c42585b7095a088c0ba85890476164c2e645d39186083415445cf95aa129429245cd89c22e3a2e5c1650346091a2e4c7cd18921f3a2bfcb830dba144c0b281a308e615fa2ddc40f08aa104c53383868b6b1f84571459d931a263c5d043e1893a24144848b8f0563148c29285510a6e0ac4265859d07c20fac24d8b9e8b3715e436284550d8e0ebc2f58b8f0e3a138411d859b0e6e2634386857e8b372e243b6881b05fe212c3ee81650e3515fe123890d12a512ae56a88ff095614922becb83055603e4461857b8dbe30f436e457994ba293422c4575918612422b8cb850a261cf43a1823b048e250448089548a272e143cd8c490f31054e28e80ab1706023401e8b85007e00cc01b8041000600a40158025004e22cc3b784d701522e24465847d0a26024427186dd172a054c40b884b09e605940d1824708e611541d78b8f121a254c16b879505fd156e2808507207a3f7c8218fe120963fbc82a8ffd20ba401c1ea901120b6406c8299029209240e482041d182ce11cc12381d112a5155e48e897e8a9f13345fc84ce89772b5425d8c1d0a49153652a8a5d171e0ee422b454b83a2091a2a2cb8d1302317c4bf451d970e0b5c5c38035005200942b081d289af2e0c45984d68a2f068c23944bb95aa12ea28acb850f32255c0d384728a27295452e8b8f075e1172288c5230939143e6228242888b11145c742438e7e08ec116c939120e255200ccb9300322e1c01e8139045a090c02080290056009c0a982a88a1b4154824905d20a6416c1ea450b93a62074356865a89d313dc5fe84f889ab2e143cd87a70f310ac628084db09b22e7c211841f07a6126a0a9cb83170a22cc3b7879b15aa12742924019803200f409c822d04862e0c01a8041005200ac012802702a60ac20aac16508e5054e5c98b85116615840ea876f09a902461e18454803308b41218029004e0aa4274814f007a2e1400b801d17060234020802b004e003c00688b309ae02a40a9815500320244047847d075e1152284c9d1047513ce5c6838717f60e0a1c3c387171913ae13385ce89d300a40158bd71726127429142b185ae0ac2271c4d7170603e422c86a714ba1b7a270c93909bf24144aa44d79706293435986de89ab2e143cd8ad5172612ee24e852889732e3412384731236261a25bc4c909a201e4281823e896b2e1c0a68561039d12662b085630f99125e5c48b451081) (ReplayFast.packedGroup 6 0x3efc76b8ead0b9a3b9477a8f1102aa3c942374141804e00940158029008200cc01f803d170a2efc0a980ab170615e42f08bbd0006092c2bf8413004e00940158029008200cc01f803d170a2efc0a9857f0bc22e0c2bc80ab177a2e2446e8003049600340a0850b02ea2e3c2c9849f076616dc106858c8827166c2098b928b370f0c22a450d8b9e2e4a237cf371e9905562e5851d1f9e3e1c7af8f711f023e3c7cd8fa91e263ba476d8eb91d823b547718ef11e1a3c8479a8f491eb63db47be8f8d1f323e947dd8fcb1fb23fa48199051208a055424e84d50a223eb4802900d1f6a11bc7e3814f1faa13c47f2855f1fee3bf48008f0720163c7480a8f3320423d148178f5720763da41e98f7920963e2c82a8f9720ba3e8c1ea8fb320b63f0c8298fd320923f842ed8ff30b3511be2e5900520a22e247c381551dd2175424b88410562081c7a88b49168611bc2ce83fd1ebe40cc75d89571ec63dc476089791f023b547f68efd1f1e3b8c7858f9b1de23c847d48f071e6a3ee478e8f491f963ccc7ad8fd91e8a3db47f48f571efa3fd47b48f8d20023de47cc900b1f163e9480a8f971f6a40847d18fc71f663f547e18fe51fa63fc47f08fff1fde40247fe9013200e40748089031203640ec816850c8b9b40942d690268a1b0f4c81b904b0bb61432209cb830dbe1ab45c488dd02ea2e3c2c984a50825172e7ce82631f3d15fe5ca8027004a00ac0148041006600fc01e8b85177e054c5de8b830496000c2f080ab17120b7c2bc83e1001a1b7c36e8513028224ec28589571316172c2ea87530b9a08ec0d88b93093a135424e85230abe28ec2a241d1a06e176a0a0cb830af21b7436f8b8901560f845c2845908aa302c5c781750afe243418581410baa211c0a78751167e2d245a181d1048e27ac386870b08122c845d0859d04ca1f8456b8ae30a0e2e4c24e84f48bd72e1416b8152870f009c012802b00520104019803f007a2e145df81530bc200dc001824b09ae11540558bbd070e2e1426b845508b2302c5c78b830af222cc36f86ab11aa05d425d8b92870f10241c341759712144c2bf84e104761d4c0ba884a8bd30f0c22a45e790962e222f2c4a50b0514564ab898b0b9614522f1cb8511660f84270890d0cd6199411d82470eea16d22efcb8302be19ac3708b8f0d52177a2f0c027004a00a401a8033177e2e1c2f080ef00362f5c0e945e181f22e1c16b45df875e11522eec9c5139e11521e9c3d32085176e1e9904087ef0fdc5c7458b8b162fac2c045cd970a1eb43dc879c84bb198c2b8416b827205ac2ea81ff04ba16a412a45c985562fa415345bb893a148a2dacb850f3a06843cd459b9ffe40dc804902b202640722a5c1630a95068e0d381a30f31152e2a58246852b0a545c2409381262e0a2bec6a30cb515ee1f084e112122e3c2d483f48823297452684568127104404985d301d9152e2a581f312a515de359893b0dc2255c0af847287f316642c343f787ee2fe41fc454b82c6152a2adcb850fb61cdc3d1454d970e159c0e9451184ca144228ecfdd0a0e3f7a288c53109fe15442bb44e3a04a16ac81344d595b6148a255c9891862261a237c96112de255a203c2050b190f864aa8c5f12a50f4e81e8267207d0ac65c387cf0f121f320a9c15317050a560cc819b0f3108c641188210475023e4e6808e8453263c5638956844b2e242ea8841040e088e5a18ba083ef207440d823a82ab3fe456a8ffa81db15ec5c14093970622cc35386de8123303c22b401180222e4a00cc6ad0dbd004601b802b004a00445df84f2802300445c1808d007a2e1401f8033008200a40158025004e092c0488011029e00d46f280291b5a00cc6ab833b052e009c68d8025197a0a6417582e906460cc419c8d291a6234f45c182cb19de341419b8d251a7635446b283491b1a054406d8db9008232bc18d8cc105e20c746768d01066a348469b8d4d1ac20d0c6c58295007a36ec1b683811b6e37246f18df7015633ec67e83331a3e34d46a48d5d067e361c1b5837b1b6a37146f08df31c1e00646bd8d8106d20dcc6d98dc11bba37bc7058e23011a2e1401f8ee9006e3c4c00f8ecd00563b6c125800d01522e247128e3702aa03bc0768d430af235146ad833d1afe0d9c1b78db11b7e37646f58e071c3e38cc72781f71ca60b5c16482dd05be398c5c38dd11d0e39ec3a987511baa37a425d8e031c3638bc7258e5f1cee3a1474982ed012622f446188c10ba6384473382a920a2405c70a8e73041e08a41188e2b1d0637f471d8e471c823a446ff8e5b1cae0efc7098e711cda3adc7148e811cfe38fc7478e8d1caa0ef41d48e6b1d663abc73e8ecb1d8e3a2c76c8ed7074e3b9c7728eab1df23bd47618f111daa3c947718ef11e1a3c8479c82230a1624ec11d895512ae241c0dd81b1131a11cc20383e0844740945c284bb1ff63f3c82b8b830af23e1c7c890451dd23b6c7ba822308aa2e3c79d83c7081610241fe840f1e9a3cac8198eb91ec63d4479a8ebf1ebe3d247698f711eb63b847c08f6d1dda3e3c7be8f091f363e3478e8f991e663eac7a28f571ed23de47c58f971f4e3eec1128c5f12a63fb428889151226158c2a88c1d1f7e40148068fad099613247e58fb50a02141c29b8fd91f8e2e7c7ef8fd504c63fa47f28f9f1fea3fc47d190011ffe3ecc80590091f86))) (q (ReplayFast.packedGroup 6 0x2e1c3e8819b0276091a30bcb8f0c0e31944f6460793ca2e3a0cdcb870a12066c3e84605970e23643a985088b0b2e242e285850c072e242bb80a1047d16165c481450b0918067b18f6502aa28b45c745ff972a2c2c6328b1285f30f0417c43159726157c18a45878b0e2e52058c4150162106a2fec79d170917ee5c684870bf301641bf45f78df6091a2fac201040608da2f9c0cd08b117c6299853f173d17be5c9854302f214922f6c6e5170517ae10a819305a60a9a2f1c14b04d50186101808280bf018402f8b868bc314ec25384c88bbf140c282823e8bb714d42a08b9e8ba7269c4d682468b9f2e3c4898a4713762c942dd4361972625241b08b8c8b9b2e3c4f58c5b13d916ee4f38b8e8b37164c252858c8b0b09ec139457784d609c403a857584fa08fa29eca29145e091a288c53d17251436098854e8a131f345c344e3972614ac60285248977141409884ce818f029406380fa881f0c9428184fb17ae13d2030c0610c5e2e32203c3250862105a19dc5bd080d0ac638b87191741089633286de83631fec3fb8ba082b3274c2844153928208ea049d025204e138c5968b8e8083217c42c8ba0807f11cc123890112b500f62af8510806f157c2944033943e286c12340298b520fca013c863174100965c181d90baa05640ad86dc802300f45c2803f006600dc0208003005200ac01280270496004423e80fd02a62e542868093036213cc5c18b950af20cec5c78599041a2e4c25283b90b0506c6015802902a62e542078b8682a7009423e802b006e00a42ba84f31726054c26a849c82a70094015803708fa13cc0138029007a2e142ba8b930066004407e862d02a62e2446c81b10fb61d443e78561066106c601380250066004423e80fd0aea00ac01b84f30c5a00a401f803d170a05ac0a98b8911b22e0c2bc80410006092c25d81b106761b3c5c7814114de24ec112857a8363054c5c48029170600f45c28027004a00ac0018041006e00fc23e8033002203f4279816b097622cc46182a9103e15e42ba8b93049600342bb85bb07c218b446c85610abe0ac43a9823b127213840d88b8f12fe29bc0a0457f8da61bda2bdc47312ad15de35186830cb6142c4ea845487070e0c5c641538aea009423e802b006e054c27941bf9bd638020bace3b050238f20a9c041004e0094019801108fa03f40158b83007e15e4014803d170a05d40768003049618b40b5833b02a62e3c2e4814105a2237c0df87db052a1f3c56d83308aeb00d40148025170e006c16b451794de290a288c32d071512ee5c1857901da0f840df81410bbe2e3c486824688872e4c256855f04b9104e4f78b8e881f2e4c256840b8ac209720dfcb8312761aa44ab86e10df211ca0ddc1bb037e2552204cb850fb61db439b879e84472cfc11143fd8cba142a0eccb8302ca058436e41d38dfa1fcc478401b970e006c5eb81d2831306240ec41a397122e1414a81a310910cc65c985231832149a132cb930abe16ea12ec5231725090e8068265201d05d645988c30aea05d2112c15902be1bda0bacbed055105ae25d8b9282ab3d8c2158f64802300dc0158025177e004427940ef848e24344f7401181de00d401e80290066009c02080110bc22efc5c2803f006e000c015824b02aa17840138bbf005600a401f803d170a092c001804101de097425d8b9282ab055425d8b9282ab2e0c2bc833b171e0ff45c1857906762e3c0a0893b12ae26345c282291712054c2e488dd0156055445d88c311820aa410782250ea211cc0b08387108d05560558b891706054c2e488dd170a2e4c2bc83e10a26055409c8175171e050449d8957066217540b5875108e61974121823b121216a424e85110992132c29b85011276255c4c682dd05922e7c211849b088615ea1fecb95041a166424f85b7076616121c3cb3f1686167219dc3e1170a19ac33284e1121a05d4123823b0fb61db43cf433182c2145a0bac3e10cd605d2191cb0f18aa2c5212ec153177a17220bac66509c2243411d8737048d05562bc866f0cd22e3c12e814082a72e0c2bc8b8511661dbc2f185b5171e15dc0a0c45918161152077c02b177e00dc01284f3005600a401e8b8501de12ec5c940ef806a379401e8dbb005236b40198d5706760a5c0138d1b004a32f414c82eb05d20c8c19883391a5234c469e8b83059633bc68283371a4a34ec6a88d65069236340a880db1b7237340208caf06363304178831d19da340419a8d211a6e35346b083431b160db41c08db71b92378c6fb824b005600fc5df85e1070e17ac6e88ddf1be6383c2bc83e1170a054c5de8b8911ba39ec7128e5300223ba401b801f1d9a3b6c00680ab01de0b741648cfb1a86415c7438cfd1a8e0ccc6ae8d1f067e34d46c38d4506d6356c1bd833d1b6a360c6e283691bb60dcc6f78db31c1637047118dd71c6e37ac7038e1f1c66393c7318141117622f446188c10ba6384473382a9172a405c70c8e75041e38bc7428dfd1c963a4c7008e5f05da38547398e2b1d06391c7488e5b077e39c475b8e811d1e0ef47598ecb1db23b9c77c8b9302aa24ec2858957045226341128753047624242708b8f0b52127428883af07ea0fcc2138423173e02ec292415597260f847c88ee91e263b6c7ba845908aa0f1c605840907fa102c2078f2b171e3cec75c8f631ea224544898ec51d46) (q (ReplayFast.packedGroup 6 0x37541b3c2871b7d0cf66ae82f0850f1914143836f06ce35fc6ad833c850f0a1c6d846459a8a15de68f8d34859732bc16543d5995a0b2a19cc3d50672192c82a4339867241721eac3d50aee192c82945778672416a121c2432016193c8004243848640521dfc3bf2012193c7ff43bf8486404a1dec3bd0ca23e6a1dec5cb1f510ea61d486511f310ea62e58fa486f70dec1d486491d910ea632a8ed886f7194c773437386e60dec3248ec486f7195476b43738ca63b921b5c36b06e6192476043738caa3b521b5c6531dc50da61b4836b0c923afa1b5c6551da50da63298ee085db0bb41b486851d090da632b8e92867f0efc19f86851d050cfe32b8e9086670ef419986851d010cce32b8e8e863b0ea418e86851cfd0c7632b8e8c86370c6c1bd81131b0a0daa18dc2871b690bc6178837306d20cfc6c042f1850e36ca165c3330c8a0b2c18e82f10636196228ad0030ac640121e5ca850e82203c379416582ca1452166c5950b5a16a416641478aee2e22051cb950b7a0f2a030c24d01460182090c24f030e051c09046739ec63d9430086728c6b000431a463f849e128c09581208c672e143ef86328c37093430d4083849a029c041450d8a0a14320c2c24f030a0524090422597061aac112457d849a15f2285c24d0a150bce1798b848bb32e545938a83161911062208b94887710ec5c9456588362ff420e447f8186093405283b5041618fa004c565001211fc2ec4419883e2efc20c41b797061b8461a843e836b2e140da8bcd036d16262c48b94831306245c244ab89562e32060c25f01811cc63e88b868e5f1f5c5c3472d8b122e522c0c58117291cae4248b888e5321145c44727908e2e22392c84317111c8e3e98b868e431f545c3471f8f462e121f9c3f3171d1c7600088fe84cf099c5ad471b800a24da38cc97f1719175e13485d68dbf1b7c5c146dd8dba2e0a38bc6e117051c4e4f68b8e8e1b27a45c742fd80020bf2345c0ab17021a2a384c9eb171d1936001864c8e0f26245c6470593062e3224dc24f02410fd61fa8b8e87f70fec5c7426384c6126a381c2610ed51bd612680828077092c01d41d583aa2e1a1a0c005068106e60dc8b848a5714ac5c945258a4a2e4a294c5291725149e2938b928de7093c39a426f84de2e22138c271171109b61368b8884e709cc5c446f18a5a2e4a377c79f17091bb63cc8b848dd71e845c246e78f362e12372c26916e10e261c48b8c86ff0dfc5c646e3961e2e5236dcb1317291b5e0048b768dab2c2c5ca46b7962a2e5232dcb11172917565868b948b07160c5ca4343849a196a19ac0090bb10bae5c488510ba9044e1a18b83022635846988d571ab2358c3808d431a8e34dc1758d1b019e3472089c6b7066a350c6988d3702260baa369c1ff0da30b4c15940339ec600cc7b241b383662e121afc35706be08da365c0cb018a08da364cb6908a91b1e6f287e31bcd1b1625482368d8700242ec4609849624f431586088d8314ac5c946598cb2330219ac3351a95024e049902e8d77024c81546b7866a3532165c2cb19d919163228cfc8d6b05e40c082f88d4b2e2405482e104d51a8e3e78b868d430344105869c8d3f244c4f743959e260e5478a469d849a0eec31f469b9c76215c71e4699972614ec2b1849d0a551a5e7b18a151ec91a5671d885d1c791a4e4ad861d17051a46171823e8d1f1fc40fc8247000a08fa342ce7b05be39e233bce491c9638ec71e8e2f17e6389a33acf1313263c52339ca25174119c64208b888ccf0f342c64661972612c42b0843a8c6311cc31882468cbf033415941d783ae2e1a2c5c14b02922e244658b868a47116c6008454887714ac6018522870b0c442d484c8866f28445068ba086430c3428184cc85df2e2405485c504d50b3658889b3171d0a5e5c48689092d08863078954843f088410f82368527162c5ca415182fa0aa2088c43b142a2e3a07fc385171902be125860880e301c4057823681b703e45df80fe81af109c2118b9e81ab3c4c1d28f1480170a4c32f80db02a20ba46c68297066e0c840058111059a0bbc6b48d571ad6346c69880d51a3a356467586c9170503566788d0901ae346c6ab80d519f1035e68b8d031a2a34ac69e80d71a9d0c861908d251a6234ea19bcd31066e34f46a8800b1ad5197e1438db88527373c6e6865f1b760a4c6de465f85d236241b6838106930a1c6db42e98692197c19a8d5105d20cdc69f465f9ace0cd46a58d431aca35645e58d56866b0ba46988d3a85d70a6469042e985320c846934299866a197c33082e905d6196414c4661859633ba32fc64519fd196665e805f197d195e74380071d11195676680051d9d194e76d86531db60d7476e4653971a24fc76e46519f26122c7c8464f9ff214447fd40938126409c2cb90248127024c5ca464ba09e09a48284339a0ae002482c4337864234ac19c8645059a341a190c3370c960b2c190464b8c8a340a165c2cb1705192675d832f1d7109ae1358b888c8f127425b464599f202ac67d46439aae3564320c7150e1e091a024cb830c3a2dec024463f8112020a31ec943149a18344aa463b8c3229341f04639894e0c242694637949a18644a089548c6b0c9c1ab82fc8c6718443d14631921a2572317c95712ba18540e282468c5300041a5830705f91886334882a8c372704332865a8337) (ReplayFast.packedGroup 6 0x234e6198716919f1bf437f8ba0918f2e3c48a88c58cde16ea45fcc35082522de0f981cd0e1922c64ad895d0c3a14440d940bb8996132405d85008afb1a0c2be40ed970622f430c80ec9153062c452c2d70b91228e5c28acd0e92144a450c3091139227e4ab81cd12a905ee30e8619007605ec5c2489d86520bf20cec19d0d4506c60d8864c91372e4c0be853b0a49224e31282d7170d222e5c387db0ea21cba413c473104e091a03ec4f109f20c9403e823e91132e1c3ed875105fd20e62398838910f11cc123890f12b920de41b895c908726444214885873608fa440c5b90b1921f65c287db0e860bcc616871e90f714c45cf482985a220a243cc7db048d21de28e8fe490eb16942eb41f19bca07c46f348738286141427448719c76218471e45a38b46175a437cf451eae3da214ccd31053121b66f287f51bcd21ae45e831890d337940f28de690c73d8c21a8f6490bf02a407a485d9c22386242ccb8717121d4439081a70bcd0bae1758b8890af2e1c5c487510e56069c39048558b2a1632427ce3b10ca38f229ecf630a7a3d920b4c16902c21c22425c135099d058e20981630b750bae3a882ea8adf15bc5c3484985920b74280435b86b60d5411b4215842a085c11b48478412082c11b4845971a1c1462e840c9087185456a87fa908337943f48de6907b3a8c1898ea4904b3a8c48a8ea48a031404412483b968a1a2414b819d0e4d20e61238631121a20de616895a90672e1c3ed872f0d4605fc26a45698de608ea16cc2d90ad20cd2418c247079e246c505413b9eb63db208cc13b02321cba417cb9306b21f42416c2d71053062c1534707971a11cc123891b0e0d209e48789588223044411f482589fe2e7a40fc853048d206616c8b9e90171db43b8823a8fff1e5c5c9462f9322039c07584ab0c4a1c145c98adb09aa1bc40be8b8515aa18ba3fdc95718ae25623fccb930ac21f4a2acc4ff0ab213e23fbc8530d021c9a3f7cb830c26255c08e8137186617b23f6c66306851fae1538bdd05591f9e5c4875110a21caa077cb8f088a0f3c33680ee8fcb0f3c123890d0e25138e5c9817d172614ec27147e3972a08343f0c5990b051f665c78913167216ea3e8c7d117251f5e30c8acd12a91f565c18a550c322e0c33788bd0dbd1f4e5c9818b04b91f460c5856704b91f3e45987c28d4b2e242e2814d0d491f3606682d301e9047609b811d0e2d1f2645687a9114d1f1e1978a0908291f1645687c38ede229a3ccc5930f311f060b9840a8f77064c0ca82f88e7311cc42f87388b2f2c945ca8597040a161a109c21304221e3233ec67d0df21bda3d8c60d015d1eb63be877b04751eae3cb8b870efe14920e4c179046d066e38c87050392066a3d4c7770eea08ea307c60f015d1e9e25184a1046d1e8e09487a18292126a3cfcb830cd61be4224471d920e1c722d5c5390f2d07b62d585930cb5079e0f381ed091d1e76104878c8f3702345c147998b5617523cbc52517c21bc2362c4a70d89152609a854906220e1460b84c6860b0c1417e479586560bf2098c1310371086e5ca85bd0b02087410d82368f270c2417e41e183ba078411f4791819a11f4230478f89621b823c6c36306ca08da3c5cc2b17051d2e5418a8504751ce62ce885908e51cde541891d0e391cd67b68f6f02aa3d5c79d8f448e6714e45c9849d0629121628085b109f509a65258269117e1212370c5c5029613c22e8c5d11eb11a3e7a08f588d1b3d047a946859e323cba18ec31d1e0519e67768f028caf3bb478446538cae194a32cce411cad19567208e5c86df0dbc715464f9c2a38aa325ce151c610d9e1b38e008c9337046ee41d383a6375a322cdc11bad17462e887391e8517461d387371e610e9e1b486851e350da618e86551e090c762e8831d06d20e9c75545d18c923bba18ec5d1063a1cd473745d18aee1ccc72c45778ae61b84721457386de1964716436f86de193c70b436f86ce192c7014367850e0dbc6f6428783a60d9c6ec41d384860a1c6e140079176001c0e943fd8fd207d434743ad849a19e41fe433d91ca1a32178c573075907f62e881fc85330a646a382f10c8a357a121c299067a15dc6a440938486024a328c6510e951e267ed8fe88f0f3f647f447859f723f323c1cfb91f951e067c083bc8ef33d7c7b947739ec23dc23b5cf5f1ee11da679b8f4e8ecf3c3c79247659e223c923b1cf111e4d1d861bd8ef885db398c176475f9cca0bb23aece391c991d6e71b8e4c8eb338e472747579c1a3882005c00b1bf11d560058df685331d5414c8d228eab347c69c4339a08e0ce21c0d04506710db6823904a8693411482541138226378218dc1131bbd002e089800b1bc50ba618d8dc482271d541a4838106da044c1748d8a8eab0c6c6e5474d8636371a19cd04906710f4e81d83d28127408c049474ba042024a35dd01d0d75090e7fb82428ca33fd412143bf9fe20efa1decf8f07790ea67c683a88b973e2c2e586511f2d172e2e58fa28e733cb439bcf170d0b3c0432ac6491dd50dee75a837a86e73ac41b9436b9d5a0daa329cea906d119261d386530caa3a9c3248ebc8cab195476846538ca63b7a176ce7505d90cfe739833e866739c419946579cda0c721d3c735074e195c73586851cf9195e32b8e8a8e6b3954399ce3f0dc338a432cce130c9f37fc325cde906df)))) (q (q (ReplayFast.packedGroup 6 0x2eec12d475d93761d720f7c0cd115107a60f481ef091d249671d828b1c7923f61548bc5055d1d7659287828e5b2e542ca872c8eb31d743ac8e3b1c7a38cc7138bf31c491e5e52389bb1485057e38b815f0dbd1e1610682b28f072e542ea8c530d6d0616096818483372e4c3cb83150de2158c0cd462f8c5e2e32348c2f908fa02c43484035899a06e40d980350bbd0ef61de878486d70ef43c1433386660daa412c1131be91e1649287848adf24947e4437b8ade3d9c7bd437386e620941bd8efa91870dcc77b45cb86e63bd22b7c5cb124d0ea67bf83a881a303444e1456d8ada2e3456d856e85870b0c5c288c317051e06071878091430d541db88a091f3048c49846bd8ee21af2098c1311709239e5c98adb093a1bc241dc8e7172502b60c388f8812b02b404a83d9083d1f1e41d8b888f83171c3e347ab8f822e4a3d1c7ab17251cde4e5873682db05b43d148bf89420cac3c945ab97260d3c2d5452d8ac614b21abc35713b10c161a684af060909ce4e882728c6b129c1d883090c691e8625887a0916f23f45c741f3842e03441e28082839b07345c781f3117e22da314c4a107820cac31447338e662e4a324c5150c91142e332850a93f70ebc23c832d0839142e343850a93eb0ec421040fb813a03ea4dbc9b7171103de07e8bc501ed27be2458a6713db033422d49eb9656196a4f4cb450cb5279e25784b1046d279640685d4817b2e4c292825d017a15445cf49e18c26256a4efc6b313bb232c40b87ce93b714e429249d9895e22724ebcf7d0751275615d82b5173d273e30c8954938f1d4c4de49c381a608da4dec7410de526e63ef8722936f0b4c13a472f823e045c39749b18996134409c85110dcd26b624084608193034437a40c38186032411b49ab92261f5a434c0fb176a03f23a6c74d0f050d9e1438367037e21a46e849a99ed2249c7bc85ca934b2e0c2248c290bd921e63ef8878934735640828d56934319d45c643a39e26301c78a439f873e0e8c5cf41539286054a396cb950b0630443964705971a29bc3168704933f1c3c5c1499d8e4e311c394499b900a1a1c3f6493f85a603ea433c6ad0cc62014433435d86ba24fc5c64999970a186446186e680c7094c0318258932f2e24712869b1c5e3912475cb850c3223aa4cac0d10f1900ae0158846918b2cac4624989968a2e222bac27b0ae9261e1dc89858b321632390cb870fb61d44390498397121a1c40e849690cf271c34383428d2b38ec71e869510ce2e82323c5a9061e191a43dc53710f519de72586771c4a38ba08cc957113e04641234981876616f42cd497f97120b4c13f85b3015209c24bdc0c9007525e6257879492eb18ac057c7710c1602ba4b9c871109e091a4b8cb83149a186438b45e3971217142f1496f818625a605286f492cf24947e349618cd6091a278c56109e113e62b084f88f43061c3d0494b8cca242c11d4949861e08fa4a0c8af0cde1b7a49bc003086208fa49ac49b09ba133a139ca83126909be5c48273177a09ba0eacb8703aa2ed40eb493592821c72499c2df11962e24054826a89af2e0c30c84d6926304fc0bc849a925f03e402380f4925b2e3433a8f1c83f3295452e8b8f075e117a0facde51bce07d40fc823e9257121c494c0a9082917de37c85f684af094c03b8256824b0494471c13f09350c161d8832b060917965ca85930bc9231e29c838491031654440483d84c2091a3c0c74b0e391d865c78b2b118d1d5e5c788bf0e191d3647187808b97238c2e545158a2a1d32329c8250ca50dae412836a86e720941b94369904a1d82089c51502250b2e28a882505960da218ec2cb0a2a209418e436f8a2a0b2c1b745738a2a0b2c2b943a78596145441283a71e5d074e165851503a515de16585150aee395a1b3c51505960d9a143c51505960a1a121c5150596090a14cc51505960a62328c00b0ead174628a8825059617421eac3d50ca1024e1ea8092877f0f541df4785907a1e123c1c83d0f050ea647183a8877b238c7c183bc924f20f47d94925907a3ed248ac6ab0d5e08ea241ca5b0dc90c4e48a8313171d0b962e0855d09060b9419a49238296126a490c23705f20cac20a491f847e177c18784ca922f06cc01a81b892132e3c11d88fb120a16ea481c193032a08da480c1751c9123d65c286330c221f7c47a48ff88f2115247ec70d18ae1c2247dc9bf138208ea47cc5610292073a47bcb850e3e23d662285fc918b292446248f39c760a3c71e434b86960d4411b48f1972a205c5a286d48e0335643808d5690df2e3c79e815510dd23be5c485c5029a09b2476cb850c1623ae45e86e691d30b2c28a8287037e0d9c3638dd291cf150c0be83918a4a3074293438f871e0e445cf43f194ce290a046c91507e202342dd45299726150c0b9852891cb05340eb47559e3a3c7c1ca8ee90cf10c6e49c893d04750246048845885d3122c5338140801714543aa831b1ba22394174800a86370c6c00548e590d236ea41ecb931f5a12cc7d745159af604e46be43d58a2a2e4a165c2cb170618741ea4825904a20f45c748e39f0e3e14470ca5d17050ba617481128fcb1f945c746b98d721a0c1a148df82fa157c29746bd8d7a189c30748dd8d8e36f20eecb870ea21fa4390413183ba04c2212c325084a106246bc32d08f2107a3fbc7f7171123565a285c7083d) (q (ReplayFast.packedGroup 6 0x46e08d84489443083c40b82a90571116623a846508b1051e058814688af297452484568d0f1a1c5104b0183a62c022e6c3cf0cd61732582ca5d149211623ecc66f0fb12c0e7b184311ec908461088af6960306fc46e83668eab3bfc5c68ef31e0e1d5249bcf631eca218c49b853c8afb19942be4aff922616ea57dc435047d1fa63f487f1048d2576094895c95f338ec1458e3c95ef04a424d47fb87860a4a3f0cb9507721f82318c7fb0c2618c257ac47d10bd07760ee872103712bce12f8246946704d4519419d834e0672578c2f908a923fe1e389bb11fd2b3e1f18169048d269652a8908809b26942f6861d03650046008804c822f045c36e4ac58d62183436f4ab38c26091a35dc1551e75074635d81d0946716b459284c891d319bc3ea8ae5036517ce23e85f286cf2b145598366904b2b1455988e88d0b28cc342476994661da2237ca3308dd0c765598ac506390dbe5598ac506dd15ce5598ac50ae5074e55981d28aef2acc5628576850f2acc143429995660a620dfcac5037d1946562865080172b140058e0d1c4517465198ac5156620942e843d3959e0f4a0e8cacf03a12bbe5198f3295db2b147044aeb958a3812573ca331e69077e15f81df03711826306860895cb295430e86de8fb329543ec4ae3922a266a026c04d0075117e22b8bc708bd2b8624080cd08a9207e428881e95bf04ac24d4043808629f256ec1350b2a1322557c6cb08a917a635988a6874f11f42f442cb958a28cc55982cb0d0a2b541d349e582ea3892278c5c509e1195632a8332898b2e5459389e4807318144a2402d805a00e400d44c3898613141f9413f92262aba091c13f0246126a56dcb95137627aa4dcc13513712b5677e83a31dfd2b3e81985c7206919de71a867683d311cc2e98b8d0abe0d6419684790711079e0f381e901ad2b2e3d688d1114d10fe2248c2b087d0a3e067848102810a2e147828b047d1cb6106872c958f2e3c4868606958b37ec1078dfc92032e247138e3312010f5e5ca83c30b7a0f5a2f2cb95077217924d3cf13134e3c521ebcb9507ae1602561c4d117a61332560c5c30669161e2de8586928f259c7ea4945928a251c11d4abf919e22ec4b84abd85a6030c15641c98302072255dc6590ca52ae6358894712e92ade16980cd0fd51f462888526824304b4090436192760d843e88b8c956b033441442439566090c5c14ab39a36033c68e40e181520382558c5cb1e15181e5c78a550cde181a425c53b10951c0611b80a70829161e25283c310a90f5e60d8586850b0f5c142838e8487090c14c87011a852abe5c78a4708252ab6126823a8d7b250c35e4a7f81a211e453d494b8a86149a41acb8f0eae252c2e6468b94fe2e2219ec2b9041a0542103c15d106a081c3458b4f067a2d42552c31306222312190c30d06422f4c26849fd88ca27f204fc09f154920f62188a2910792aae31587b085c70b4c1714949847e0c3c25b49298b8a24a23d8c6b10f610d064a4848f068208fa495c32d0b8a24aa214c429013e15921a0c5df06812aa60548a98954f0ccc7228e5a954b10d42b24a99882a302420b44918572124254ac067047d2a1e54386d481ef123c212841b013e08fa022c04501ed23164628b8e95132e3c3378a888c7f052c31f4333904a0cca329c8250ca50cfe412833e8ebf20943af42ed904a0bb2165c82505950c76412831c874f20941d342e388fa0ebc054856505c6123a263c5a9026a131c60b84c89527164c24f84d0951b2d1440386d495132e3c59585ba950f313c35b4a818d522934521483d907a08fa53fc2d1054d29f60658057007513f6054893e87971d4c1e5441f829a13f202ac41f00aa105253dc467075e118253cc5110a76227c53bc619170929d65c18a550c321b7a539cb95165626cc3714a6b86b2159c1984493972a26ec2494a65826a0ae4423808904a5298e35388af114d133e0998505099d217672486770d362172530c8630a7a000c2ef4a5f972a205c5b28b430cb5296e23986310c2a1fea52cc5950b6e0f0c106858c937316a412949838a222a3426484b389662e4a313c627146121665c38625137120465c9854302fa14923fecb8910b230ec42b47a39bca1ff46f346cf97261dbc40887a28d9b1b3c36688f6910b053c4c140d59e263c5406a88848dd71c7c61686ea8fcb03cc08587e4949f18943ef8730888b11145c74961800a091a03acb8905a609c403a826a888b25842224911971e283c48840e185a609aa06ec0dd01c21db439f87530ad120462a18b8489e30534278427f84fe09e45cf427b971209ec0a2826e81ff2e341c48bb701fd203e40788110475292e78985d31e291c0e3a188510fb61c0a2b5cb8d0ad601741bf4a45970e0b440c584b493872e0c4e18c290f3d209673482c31ccd044e4128113147a376a089c1131be528f66f28de71ba62f946e84a339e560f1c7944a318d5e1ec22b4c74b0ad128b615c80cd02fa1b4a515c11f048d0e6e4c9839b1719257610084b112451e2e4ac878b12b90c7e18f82fc944f2e3402e848106fd288e0f181df173d28863328342943f062c1594a1b88fa0b8a50bc48106b60502508c2b9108e0aa2506cf691ed61a5c7a8868c94032e143ed87450dd52446488875693fb11ac5cf49d9920e1f5a4e1cb830cd61be42f64931895e12c4068492784b2) (ReplayFast.packedGroup 6 0x4a4092851715ed165e23988b08b1311f406684550d9217a228bc91709da03da269cb89170e2e4c04f8b95164a2e0c40b877d14aa244c26983af112e22543c1874b0c36199405589f108fa0e02269ca550efa2e245ca8b25102e2b14332874b0baa225a218c53b026a16a426944198e961e0a209c0a50ac90f3652a8a88870310ac2b2436d869e204219cc36d06710cf65b48516813f2e1404f84a50a762b7219dcb8911962004383421186ba149204fcb930ac22e4c60e809e827f18ac518409f813e04fc1e185bd0b2e244c5c98b8517062954102833b12ba16ec3cd83c912f220f20bcc66d162505865c4868114260584393409f970629544898b93170a05e41ae851f06ca084c1c085b70ff60f0c4c3858d082616ec2c8879b0422027c2af8b8d14aa244c39b89f90b9908465c280cd0679027e1e185b70426146428f855d0aa22e1423e809f079204a410884ef083210c421782bf122e049411f43c986c62d243c643818b5a2c941c08589113a0f320bccb93027e2e141e4883d02f2149429d45178d7e145a1d4cf69075104fe5c98561027d1aee35d83a8962f21c4321499791863c2a46acf6b07510f5e1eb8a4a8e0f2e243a88851132d197e5c684730e0e189442245e79876179a09fcb93027e2e140be82b90cbd04fe09f8b930abe2e3209fcb7317062e4c60e813f0b6e261c10648138ea21caa09fcc1d12762e1c5c486b3148e2e1409f8c1d12761acc3f28b690ff504fe1e187fb164a2da440b8ac50f2e04fc0be82b90f361994245809f10262a0c3a587ad11f1204e60e87fb07862e1458b853b0a4a0d8c1b28453042625a411b8129024a084448b84ef047e10c446a45cd97121a1c2af8b871196158c3d686090ea6204c24c87fd0c4a17343834aef8cd62bba158cd590562355a31ec5110a8618f25bbc66b142627c24aec17912b90cee2cc83b306752dd62e9895296e72e145c982af82fa0cf45e282ae8b07200440f882a870316b459285828297052c070434986920e0258ac6650b75265e2f38c3b0fcd182634389150c1208ea4a0c99706651f865c18a550c1a25021fcc7e1183e0fe241fc83f0a112c3614c864495ff3c2c573cf2115d52796233845e8b030f0c2c043f987720fe244ec4ed042116062db8580871f3ba41c746799eba3db232bc47d015221a21c7c65716a6227433a8eff0cf10a167088573157627940b84283850a0a0c1c74a658202039c22246878d561a1a1fec3fd1bc91d7e00a800d14c907e652681f881bb039440d80dc830b128c104818486e71d7c1b942ed85da0dca1b4c75f06d10f4e176836886db0f4c1b6434987a60d223b4cae70ed12bb65738f4a95d72b9c7a4411382262bb219fce61067d2b966f88aea809b01345c14a7f868a29fa4d8c4d113612b1657f8b8e95572c345c14a4f949e2e1253ccb15171d29ae5628b82851f1acc14741df83be2e1252ccae5170523e64a18aaa8b0f08142c348bf893e2962313c77d0c4d228629c8a788ebb29ac5c946478eba2e5200fc021003e191a3c0c0df0f011f663ec8b8e887f10fc5c147b192861ec2250c4a1114121be25888f8815b02b45c343b1876222fa35dc6bb10dd1f9652383f08c831e6c5c186dd0fca1902329c053021203e2021c3510085018604480608aef0314042c097010905c62bb8652808705c40214b7191962dbe40088a68cab391432a465f84320b4c32f494192822e0a5b6c6ad0d6208ea157c2b9041a0aba0b0c161116d2bbe5098712837f06fc32547f18c4a1fc4398489d9e3e2bba380c5c5065a11e444e83550e012bee2038afa88bb0ebc233845c8e0b11cc3824b6b9ab204246ab44d189a22f3c2654659921a262c4ad43d784c2035218ec6590ca5087605585e68437190c18e4071972a0f0c1eb821b043a01c2496c56f1fa90ade15b82b28cb32cf432c411b82361b7a1d1caef074624b25b3cf0716a52d861648b5b908e0aca5a7c47d169d10ce7b18f65085f10bc2198b9e96b30ebc06b85648e5b1cb45ca47fb972a16dc3fd46a38ea21a8a41ec6cb074d1e5672f833e886b10d441e463f9bde2baa1a5c34b0f2905de0bb863e8e030be43804b57908e2bda272c4e509b22b0a5aac49f15b9227619682f9113a1c021fec3fd1bcd2d4e78e8aee96a319140df4805900a1ae25a7c0a5082918c652a863084db2f9c1364b4d88fa1b2c2914b498d9625a25a3c1bf1c352cf60df864e96773d8c7b28863107928be23e80cd0a4520f6517883c8eab1d545774aff964a2bfa59bcaf9000a25ca59ac2d31c492cce00286428667396c1994085810a1bd203ac0a900e92cc65ca880f0925026e042809b0de90c9e19382fc91d32e0c45788e8965f031405280f4914b0334452463188e618c2596c61312ad2ca65c683cf0e0e091c2398c5d121a1c6a58ecb871196222258ac913164a058a499c2df119624cc5c48be7015209b2527c7db0e8a1bba1e4c3c912f128365278b868d773d1c7ab8a0d0d763da2342c12b014a08da18ec31d05961a141ca8ee8839719e434241c58396071420948039006201411d4b13942622da22bc457181e2c12588c12d09352c3e16980cd054d03860708b8885df13741774b0d8c221bec0db4b0b90361bce3a986f2961303341d3482d819a20b240ac5f7036d1a1e40a8686960f2e143ef86110bf92c066e88b01170d))) (q (ReplayFast.packedGroup 6 0x15c0d2801a96971274280854e91bf12741ac88de95c30d64570431f81160942180c301063d025e04b80c8839f0b4c10a82a6805f075c01781ce96272c4c5ca4b29970a22cc3b788f496432e143b78a00962f2e545b489c516271fac63588f0944f2c945134b09971a11e417b40eb81ce03ac2e94aff8a22149257bc17f0a491c165c6893b0e0928766e88b87170a36ec3638b509433286450e8ba095bb0d5458b8aba8d73207435c44b5896a075c017807c861b08fc18684b6828708fc2ef81428aaf299c2ab439782be21e213fc39704fd296e0af8472918b05341708276826305cc09841fd971e26ec46241fb83fa07ea294c5610a51178609a85e0920324ec3cb40699276296a023c069008e106a42ece19120238d442e4ad180be18b417b4aaf819e1152098c53b02612a2617c892894d30cac25784f094a70cac4944a31972605cc29d84a6944f2e545b489bb0ba927e6365806093e32e143b7887c8f4b186456687a493d729545bb45358a6a149a4f4cb93095e1eaa4f0c99113c105c6713817091ef2e145c38b9302e614ec1a1485b846e1e3453e467b9706295411245a3893a177c4254185972612740c2878d0ff1048636281208a8f216c39c4343972612742b0852a81373ba404d42cf970619ac26541f58cf60d0a0f8c0890de907ae6f28de703ea2e143638b8703e207aa083c5470b4503e62ef850100a20b3c08380f8851f0d6414748df8a76237a282c61511ed0e4e35f839289972e0c52a86190db904ce0998505099520665ca8b25103126ae0c5852692c3199453a495591a21f3a45ac49d105d070652a8619116a24140e048b58d5622cc3d4891503061b9a0e0c1c112a920663a585d4872723345b7438d814a09aa092c3c102490cd6533894514850a0e1c6839305050b9e1738334873b15d41ce827e8e4f1cfc0a946e5916a1b92163c7a90e4d0a26163881885070a24141494b90f217f20ccc1990ddd250e59580ee91b72e0c53a861912e219ac2da85fd113e28aa455ca551355227628886f0902b2e0c35388b30b6a2e0c4598814907b16d45ba4121846e17d4090480194aa18641f04419972a2c9420c47f185c22e223f5cb95102e27a23f0c79b14e913e60a684f88a5f062c29747b38c0e17f20f5c1eb047d1b9652986e48f171ecc2fe474f972a20344f546e596be2c8437242219286088203cc07904a11d1e17084b48e7705fc1984729970619bc26b46078a221bc2146c18f0c0d0a261468289047d1c9e39f86e68287050c27c47178286076a308c611036e047c47b46d78e4a1ca46288b888357054c3eb419f833e06ac392466d82e6252a315cad10de118262408aae8c0f061c11b45e988f211822cbc05d0902289c4c9838a8adb391419f456990c22584145434b869608da2b1c5cb15fd14663a7873b0ad1139607587470b05134e5c186130df61c5a24ccb830d5e1f82157c243055d10d62b18b92806b00d42b08b92838731843034055838601521e8cf210ed10a1655d869b05090d56142836f0d362aea193cb850a760152157c6490c7d01565c282b900a90a4e489895e824b0d54193409b971a3bf433a81ca80ab04d40dc403580aa026c01a83d10b6e0a4c60e8b9280ab2e2404d82af170e00d45c989bb16120d8c1b2821f0a32157c5c68b85024a2d5201ac035171a157c5c94035806a30745c9403581362e544d983c7170a2e4c0be84350a760ae42728ac3026a136c01a847d00a910d604d8b95170e0abc5c481251726026c5ca82af0546082c104878d061504965c282b912262e4c0be89c1137e1eb44d989bb102e0f1c46580cd08fa0c2c22d835d0a32295c09284350c5628c45c1443591f61d2c12787530de61e341e48499027202943cd8625122e159421a8616899b295430683e0872b0b7c06687ea855f2e141ca82af17250db61b68b92872b026c5ca8b93170a05f4066830b06c60d9428b416189a6111204fcb8d1dfe0e545b3409b81362e245c9809f183a2e143368b93013e026c5c48b95168a30745c285970a7628cc2f48817170e232c2af856d026a133428384c702c21822336c53b172a2d1433688171466196a336cb9302fa0334292836306ca2842304cb8505722e1c5c488cb171a2e140be8897042206e43fe87f1165117a65c28b930a7630740be80cd1136129c1b28a108b2f2e4c2af809b013e30745c38b850b2e2e0a2e6cb9302fa14941b1836516ae1e322cbcb89171a2e4c2e68b95164a2d142cb8687150a2a0c3d686088b9b033429d8b9302fa14941b183651421165e40b86e28b1329a45a588db0dad0216042823689a724343ab43818b7627c41d78380894f0d8c253852481372e4c5c2853b1726026c5c2817d183a134c29245178572211c47e44d386ca0d8c5c2817d0572211c47e409b972630745c284d30a7604d426684dd02fa226c1b183650572211c01a8af70f1a265417c809a89a7134c5c28b89170e2e4c04f8c1d0abe2e345ca8b251706205c46589130b2e0ebc1b6847d019a049428885190b12050436488ab1172196c1c385168b2f2e0c52a84d3170a2e245c9809f183a157c5ca8563158a29e43cd853b170a0ae41b6817d122629545c388cb171a1494108836306ca211c2cb812905f20f222cbc1dd0b2d145e49d878a824b11fc23e8b85057205f41d78c1d0a4a0d8c1b2878d108e) (q (ReplayFast.packedGroup 6 0x2ac3408a0313e62b843508b8d0f1a11cc22f871b170623842b5409786da14ec24e84ed143a2e1c516812311be2e345c186a7111a224444a817d0d321ff424e853b019e097c2638bf90422197c239848b05d221141b2805f125e0a6c16e82c90a1a14ec234846307ce302c5a5812b012d14364f783db02560ee2263c53b098d13b62ef81350a9d0ee649a86c0812f025c3c6428f8d662e0a10fc7811729073e0e782190b72261a0e7cb8909da12b4091836d143a2e1c44880cf111a22540be821f17060a3c5c683b90a1a093c3a986f3138e078c09c82b90f0a08342cc825304b202240e7878d11261354284450d971a14343f1421f970612b42c9836d0a760c3c12f8123143a2e1c44880cf111a22540be86a7051e2e341dc869904221ff432f847309160ba44f7884506c60d94234846300be087c497859b05ba0b242d78b9f0aa21b02276c20d1706287435786ab051e12b4091836d1122223444a84ed0e961482276c3b90a362e342568b8702fa14ec2c9859b0d320c3c10887fd04be226c253852b0cbe0d9426c84ed13de2a4c49483e7012d146e10c85b90b35048e091899d0d662e0a247c0dd0475048e1b680cf02fa0ebc1b1836508fa295c22d8463091e146c2e6836506c6048c23f878c8b9b03dc2df85b10d0e176a247c48f096211fc3c6448f86da05f4295848f06ca0d8c091847f0f19123e23e83af091e03dc2b284ed014a1732091c17d108e048a52dc48f0825295e3598b8286db2e0c067817d14760db24dfcb95137e206251dc36500210db623f836d02fa1b1429d889b094e14ac3c6812b0b52211c49a436d8a761b1444d836d0f1a093c095891502fa1acc10882b9122e276447083af10b5143635586af06362454047850c9447029450d47818e962c9c224450d923a1e02187c50d061d287629d817d0685274e03185a28a5f0d3c2974987895a261a4a5c94b172926d662c895a93570ae45ad499d819e11f40a0495f8a760d0a4aac79b0791253e0ec803e929b11d4231845a929712b41b18365043e1482494c2370d8a2b7a2b5cab307c109b65c68487065a15aa135c26d04d5183e3bb860e861f08fc2ef830e8527295430c8acd05250dd630e837512b51cb65ca84a50e5923965c18b850c3224ec5c186b3170a22cc33d87a9170629540af85b50bfa11cc0db88db921a257a458cb850f521b9a3c2c2b90f0906de0db815f145522065c984b104b921d63d38b108ff72e5425687fa90d31e3422a4865970e1584472485b819e11f422d4825865a1b8240acb5516111f965c48021002e07fc2c24747848628721b3c82506ce2e12386c4cf17ee04ca37ac2f91699039e5c780e702020f3c4d9870c8dd31a9c3358a550df2186445986e8859b16541668b9481eb017c31682d301e91b9623e8a7a8db7119c52d446d971e295c23646d191b62e1235fc94d121a253c4a546b9902a2e120b0cb8f14aa0582308c61117090d2e17c834a8d0f0ad45b0466d906e22c2313c2051101151e146885a838307045c244e5821e1392115c22b0a8d14a62948b928bcf1d1c5c345c393562e4a2d9c6a712a904fe3be813e8b0319b45c943f987f22e522b4caef171d05e60bc8b8e8a4316045ca43cd879a2e3a253c4a71725147e0858a6488932e5436d8c670ba9111e4ce8b8886470c8c5ca441793a61ae20f1cb890bce1caa0efcad30dc9073e4328568838f26d4343411182223d8a0dac5c5082d04c60a781c70e45016e02d8b9280e3274c3f6404d88920b0c026405b839e2e1c229836306ca04c41b2836300e20d941b185f500b504c610a882882430b8432e410d8b8a103a02dc36506c6073c5c3805b0026048202dc36506b2073c2268447089e114c1ae878d014e1bd45c3879b0a3e21a402d82e116d22e345c184d7149a1acc5c28173021a029c34e410d971e26ec3f2853b026a077c0da82c3026201340dc8691021a078c2e185b310ea2e7a0dacb85087e296408681b50366078416080b10b8616cc511451f814e2da45c68a6f0d7e1e5c34e8b8e86ff2da4313837e88830cbc48e8928839f073c2298b9306ca0d8c10a851f05721b420e7cb9306ca0d8c10a80a905a6073c220844f170a14841e48b6917061acc4ee85e28a431e6c26b451f839e2e4c1b28363042a113c0c9817d07922e143cd84d6839f2e4c1b28363042a0d645c6844d089e114c1ae851f1726114c1b2836316f2073c10a817d12062e1405381f30f360b4c15682c30d4229d45c7451f8bd602a416983c9039e2adc55e893f0cba1e6c28f8521170a0b0c02d8b83149a186436e86df133e28ec5be847304c208fc1928b7a96fb12ac19785df09ed2dee2ef84f696f31aa45c1444197260d941b18215089e110225dc2610a1a12ec12385ad02c50dfe0ac8a8080630e24018837e8cbb02a450d41f58cba07d25bbcb9304ba2f7c3784b218a721bc2560cac101ad2c064598b2088172e4c2ea84b308151cbe3978246943b2c0450e4b7586ba2bfa2f0c2c311660ab227dc5a90612178227bc4fb17b213da52dcb85115a23845c18b510c32245452d8956861f0c3c268431f84fa0c7a218c49d047e177c187843082233d94431811096e721e43774b6f970a22cc30c86e696ab0d645c6449790360b7c16b82d3092e1d4c5c34b51970a1cf44754519939a272c28c808e80372e1c0b9823710b6) (ReplayFast.packedGroup 6 0x1dec1e54a1397261e3444d443784fa177c21b49e1893a2b0a477cb93116918fe5c480a90d4a2f9c4774243848618fc5728a3d0c8917e606682d7054d07ae55d81eb16790cce0df8aa706660e860ba89e083cf157c27b41d5970e079c0ea439d865a121c2fc427f84fe0e842ba427f84fe0e722fccb8d06be17e411b436d917a0db2505c6451679276e5c68a6713b527867128b3c8ce32e2446586708e3b0c6c38e49df8c3229344ab49cd9712389c0ba89bf9c5e15b24d2c9a5171d194654e8aa307c10a6614c863f15ca28f458645738ae6376c57287851b7a2c320e1c1c3171d0abe5c28dbb0d8e0aba0e1c9131672070c3ec42ed8ca20bb2142c1a7050900de01b8b94861f0c3c5c249af9e462baa469cf2315d91da6791876891873c84576476391863c322e5c5cb0ec50cfe723833e8667391c199411382263872325c1131c3d002e089800a86cf0d9c325464f86ce193a324c3671c35090e12186488a2b090c28a429985321922042c6cb010921d63dd85e8896b029c25a46bf8d7e2e12404c809135d200e4698b948ad7200c2b54013802621d242dc6b310b518463088b82936f2da44ef49298a7224a24d8c9e1172512563b684948cfb1aa433e45358a6a2e4a42ccb89015226da2abc859170d12a62ab8b92824f12a40c981269337289c5ca45b9840216e2313c0e3137d127e24f8626840f171c1034061818a01821e2ca8717290dd621a8374802b0f1400a457d938215f22f6c5ed170524f60658a3a827f24f409f43f192760fc2375c4b30ff10e5e4e6899a85db1d641cb82ec86a30d4453e457385321452081cb891c4a1a6c08145218a422e120b8c57302e101861dd806089a31bac5c2428589960764515411789a229dc4d84115822a045a0b8c28502e1280e4708a3708b527e623989b50d2524a6288853b14ee0f82485c7150e1e20e2064c1c91251013e027823e8133242c0b14087810e02641dd8217019116065c985610b0127ce5ca89b3168a0c8a4f7c5fd02721444264444b8786112a4f0c53b02e61b024edcb8d1276197a4e4c4b308750e8e5c1861902bd027e04f83a316a5155e2b08556938f1dfc360408585f202124dcc0cf0d660a9a2b5c23b0e7a15aa2c6c4ad0b19110e5c98195088526be3bd8a62931f2e3c4d98760852f2e2446c8753052d262645a8b868afb20742be46ef94aa27822ebcacd104d00a65c780890051148629086ee8b4f0d8c4fc878c8583169c16084690bad00de01b8a268b8312b42e04015802a004c5a4497d970619a426b43b186c60ec22e0c20d0b81234e5a281f70da9228e4c485fe8bdb234c2f64859941a311c42c486197260d3c41d42f5886a017c4be82f4892b1d4c24a428190c20a045c4474f9ec628947b245c18766228a246c2d30abe12342e086c28aa72e544d9874e8a6b154c29a4399873209fa17acb8d08f20bd2452c16f1149261631688d90ded08ae316822a871b171c5a2838c878311f41e084548c2f2e3c30b8709062628ca3e1cb1b174119f646c862d14de19f23c2cb871ba21b1c3e1439790ba1e521bec3970bf905a61f1816910f10dd602f837d0a890ade16482b684b315442ae8b9e825f0c4c1ba4077970a04bc03b82588e8f08c42d942718e8e193a027cb890142013c1384045808a0e2a152c785054a2e4c4c2855f04b91e164988b928ecb1e147b147638ec61d9456a8f0a910f009c71e47398626254a322c2430c891bde344822b94e21bda013c98f131a08ac013873890e321c4427869388e62cb444345938b261a4a4c3c9e11322184c2c947c39bb618fa03ac07517110bf61a682fc83af0f1c4e28ae080fb232c3e1402f805e01f40eb498586b22e4a16ac17d019a28845168b88858b0b1416a8b9e867b24ec19e494588fa13f221bc3210ae9040e7198e488183040c21b80c08f472dac59b47038ea21c0a035cb8d1dfa19d45b3404f809e01ac20d428f8f460a3a497c9311125248e45c8b5f090510fe2fb843e91c70d640fc48a38b6e26120dcc66502a501ee4d788a3171d01de03b807b037110fe457843e914727144e487e28dcf1b9c5c248939726157c1ac825c9123091c40f8681109921b65808b8483cb07943fa8b848ffb1d143d2478594323d923c0c135122d137e52a84de887f19a421f472b959a1d244754127824e238a38cc9a310da2ccc0f5430f937216a409a808b122e0c3a0fcc47903f11bce5c2877516a11b9e30c86e68d732e0c5c288b30c3219ec52a880109c224343d486b88bcf296453a81b28b9b276c5c945b9825a248a2d7c94514ce1c620d0c1a1034e20aa2cdc23b063604fa2ccc17f04b9164e62c89568ad7202c3794557893a1b02290cc4b0dd912d65c3814d0ac229a4050828d096900de25980368a3717144904519970e063c02b85e689ff154427f84f6889716dc225415d8e560574338450d972605f434c44ed9726062c3ae44c7829213a222ec0cd061511265c187d5117a19bc61e84ca86db2e1430c88a285d31a045098a0a851f21b457981ea8223155c5c640338066000c088425f88fa11720e7ca6f12762a020abc2df11960aaa095c511086a14aa091c36307822aba04bc0970d5e2e0a04bc1cf172a048c50e8b871122033c4468895113228b45c48b45051e025c589851902ae0f1c047874b0606093c3a984490de619c454b8a9b153e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab403843998ae62e3a13fc39904fd100e46888088027003c00943938f0a2e1a135c26b1711028e10180a287230e445c94347868e2e4a1b3c39306cd0ffe0bf89c88583150416043fb894616e206fc0df0c4d0e4e121864886c312742b0852e86832334353810c80d73ba403542158b5e2e320ddcb95168a154a0a1c35d1276117a08bca4d0d25043631186fb0ded04265c48e250d3626fa003cb93000e127207cc2a51431036e288852a815b2e3c4dd87d881030d8c1e040558a6215542954007800e01545c9818b0b8a130202ac7f9172615842978b83000e062c1ae805517260d645c6894b06ba1584297800717122e0c457818b075e02045c9818b12bd02065c2894311562b3426187a9049a061202acb8f1156257c5c2400781022e4c00380cd17061a9c02a40819726033400385610b8a05342ac84f909e229a4168818b170602b43ea8619171e0ebc3fc8365042a287c2548537097a12fc1fd83ff1582100c0408276815b2e4c0c5895f170901562e2810d14d204844a2885f0152050c02b8067042a2312016c5110a7623aa003c007005a1a9c5c1402d800e22545c98a1d113200b42c1818b0ac214bc3b480cd00aa2e3c50c8b8d075e22b420f880d05ae27b423e8b8311c211a4231861508521864379891507c203e40dd81bd06261e6408b4007971201545c7858317261584439802d0a5e02b446680cd14322e340c58769115a107c4068b8309061f4c4d8835d0c3226341d78b8913da28944708851034608a40038222815b2e4c1d883af0ac2033416b89ed08fa2e0c470846908c6050430a84290c3203e41b285ed01b608dc0848a5a805b00b43598b82805b107c2c18b69171222b401683930eea1ddc0ac8b9317061d740e78b8c805b2e4c0c58583115a107c5b4880d171201f42b0887300aa2e3c1b0834317062e4c0c580cd05ae00b429c851113be0ebc056847d09be264c5fe8429068118562df86c28b07289c5c2405580aa2e4c45a8b8d03162e0c2b0852f0faa186452a8769143a22544e740559726062c5c2853b019a26c444d8a3106ca2e1402a89aa8a5f14e429745038a721444034441f8e5a2e4a140c49d0b8a0c94281841e836318043a78b3b0c2a26440d840ad815a0a022b1cee9171a3bf433a856289131eb447b4069948e01a2035cef100d50b9e24482e68987186445789070c7e130c228879b0b0518fe52e84671272276221fc7f10c7d10364c58919081902b602880ad005904065c186a7020210fa39acf510e6a08647ad47cb9ea21de43b58f5b02aa3cec15942199186086446947559ab21c546ab43d79c4a2e243aa8b530f960d5408083d685630ac41aa4a2593da23845c186190af50fc606283f0821301440848a2493db11f44f644c79dfa2e344cb8a3281b7128c263402d80a200b406d4a3787860f1c3c14281875e11f407b40239c7a0a0471d40218046008406a410f8216043c5254017802e007406a44c18686127426084f8946719d457344c389860d0a515c74b13e5289e5c98561093a26c21ebc9a307ad076e2b0817303b5289616b80cd01b528861a789a0943311e41ac814090bf11f442f443f821610fa3aec18b0eb9217e170885e8c43207c3108246890722bc5af8b2309052636528898d12ad279652e857a934f1acc4d34875971e26cc43a49a796d2020a3e5cb530eaa269c3e542b39de20aca38ccb470e3219223e5c64306a90ace3b182b2896b2e4c4f288cd0f960b7c25a8b8893e31bcc11d40ad815a0ec436549e58f96017c16f847d165e2e4c4f280ad0f19160e3a48b27159a1394413810b0b0527965c9818b1726158419849cf89c22d4448a49af9726279c29449a1875e27924c0c5b50af5250e4a18b8492930d3c233879092871d243734917959a277a2eec9390bb9020e4e280828dc3177c4f042c59ba22e1c16281d30dc10c765c48e2702ea0c7204fc09f071d14165c28acd140221e4282824691e3133c4a443fb87f60fd45c1879b14ba22bc36f487592862e3a25acb87029a171424e84b504d50e765c6855f073920960818e1110b91b7636e815b088d1e9e5c1899f0cd21b720c0c53b03010fde1fb88e1139e2e0a0c0c18107211e063c08b848f0b1dbc58e4781915a27c23b4c51106851cde49a852a8d3b1a04223443f887e2e0a2bdc3a30af50fc6052869c810729341f8407f8406020a03cc07f00f11c063278b3d13460ff220fc561083d177648387368ae7295456244ff970a14ec48b40d581aa268226fcb8d06b209b2242cb95139623c2221c3d104321da2210c2430f0a36f219ec32d0b8a121c5544317846e1e9c0968384858b37442b942b395ce26bc10ccad51e0d07c65c282b90f01079e02c8316816705f415c82b28147029c1da81f081432e3c4e08b1480a7186435e804582a6137c11d40098b8a0cb42af849d09fe20940f384850142177c1ac804500a611e401886f104ca14dc25f87bb032a04943808215046e03442ee80a710ea115421088e101660cf416280091301014e1ac832d0abe2e5410c8443014501162438053015201124c0c9d50559237610c8980868f12742af8347164102860508359065a12740f3855f03e61bc444984bf024a240a050c4790142127419685c500ca10843dd88928dc32d1c46e864884cf0cdc13340a3972a12b437080a28dcf2e1456686e68797) (q (ReplayFast.packedGroup 6 0x2761d6823a811714e424e8305062e240c1a9852480272e4c0098b95094a2e3c1d987e28027004c0998b93171e028c17d401f858214ec00f895d09f604d42d48061039208dc49e85a30aea0274045831f057e03045a542fb89f6257411b878d030104ce79e8dd11a6236ec3228e1107aa38645c38b850d8e06fc009817517062e3433a8efd1dd2145408984c310ba0da43b3846f172615b418781ff1e7a158c5c28b8f171a2e1c0998b8d134e2e3c03083af0ef211f41fd886882673d442e281550ed604ec09988d1119601d417141339fda2374051876f1166147424e86190b523efc1d783b112060fec3c6816b08220f84189813305c63f3c17d8f750ab10c3e0098b93001f003c5c740839e7a3d140418b8e83c705540d6c7730eb5003e16987790b910036006800f0f1a0602013cb6b15f1004e5c98b8f0b52004c3af819080272e245c38027171a2e0c7088d3107aa38647128e2f17263cf433a8efd1dd2145408984c310ba0da43b3846f1f7e2e3c6e88b851b761b1c4db8645167a3dd419f8563035a2e4c0138013171e1de45c68b87170a2e0c5c785a911662e241c9876f093a22644db88cb02ba0ebc23f808113da11f447086c907460d741b2878d048e211c09688a10e6d004e5c98b8f0ef22e4c24e8b83170a009c5c38b8913ba2e344db88cb0ede0e4c30c88b3171e05745c1899d075e11fc04089ed06ba0d943c6884711c2093c0098915029e253c0f141ad9ea2055426f813b0e9a275c7f685c10d85064609a853b02fa1274509852b041224d2015c13502fa0ae429d81b309f61274187802b113500fe5c18b89170e2e144db83af11961dbc1c98619116627744ce885b06ba0d941b188e108fe211c48182370d8a05741278b11122a053c012803e82bb2e145c38a0d02562c1a019cd310a2a384408983d510ba38647128e2f1ba219145c386c7167a0cfc2b18b8d0cea3bf477484c306d21d9c23784df17062e247f689b71eea3efc09d8559117d009e5c98b8f03222e4c7748efd1a621454708811307aa217472987951e7a2e3433a84c306d21d9c2378e191ba22e1c5c28dbb0d8e1914199815d1726009c3bc8b8e804f2e1c5c68b93004e172416e82c905be3cf433a8efd1dd234c428a8e110226130c1ea885d06d21d9c2378e530f2a158c6e88dbb0c8a2e143638e19066601ac7a28fed093a2e245a28e251c221b1c59e8b830c323efc79e8b8f171a01ec7ba8a3f149a2d745b18a410452154c24e8b890b522e0c7b18f650eca10e421e88bb10f625c426781ad102600ca2a9c7730cf20dac2e086c307521a3c04d8abb0046213c34a89db025626320c8c17d09f6284400785a90ebe1274509415d9dd23bf4558806b1e7a3d145c780839fda1d7203dcfcf0a3a3efc5c781550b82160a013cb93171e16a4013875f0f0d009e79e8e111a620f5470c8e53170e2e143638dd11b7619141998fed0a2a044c42e879517262e3433a8efd1dd2130c1b4876708de009c49d8f750aa5009e5c987851e7a384469883d51c32394c5c38b850d8e37446dd864506663ba477e8515022621743ca8b93171a19d426183690ece11bc2e482df1e7a01ac7a28b83170a18647f68ee91dfa2ac42b18b891f7e2e3c5c68b871f9e127428e875d168a009c106820b041215043c68f750a4a2bfc55c8a4d00f6020c49486d50d5a06f411d880b032210240ae8118804f17245c38b8317122e345c78ee91dfa2ac47f6806b1e7a3d143ae8b45093a0b7c5c286190ac60aa416187591eea2934013812b0346277c2d78472804f3ba479e856300d63d145c78efd15623fb43ae8b8717122d1428e8fcf05be3efc3c4851d1f9e0b7c79e806b1e8a2e0c30c8fed0ac62e247df8b8d170e2d143a787591eea293404185890d5a202c0de86370222256c56987b9004d1e263a787710eda023c45f86d48f0f13ec0be8a11001e12745094785971e1de22a9cf3d0ac601ac7a2851d1f9e3efc2a9477988fe0ec448147759c222aec3d181708ebb3bc47df8f510f961cd40aa85c11eae1d6e1b583a90d85009e01381e28eb314747e78fed1f7e154a3a7cb830c322e245c68b871112154c7ba8a4d13b616be34081d9088d154e5c785c10a8316bc5c7442182aa160a1eac51508410ef64eb83bd0a8224b41ea8fe50aa60d2238ecab90ad517665ca89d10bb11c665ca89c515191bee5ca8b450df51c5e5ca8b4514e51bee4d9865a89f33d440aa84f8878b2e545a2808f07891b0e7e78fbf0a3a1552349cefd1dd22ac403586499de21f2c39a855889f31dac27c46279eae19e4221c3a906d6155219ccee91ea22e340358ef10c46110c39a84df0671188e33a88c28c2b19d41e843ab81d60eaa2f6c68d06f513e63a684f883c3078438b823e8b731cf426845af82aa1dcc33c833986d60ce22c1c7730cf215622b9c4df0d1a0dac46a855489f304ec19c40938126147427c456f9dfa2e3433a876686731e1c4eb83d5128e0ce47f285528ab31d344eb85558f0e251c1ea8fe50692154e1df81d086f73da41bd45418ade1e22297c56f1fad13e64b3878889e33d747b744df9eb61de2005c00b0eb5130e005875887ab405c1ea41d1a02e0742260c46713c912fe0078b5689131ea424444bd875e2522071c0e30e39128e2ae8614881b10345c6448382e6257a20fc2990e3106060c08b9280e3) (ReplayFast.packedGroup 6 0x1d745a28689021a1bdc418819f013a1bfc37e88cf15d2099a148cd310a2a384408983d510ba394c3ca8efd1dd22ac4176856f171a19d41e881551c322e1c5c18779019a1724169802b0d8e3744322833300d6389459e800f01762e2449d8a550c3219640018abb01363d1c16f8fed0b820a443ae42678082099a148cd310a2a384408983d510ba1e5477e8ee915620bb42b78b8d0cea0f4470c8b870d8e3744322833300d6188c3b98fbf167a003c49d8b8314aa186432c80031576026c7a3867906d6142c7f682911276295430c8659170e2ae424e85a913462dac32188f11112144412f42918d8617441d44003909e12742d4802311e625cc281800284bf1db402240bb801e2e345c180bb03ea007c5c2422b83ea018a05dc0bb001d007e15c817d08fa033400f88fc817712742d483af08fa27b423f808b019a0fa423181410b921e3416482dd025a02ea001c00311e108765c2893b159a244c1498a0113d611ca0e9c49d0b5219140e98dbb13462dac29d88f0832316a40c841f592262b34400402b80562e120c8c75f0321003e5c987fb001e2e4a05fcd31170602fc59e40c194de24ec1bf400f801e004c5c740778ada23cc0604013875e2522007cb87171a003c0098b8300ee1acc526893b03c62e140fa8b8300ee004c5c78b87136e018a0faca2d1711078e5c188b30ede186456683a30af6227c43c87fc818315b419f884f07fa2cf2031cb85093a018c10480c0821719fc37c822a817f210432787010216190a03bcb8f00ee2e2405481d10402178c169407783c62e3c0cc8b8f002601dc0f18817170e232c05f419992ba074205fc47d05820ebc15c817d019a11fc4f6808102821e342318365041204a425884bf0d0e26ac493814f05ba066405f8291043a2d620f1c013170e2e3c5c6800f17062e1430c8acd0726037445983af08fa03340a0845b06ba18fc48a84c080ef2e3c5108b83170e003c0098b8f00ed07462e283af08fa02a42d3814108be1b2c195897907b227d203bcb8d075e074409f85dd03c603344658a2d08fe11f404080770281078e5168b8883a304fc2ee8231170a2ca4459876f0c322b34373886d0e7e24542cd808f03ea1414413890f06ba0f8452e845e8333176c12c852a80ef05f41b2878d13ce093c25f88850475018e0be82b90b5214ec03b80628027004c5c78b95041a0fe2031c17d057204d40f88063086105465c9883b02fa0d4c1a685168027004c5c784bd172504ce55c848e822f2e0c5c28ab90c322b3449d8a4d0a261d1428786ad0af502765c68a67171224ec316867d0f8e12e2045c0cd08fe0204481401380262e4a041c3af13d9004e009817d0a76129c1c883650a2d004e0078b8d170e2e0c5c28acd0c32004c55c8a4d127618ec4ef89d90ca22a445508513058622ec460808b149e05fc041820d11f9020e5c68083171207fc0bf8b0e81172e345c2800f159a2e0c009893b149a2e1c55c89d9022e00a45c481ff0c32194428982c305a60334156408383ee0e1c23b402981ba0272009c0130b822e3a009c01306ba2e3c066847d0281007e23f879d0281004e7f68f751e7a384469883d51c32394c6e88dbb0c8a2e1c5c286c7066601ac7a28515022621743ca856305da15bc237800f17063f3c00981ff17062e1c708800f1ca63cf4698851502260f54176885d0f2a15bc23785631ba236ec3228e19170a1b1c199806b1e8a3dd47e7802900272e14363851d171a2e2471280830026312400f4083970a186456686c7171a2e2471280130046213c438882708e61894228864d15461b64289402980522e3a009cb3d002500a63bc8b0e803f2e1430c8acd149e213c438882708e6189447a87df0db21932009cf3d171e2aec04d868f09e205543b989a90779003e5c98b8f0026083c2f2801f001e020c5c7400f971a004c007808b1706007c5c38b8517262ae41188b83170a1dbc5c7849d118e04e400085390622119c1a7802916de0c5c0ca816a81172e4c24e801f171e14e41c2812d069e004c0078b87170620844118b8d0b360004365825e810716a42a4401f8026003c40b8b89171e2e4c00f8013001e2e145c1808b102e2e240ba8e111a620f5470c8e271c5e37446dd8645170e1b1c59e865500d63cf428a811310ba27345c689a717263bf47748ab109860dcc2b7846f0105022e009800f1726205c5c4808b171e007e172801e818316a43af8a1281172e1c0078013117e3dd479e8e111a620f5470c85150226217440b89cd0ac6130c1b9856f08de389c7178b8902ea31546e88b851b761b1c3228b3d1fda19540358f450181003e5c9808b001e2e4a060cfbf1f9e14742a0400f819a004c107807b001e22fa03dc2b902a1003e0078b8717062e1403d8f751fda3cf47088d3107aa38646e88dbb0c8a394c363833300d63d147748515022621743ca8efd1562158c176856f08de004c5c78b891c4a2cf4060875c80f73fb403d40c1971a2e1c55c81f712763cf4533891d0956262c4c889731576026c34784f11f7e078c5c7407b9a6237446dd8645170e2e143638e111e7a0f5470c8e53066601ac7a28515022621743ca856305da15bc237807a8027004c06640939f7e3f0c2978877077e0744049834881472e1c3ed81990e45004e0098b9280532e3c1dd80288027004c5c7834f0dc9022e5c7847f0115))) (q (ReplayFast.packedGroup 6 0x2f631486f4813f2e245c3876f03fe027a05bc003111e2e1c00188d105be2e245c98b8d001e11f405481c50b0e17fc24e80b7141228143f280bb02621f342ef832506ea13da05bc2df171202a4135858b17261274172847d11a207fc066885912fe02ec098893f028e010413c83250f760d940da86d3016e02f20e6cb890b8a02a423e827b036a2a6457d8756838b171c2de85fe835b2e1c23e80a9117e03d441f85fe821b2e242e2809f819a2e245c3847d0152027c07040bb971207fc2e2813100ea180a04fc14f01ea142204cc47d065e110454486b51279011e29c8b89093a10dc13a40039726000c0be82b911fa082c104878d072214ea01ccf570885000e5c18b8d001e00e40018b8503ea0d3c51787bb072214e2001cb83170e003c0018039170a2e340fa834f08ba027c55c8099164a29240238a39147e06b443c8a41021a18940e281cd05be02ea0e6cbe90412082c066834f014e0aac42389e705f205fc4bc87910aae0dc429641c5971a2e1c3128b83170a03340fa834f039a0b7c05d410d97062e340078039170a07d41a7810d0416127431481c4821b00e45c28b83170e003c0018b8d03ea0d3c22e809f157202645928a49008e28e451f81ad048e037441a810d05be22240bf83910a7104365c18b8d001e2e140fa80cd069e0ab4153810d056a0aec3dd879108ca127429c86290a021bc4481855104b2005421785b10b3e08e427541cf82fe0e420e6cb8517060a9c2f0817f0c21071648185cc835b07140e684aa8133292459280990051066e16980a700fd027e0078b8300722e145c482d3171a07d404f40479726011c0be82b911fa082c104878d072214ea0a2c5f10721043623d84a2808f2e145c18b8d001e00e40fa834f03362e0c5c38b8d001e00e40238b85028a0b7416481f5069e11740018b25157204343a58665073104361a78647146e083425685b70b1a1e442c7859108ca04320cdca2f0f760e4429c414583ea0d3c066847d08ba2c9405385c90946064c3dd822b0f222ae42358465028a1e0c20c84b3049a240c183834a828b17240c980a7069e083425685b70cce0ab42c782b5021b17c412c86f081a7064c440407f819a17ac02040479726011c5168b88808f2e4c5c18b8d001e00e45c281f5008e01fa05dcb87093a14e44738af70e61029e0ca80d30b91027e5c4808d0c520344042408d83260fea042cb8903fe0ab4153890303e6029c11c827480ff2e240ff80cd0bd62c3c0ca822a808f2e0c5c6800f00722e1c5c289bb171207fc59280cd05a617ac58782ad0bc205fc0ca821d171207fc2e2847d0152216417c8921047225ba01cc0391725010616981ff0b8a11f427e813101520be402380b10aea09dc0a28690807302ec24e803902fa226c1b2836308a6284201cc00f017634c428a8e1102260f5472982ed10ba1e542b780031e7611bc77e8e191ba22e1c5c28dbb0d8e191419984c7010a01fc5c18a490d52270c5c68a6f170e18b424e88d90afa010429c834f15ee239c01c819a80832e0c5c68a490d52270c5c388d91fda29bc316849d137601ac49d8619039e3d1445f822916ba2d8c0d6867902e23d5c7a88b450d12261408688310dfe1d44020883300b61c9203fc31d1de63c1c04f8f45011a14e41a7839103262e240ff8b830d52003c31487bb1206034403f879b05a60a42046cfed0a3a026c45f819e810b12740428b8903fe023429c8859026210da148c5e114e9099e2f68092835b2e0c3548601157e19ca0b8cfbf035904c616980cd0cb902360018f3b1ba234c46dd86451ca62e1c5c286c71c22021418e83d51c320ccc7798efd1e0e027c7a28fed0a2a044c42e8795098e0bb42b7846f001e026c28e88bf033d02160018b85171a2e0c05d800f149226ec0988539093a2e1c066862908fa0d3c1c88af70de2239c0ca81930f76240c2ab85510aba211c0428791014a25bc23584650f3605c4189808d0e2616b4386830d14460b7c164872113fa10bc1e785b1083505c606689e10dc221245114131819a3fb45c6800f017624ec5c18a49170a186432c80031e7622fc7088d3107aa38645c38b850d8e394c6e88dbb0c8a0ccc0358f451a861454089885d0f2a131c28e849d05da15bc237800f171a2e0c0cf809b02e204c43aa817f0eea172459a8b3c8263350c6e88d311b7619145c38b850d8e394c7088b8302e2268c3aa8b6b0c86177c3ba82610fb6222459e823f05be38941928af50b92171427b84f500be10d4098419f9f9e3efc34784f10ae63d4434b81ac817702ec29d817d094e0e441b285168177000c79d8d311fda003c0cf8e531c220f5470c8dd11b7619145c38b850d8e0ccc0358f451dd21454089885d0f2a131c77e89971eea0bb42b7846f01763efc34b87730cf21d344eb826681773f3c05d4267917e1b0a115c0810de9067e24e834f145e1eec2e6416188e6236c12340f3879e0582001c003172502ee7ba851d1f7e22fc324409d8c3a0f82001c003002500ae56e80f30ee9000e5c18b8d001e08ac00181911b75000e5c18b8d001e02ec3bc80cd0b920b7c1698b89170e00ac7f6893b14aa186432c800304521b1c71289bb1a621454708811307aa217472987951dfa3ba455882ed0ade19d41e88e191ba219141998b3d00d62aec04d8f470522350c3168a6f0d52073c33e8b5d16c6) (q (ReplayFast.packedGroup 6 0x2e0c007809900922e1400180470ede22cc30c849d03be205c44c806300062e345c3803315b230c45c18b93008e01245c289b7001e0334040847d03be0e4c14e89030096288c063853d0e2a06c2031c4d502560d740e085fd131a17fc3ee8222807f0e8c53a879b002a057401f84d4809b239c302403f86ba20e200ac2a1002a240a019cb9317062e34007809900922e140018047170e1dbc4598a55019a11f424e89b70726155c0268b8d0006011c0248b850726003c5c3876f0aae14f45c1809903ea033428e8fcf1726205c6dd8f511132012c019889917262e1424e8b870ede232c04681ad008207041b28afe806700cc01f8f3a809b0e8c41c835d0d7e115440087bb15fd012e5c18b8d001e02640248b8503ea000c066851d1f9e2e4c6dd8f51032a064c3bc80411e7600ca024c049170e000c5c68b83027e011c40b800f08fa012c3bd8895112e23ec06f804d1031012e5c18b8d001e000c02380990092012a026c61b015608aa025c91303ea2c9415c8b9302fa29545c3813f119604d4286853b093a018c0ee81b30422028430e874b0ca227e458588fb14f1012615c8b9302fa2e0c007809914aa2e1c0018b8d008e232c09a850d0a76012431686a70afa1274108804b0ede21fc3d6832709a61e7c20687e90d46091a025cb830d4e2e1c5c6862d14aa232c0ee86050b362414206866d0bee07a4335804c80932e0c5c6800f00062e4c29d817d094e033409a82b9013229545c3813f00ee1dbc3bd889510fe07c419381b311f6179c30e866b0cca166c18d8905001a127432c86ef0d0e012436084bb0fd2012c2a881fa80ef384469883d51c322e0c5c6800f00062e4c5168e251c5e350c29d817d094e2e1c28680cd026a3efc15c8f51013219d477e8515022621742618ee906d21d9c52a8047102e232c7f68dd103ba064428e800d093a3cec4d5868704221b0423782dd0aa23f3c05d8e111a620f5470c8e2f1706003c04c8a55008e2e3428a811310ba37445c3833f00ee09c43228d591aae242c6de40bb8ac6137c05d849d14c210cc2d2884a817704ec2ac81711eea3d5c3598b69136e24047a288a71b7a06cc01a8a6d00d622e432280bf025e221c32a409f964a28aa04ccb8300062e4c1a78047170e21845c289b7145e17cc3dd83790721011e45f809f17062e340018047170e026441088230bba166a04cc09f17062e3400780031712011c4108823170e02a404c8b29170a2c9409f8a5512262b3418d861911f60934436866b02c10266023820f0006027c5c18b8d001e2e4c4108823170e2e244ae8b25027e244c2cd874b11f6038c19780990399027e77e8e111a620f5470c8515022621744e68b83171a003c0018b931c4e2e240ba804702d6265c26183730ade1854410882318aa2e1c7df810d00d604fc31188fb1f9e027c34b80e70175027e5c18b87171a003c0018047021a147441188210b3624147e78d311c222e4c7138b8902ea05ac18d8a551f7e3bf41ea8e190a2a044c42e89cd132e130c1b9856f18aa3fb419c8f750d66240404f8b891459027e5c2876f106e259404f416b87aa38647178dd1170e195416a8b851b761b1c505410d972614e45c68003069e011c5c388e7093a2bdc04f40e78d66292419a409f841e220c08640479726011c5c48586808f2e34001809f008e269c5c14047970e000c5c1800f171a2e4c11c8047013e2e140fa834f0ede22cc4d98b83171a2e140fa8b25170e26844888146816f30d4073409f97122e1c5c18b8d001e000c02380a9016e2a14541847d0455011e77e8e111a620f5470c8515022621744e68b8902ea389c7178dd1047236ec3228b87170a1b1c59e8655132e130c1b9856f171a18545c18003001e3efc023869702d62e0c0018239170e2e140e280b70966027a0e2c1b5019a07120b5c06b134e188c7e780bb8a3a3dd47f6821d1725027e5c3800311a20b7c5c9834f0a721bc45c485c51266137419080ba808f3efc77e8e111a620f5470c8515022621744e68b8902ea389c7178dd1047236ec3228b87170a1b1c59e8655132e130c1b9856f171a18540018fed1726003c0b58b890152000c11c8dbb170e2e145c9809f0b8a18a416f88d11266162c3658a1b008e07fa0b5c06b1f9e147404f85c511a224cc2c58b8314aa3ba45c2876f116619247ba86b300b624ec06680410da206540b5424d88fa0e0211ccb89172628b2115cb25027e2954489859b11f619941c0414794aa29e428240b7972602dc5c48586828b27fc0e88756816f2e0c0078b8d172602dc5c48147001e000c23e8b93016e266c1a780cd0a4611640a2414783ea2e14516414597260d3c5c482e503fe21644bf87bb04f2051205bc0b71a621454708811307aa21742618e19139a0dcc2b78e271c5e2e240ba8fed17262e0c5c6800f00063bf46e88b871f7e14740a38b851b761b1c3228b3d0caa265c30a81b51eea027c34b822b016e051c5c28b83170e000c0da80cd038908ae03586231f9e08762c18f451e76074404641c597260d3c24e85cd08fa148c3dd409f97062e1c00181b51eea3bf47088d3107aa386428a811310ba27345c481751c4e38bc6e886450d8e2cf432a899709860dcc2b78b8d0c2a14747df8fed0b8a07145c68003170e2e4c1a7853911ce027a0e2cfcf0d2506d63598b690f9d051e5c48b931459) (ReplayFast.packedGroup 6 0xa205fcb8f0b9e06e44554099818622a2006c00d093a2e4a006c00d004e16aa049c20f03fe0834451405587b6119c2304049825a082424d4027801a289c04c8093004e012400686b91726144424e85610d82062a024c00d144e00345c9849d170a2e3c2d480cd030a062c06a820b07760224350834300aa1da402485370802108c213840505b20a244ea8a1e81272e4c0f7800c809301241fa402797261fec0068a27001a043408580bf001a03ec21f88171ea23fb404c867501ca2e1445a8efd1dd234c428a8e110126044c6dd824310ba0da43b380df1e7611bc5c1861914aa22cc1128561093a350c28e8fbf0a2224a4270890d11ca1ea40668f75016a16d40e0864306ce04142ff8fcf10e6171c49b840f0ed60a3c013856302761562086c4a90315042e006810b017e02640728b851706186452a88b3044a14442708489016a2262085c4a9031504162ca83a70426112a07dc00d020a03ec254818a81f72e0c05f809901ca00345c280df0c3229544598225093a144427087a9016a16d435781c1122a08c40c480d51366077c5c188b30c32295407d863116820b3c0ec815b0daa1b5c1e1849e820b003408280bf16ca2e0c04c80e5001a2e1406f861914aa22cc11281df0ac2127428884e1091202d42da80cf122a093c07d835d04ba063c17c847d01750416254800d031503ee4d98b830c3229541148843131a18c407982cf0e161f0a06fc00d01bd03965c7800d01bd038e2b085bf05cd037e23f818481ab0d743fc40c7875e11f423f8868817f2e4c0f7800c81770d7449d8454806711d401940b59706295428889290b6a17f448681b681472e0c5c28619130102660068b8d00ba20545c9404986260fda013c5151c22044c6a1829910ba3864024856d004e0a1a024ce11037e0122049c1130985014e43c8052801b000c5c9800d093a1de4449408d86b2012a03bc3130f36278c1fa40698ede05fc2e4405393de1342025c0cd09020502019c46308c1008e0ff80610043240c587401780ee194c11f400f89021b2c0a0400d97261cb445f808d1726127428e80030abe2e1c02586c71e762e3c7df8e111a620f5470c8515022621742618dd117060d640238dbb0c8a06fc024837301763ba452a86190c0e172c237800f11b215f400b89bb136e1aa435e806300a6394c4e180e5049e1d4c204833300d204645258fcf1dfe033451f8fed1126065400686890042200c24b81ff0bc20262006cf3b1de23c1c5a98f450ec60acc5c78f510f961cd40198f5706d6003200bcb87011a003c46c8b830096000c5c983590abe127405d86070c322e3c52a84791126166406987bb00462abc22a89c301a207a439c8124801f3cec69885151c22044c1ea885d09862e1c02586c71ba22e0c0018b93011a011c6dd86451c3206fc024837301763ba42e5846f06b2157c24e8607171e350c7f686f1017e26ec4db8e5306660acc0498b450a16028c7748ef11dfe3c1c5c78b831b76147479d8d31001238941eb800f002e3d140cf40a38c32295449d8a671572255c022896308120ba428140939c2234c41ea8e191ba22e0c5c38003172602340238dbb0c8a012c36380bf136e394c1998515022621740df804901763ba47788763019a12741ac855f0de214c429b859911263fb42408d431e76130c1b985cb08de181c5c78fbf1ea2066c3e5832d0f7638942f4800f071e3d1439a8f5706d6024c5c18619171e29547748dbb170e1b1c79d80031c223744698893b113e255c421897312da25ac051853d0c860ea4165826681273bfc1c48031002e02d435d868d08da024c238837b05e22c0c1d58b3a817f2e4c001855f093a0d6444980d3032a0be457040bb80061cca04ccb830c32295428986d1009a060c0a9408d97122e4c004800280ef041407d40179c2234c45c181cb002e043c13089250435018e30c877104bd01365c186ad12c100e67a88f450e6a00e2025cb9300062e1424e855f06b22dda023c49d0abe0d645bb403389020cb4544402b878e26cc495402190360a5a00bce110396008400b80d515f2268c165402391160bd4390400d9c4a15542b983a9039638444318b03001a07aa007ce111a62191459e802b170500360118925126d000e00187fb1725000e45f8b83170e2e3400180470066003c5a289b3102e232c5c9849d001a18b435383410d1229c4085883107261d445c2884d0a7606740d38435138e0bfa006cb93001e000c0238b87171a2e0c09f8033038e027c025876f170a14ec09a87ad00021dfc5a28817001a225c15c81f1108e0b344e9404b800600cc0668b9317062e1c5c680470132003c24e88cb102e269c5a289b314aa02040258b93170e12744658817168a26cc52a8a2d02fa04d429d82b903221434360821110ae01342ab8839079e19ac30b404d94aa06cc01a8313025e15a40f4404b970a22cc1c9861900962e0c30c8a550d020b3c0ec899f128a111a025c03f0ef200543f0847d053a00544818641018d01262b683a1067d00fe5c28a55170e057441c86bf16ea2002019c8bf1706003c04c8a550006011c5c68b8700922e14459876f0726186411280330c5a1a9c35c8aab0dd2144441c835d009a0c6a019c003170e011c4658049170a1dbc5c188b3171a003c04c80cd14aa2e4c4db839301021274019803f171a2e1c0198ad71726)))) (q (q (ReplayFast.packedGroup 6 0x2e4c09b8ab7170a00840288a41025900863ea8021171d014609b812d038a2e345c1805103962e145c98ab902e20086054805b08fa0ec41d7802102f21e420b8cb83149a2e1445e8619003206745ca8b8f03fa07040b8804506262164120823d1305072e09b8b9302fa0b4c066849080a304dc2e280a9170e23145c98a45050201442ba41c5826e06da010c1f3004106de0048b9282e32e545c781fd120a2cc209bc19d172a04b45c48137036e06e40aa8f51039634c41578b83170a07147f6816117261b1c6dd8103971a19d47298ee91c4a34c428a8b890d36002c1e9864b02061e542e58efd15620f4452087d51e7a158c09d81711eae3d140358941168e041432241cb833a2e540968137036e2e4c5c481b9100e05d20dccb83149a2e1445e86190032201c5c781fd0cde2cac486890514d62424405856b030621f40dc41c58a3a3f3c0ce812d171204dc0db81c102aa3d440e28b8d0cea394c7748e251a62145434d800b07a60abc32581030f2a172c77e8ab107a21dac5c18b850c3224ec5268229172a3fb40b08fbf172609a43638dbb100e20b46e88645168e2504778806b0c461cd401c81711e7a3d5c56d84491e8e2cfc5a18d430562026a0e2c19d025a04dc0db81b3971207045ca8b93100e05d62af849d065a18d45c18a4d170a22f430c801906b206fc1d788930b321bc4303890316a2054c4508879036605d20e0cb83149a2e1445e861900322e544038b8f03fa19bc5958493121a241453589091016156c0c181b98c6618820dbcb9302fa0ae447e41b193462dac37041ab971a14ec0be8b89100e2364316867d14de14342a28705065e0bac3f380ab0b8e0e44227844d0829056e0e98184826f2e1c5c9818b0bf104be5c384ec825b2e4c0968b0f019a0b4c0d582ac825b394c7748d310a2a06c40db82af0c96130c1e98b8302c23efc5c286c71b762e4c7f68f75033a040c3ca85cb03822e3477e8675156220b41e88dd10c8a2d1c4a08ef100d608640978ee91ca606c40db8b850d8e34c41578dbb17262e245c181b903822e344168dd10c8a2d1c4a08ef10a2a192c08187951dfa2ac403582190cea130c1e985cb07a203340ce8e2502c23fb409b84b30d2e11246a1812c825f2e3c79e812f1e8a1d340ad89d70d8504b67ba8fbf105a37446dd8e531f9e14742c18f451e8e3cec04d847d075e020c0a083ed07de0d541e489a316d6049c096891e838306c40db819d172a2e2440381b9168a06445c18b850c3222f45c98137096602340eb8b8f079a243443c81bf97260d64449855f02fe1eca0dccb930372033458785eb010206ac55e41b99ca63ba46988515036206dc157864b09860f4c5c181611f7e2e143638dbb17263fb47ba819d02061e542e581b9172604dc2598ae10f76224a0dccb8d1dfa19d455883d1105a37443228b4712823bc403587cb0e6a1d344eb86c2836f2e4c09b84b302fa14ec44d84a706ca145a0c6cb8f1e7a2b9c0c641b38b8e2d3a0d8cb87105a2e4a09bcb93026e2c3c16980cd055a06ae06680810f76240c124896881db03342248b8f17060ebc23e819b08aa25540764137836e06c45c686751dfa394c7748d310a2a06ac0d982af0c96130c1e98767170a1b1c6dd8fed172604dc7df8f75033a2e545c48103100e1e5438b882d15622e3c79e8dd107a2158c322812f168e1d344a0806b1e8a056c4eb86c2836f2e4c0db8b0f05a6033423e81930f760ab422a8249079106de0d88b8d0cea3bf47298ee91a6214540d581b3055e192c26183d30ece2e0c5c28dbb1fda2e4c09b8fbf1eea0674081879515620f440db8d43105a3744322841f12823bc403587cb0e6a1d344eb86c2836f3d447df8449171e3cf40aa85630ee604ec3a689d70d8506ce5c9817d0a76129c1c883650a2d06c65c9835915c21eec13241ab970e20b45c9418d9f9e147427c4189971e23ec3ec4137970604dc0b08b93019a01ea09bcb83170e04dc2fc417987ba15920b7c3b5082505765c983af11ae0d6421384230bb60e4209bc18d02de057208ec9311051046e5c18a4d0c2606ac08e406397062e3c031866f14aa046a08acb83170a186445e8b8f079a018c0bc866f14aa132c09b8711022a2c1c35f88b7044e06220d6c7d514822b820d5c01902a5041e23482bd020d069e0c58768833f2e143e4818b01aa12d43b4860f13e1047e5c28b83115e2e3c031866f14aa126459584cb1212047c2dc408f8bba04fc1e5808f15c6166a0cec3c30b6e2e4c256885483372974526808283232e243408853088d06265c68229108a2b6419b4063971e295443a4045970a1864022806316a1061669883d517060b145a38d591aae268c38783fc823b04745c1417597122e0c33488530db9047630987ef023a26d20b5cb850c3222f45c488670b32181c1798b51160e054c44f881f0d3a091a0b0c36d170900665c18663003105763958b8482b7055433c412f82aa1dca092c78d01120f2203bcb830c3222cc3eb80770dbd04663ed87450ede1e92089c7db0ff9043e5c288b3149a2b3430c82c70355043604688a90005042e5c18b85116622ac0fa810b13122e32085cb85159a2e0c30c804d0e4e144a082c1ef1ba103ee2af838907060cbc194805f04e6240c3d88aac81cb2da435e874681bf0b0c45988fc81872e0c5268b85159a1864282837d0d62) (q (ReplayFast.packedGroup 6 0x2e2403b88af101a2c9c0038b8700562e3409f8061171e0624337877b150a1d044de842d029e1714137406180a6008c5c28b8900c20ebc054847d0b8a2574529851b04f6072449e80f6805701dc0ce8b9517122e0c0158053067a2e22015cb8f00561f6203bc08f00a6008c5c2819d172a01dc5c1408f8d4a000a03bcb8912560cf44ae832d078e1ad417c8b8f127a2c9448981cc80a7014c0118b85004206745ca8b83017e2e34074813f011e027c0018077171d03a65c1819d0042008c5c28053017e2e345c381730ac2032c5c78023170a01dc5c340e38152171446240cb92260374065809e80a7014c5c18b8900462e1435280030332070a029cb8306b22e2423e8023170a00840ce8b950abe038c2af835900a5038e5c78b25122626cc4ae8145064612cc5bb409f972a071c04f40df92ba01843c640db80c2053417089e70a8e015c0d281da817f2e541ac855f017e2ddc5c784b301b503765ca80db964a27ca068c78d093a060429d81350b522ddc11b83db0f26136c31c40cb8966036c2664023970603445c681f5171e0ebc23e8021159a186401180cf140608b40654023970603445c681f5171e0ebc23e8021004622cc08c8acd00fe0332068cb8301a22e3c52a8acd0c32244c4a9819d172a008445983590046046406e80cf11fe29e40f440dd970603445c78a55159a186448989530042008c4598119074607a2068c02101f1032e1d7899d122a093c09240c585be141400285848187198c055842d04e902fe24083590abe014a03fc61908b602ec2604077875e11f42b08053024a12c40b6405382822ddc06280cb13cd00be5c3856105c202a40308a690a3205342e2828d13ce09dc13e802e80472e1c0718561004222d45c68b8303ea2e3c1d780cd08fa02ec041863f08d2066c16b8a1f0316031c12787a10292245412281d500ed00865c9810d00a62e14010800d1706030c0118b8d0006045c0c580de80472e0c0868021001a014c5c28089033a2e54061807f171203745b6802306b202fc1d7879108fe0334243855f065a03440108b83021a06745ca8053170a0034061807f1712037405f847f159a18ec08b831301be05c448140d1902a17ec1c489e701a2037c2f0890301d225e41ec89fa81a32e0c526859902c501fe06680d100460b4c0f3807e81a3008406881ef00050346243810d00a62e1406186bd17061aa4010800d011229340ce8b95019a0d640048b8901ba236411d855f065a2b44341841701a22e0c3548a6f0afe045a068c81501fe03c42f0806902c5030e0f78b868047008c5c94089959a241c31b402381a22e342af819d172a04344e28021001a014c5c28acd17060d6423c82f700be09b402c8b87038a11fc01189e717122d140698599073a02243d88001147e05da044c19d172a00840068053170a2e0c5668023171203745c68481019a0d640868a4d0c32277c3eb89d9113e0c4c0b880c30586037c2f0819502fe03ec48182dd05920f6c1d2839b0aee02244d6823f08d2095c2d0839e81872e145668b830c322e5428980c3151e2a7c405881d08ed008e5c68481019a0d642af8b8505a6123401182ad00d20ca41db8357057626641c489ad07ce0f9409c827f04a907164e28a4d170a2b3430c8b8f017e29e4096873f0eda283c5b94179968a05de40181f718d6196a0b8c3b706ad03460108b9302e22e0c010800d00a62e140868b9303ea2e3c1d78acd0c760c4c2af835906ae07bc5c381170586034c06882a908fe240a0b8c1ef0005058e5c28acd170618641d1883d121e1412096cb8f164a1a7a086c02100a600345c28acd170618640ce8b95019a2e4c0f7810d170e000c5c78ae111c62c9448983c70f76254c0b180df0a261d140f4407b893a138a029c0530042000c5c9807b126205b4068899513d1014e5c9817d00f624c4449405188f22bc2010cb83025a29340bb8b85117a186400c8171171a24ec029802100a2014c5c1812d05a605dc5c288bd0c3205c40108179172612744dc817f10fa2e0c35480cf171a299c49d8a4d08fa02a427e805b01ea1e9c31784b880a30e8c5c9805112ea06dc0bf8b0e80a32e0c5c288bd170e0b4402841b7970a22f443e8b8d14ce24ec23989db095630c448e84b904761cf43194179970e2ad45c9417780a605dc5c9817d0a76129c068807a82e3014c0db41378abe12745c28619149a0d6437881bf114221e2029c19d172a04b40108b831712201c5a2813702e22e1c0c88b9302f207040bf849d170604b4010819d172a2e244038137171a05c45c38b450322014c0bc8b850c3222f40668a671276293415382df0e0e15ec095865e83832e345c28ab9117a299c49d886710fa11cc32f84ab1862247425c823b0e3a060c3194053833a2e540108b89170604b409b8171170e07040dc8b850c3222f40b08b89172a2d144038191171a299c49d89c5149a290438c81ed096607140bf887d08e612ac4ad891b0626014a0e2cb8d14ce24ec52689b905be1c1c239865f0256255a0e0cb89168a201c0c88179872a143438389da82e32e4c0c585f882d72e4c24e855f02d504de0b88b89026e2e0c096819d172a00845c98b45100e12742af816a82e3237c5c9416b972629341ac816a82b734c46e8815a826f13b45c3405197062e1430c8b87031621940d3857b0e8607943764021825a) (ReplayFast.packedGroup 6 0x1acc5268b850c3222cc4db8acd0ede02241d18971022e2e241be80e5171a0a94002890f090e043c1698823002e06d400e80c480472e0c0ce8b95002a00845c38023000e269c5c6849d105d008e5c380e9001a00840ce801500462e0c5ca80610d6629345c2810b0c3222cc26b8acd011225c45c7802f002a00345c28acd170600ac5c3402f971a24ec2bd898d130e028c0b282290e8a0a5401787a90a4204f43f982230dad00ae02e832d0ac20d6440a85971276277a011c6a5170d00560108015005602fc0118027008201245c7804f0a7604d40be8899057223a2027cb83171e19bc0ce8b951656295401088cb171a04fc40688af170a017c30c876f000e013a032c3c7158e28a42b2404f8cf624243a984950e7a0bfc57e816906310126011849d009214ec1d881350b520fc406881c9077101260158b8d017e2e0c0108023004e22bc00a8781170a033424e889908fa0ebc03f85110b52031c045804900da0ee2020cb89009e008c01380411712005401580bf00be28b2027c04f1459017e5c7819d172a26cc5958021170a1e043b7811480832e240cc8040809f008c0138b890b8a06745c18b8500ce052c076404197062e1430c8b89004200540118027115e06745ca80cd11320b4c23e80a9075e066c2f186c912aa1b7a01acb8908fa0b4c0988075009d0056698851501aa0f5432584c3004200ac5c68b83017e04fc33a8efd033a2e540118027101a22bc7df8f751dd23f3c28e849d002a14ec0208f5108fa28b45c4882511960da4066817d0ece00d40118015008205f4066853b093a1b042ae855100f900d65c78f3b14aa2cac337846f0a1a08440508d431fda1b0444d83650106017c5c78b890d5627044ee87610069017e4d2824f0ef61d4c50982f90a120bfc4b7856500be18940d0806501fa14f43b585590276158c08482c5011e242c6ac4083971e19bc5958a55101a02ac0528a13049e242447d86ab0fd901f623e83af08b611a44a683b10a760adc03b8b5916960d9434240418046005429d849d017e00ac5c6819d172a0084013880d170622bc0208b8906762d140dd8191171e05f423986990422211432f8a070ce2025c3dc8b70808328b400ac01508fa00ac5c686751dfa3ba4698851501aa0f5432584c3017e2e143638dd11b7619145a3867706d21d9c5c1819d172a00840118027101a16cc6a1876f0f02127428e8fcf115e3efc7ba80bb002a00ac5c680d5017e2e145c1819d172a00840118027101a16cc3b786190f02127409f88af00ce232c03e80cd128a1aac02080a908fa0ebc041807705c615941ee8127079101065c78a55165619bc48487a7049e00fc0ca804081772e2471281090d36232c7178ab1019a3fb41e88339031a195452a866f06de132c6ab870f121600fc3dd80ba80cf1714054847d172a03344a2813110b201d40438067047e2e3c058840714aa2cac33783c70e11021e2e280cd00ea0b8a00acb830042008c01380bf170a06745ca880d019a00ac5c686751dfa3ba4698851501aa0f5432584c30d8e37446dd8645168e19dc1b487670b66350c30c87810a3a3f3c7df8f7501ee2e0c0108023004e22bc05f8b850ede06745ca880d019a00ac2d9878101c6047c078807d05a62e0c30c849d171a009c457847d0152048c1d7885b0336251432e80bb01ea1e9c2398957106e211428883130256240c00a808707d612da07bcb891c4a042434d8b45037638bc5588191171e3cf47f683d115ce11cc2108f4508fa0ebc0cd806b017619544ab883706de144418981b081e302fc5c2819d172a0084011802701c61e043b7811f019a0b4c05485e3018d038e5c28b83033a2e5401086190f0222bc355866300c6066c36f40d5944e2e0c0ce8b95017e00845c2876f0c32008c0138781093a001c0158b8d101a22bc07186a50d562d1446580d5034e1bcc58385fd0b361ebc3da87b7081a2242071cb850ede18640c587cf0ed21e2a05fcb87144e008407188990046009c05f8021170e001c0ce8b9501e2038c5a28b850046009c3ea8b8f033a2e54010849d170618640158b8d101a22bc44780d5034e068c0cd857a81e32e1401180270faa00bc5c740e3804612740ce8b95004e00845c38007017e2d145c18b850c3200ac5c6880d115e03c435780f7170600845c380f10d4e033c2b0849d10e6038c1408121152a195a07bc88d01aa069c3fb81a30de611cc48a83c5037a2562078c021033a008c01380bf170e001c0dd8b8f093a2e545c18b850c3200ac5c6880d072e062c0cf8769090a06f41f0819a817f1a945c340a197061a9c457866f026a0ae42f3402b804606745ca8021004e00ac2408053008e02764658359170622bc5c287810c321dbc066814108aa15e45c783c7165619bc24c88b50cf622dc1f184cb134a059c3a9872e80a72e1c45a402b97120022011c0bf033a2e5401080530056028404e8023170a000c074c0cd05ae0ae450f40a1971e2c945c18a5512260284003866f09322e1c1e589a4813b2e0c05f8b8f14aa244c0118b8500770cb42af835916ee12bc25886cb0c12014435a80590bf61f4404e803a817f008c23e8053075e10a45c2817d019a0ae4063886f025213fc218408f9b7a34c46e88645170e090c5c28185168e350c08083fc80ef03340a04061963e2b24491402b80a600840ce8b951706))) (q (q (ReplayFast.packedGroup 6 0xf5432588250f2a2ac479e8b8f02aa003c7f68015172a2e345c98b831f7e3d4433a8e2500222e2434d800b07a61d9c237876b0a3a06ac6a1815b12823bc40358fcf007100565ca800f17262e245c7801f00222e0c45e861900122e3452680190051003e5c38a2680130024002820c8013003c0048b92801f003c0088b95002a2e145c48b9300361ca402984810139006e5c18011002a2e54002820f1712003c00e87170966008c5c38b4503222cac37d89b317262e1445e87d50c3219bc52a8a4100360f8c43c81be80472e4c0078011002a2e143ea80cf115100760088015000a003c5c287d517260d644778b87019e099403781950f7601440d681b2802b01ec5c9400f9726003c1068004801f00541ac8b8f000a1284132806f001d006e1ac804a802b00140ff8b95002a2e0c0088005041e2e245a2801b02d6237a00dc4ed170d00565c78011000a083c46f812f067a05d2008cb930ff62e4c011800303de001400680230006004400e89bb164a2e0c5c681f5170a05cc5b4820f041a0824105878d081500465c98b8f003a008c5c6893b005600545c186b3149a0014006801b08fa0ebc21481e3170a000c0c582a30536082c10485610f1a0e444f487ab108e151c0088057034a07840ed84e70849006e015802300060014018820904160a6c2b0878d13d2006c2e140319706008c001801d0316003403086b3171a24ec5268987170a186445984d7159a022448b82d712e2028c2bd81650f520a543a2813d0a4206bc3fa843f10ca0e1c36b402b9726008c0f7800280530224099402397260014104820b06be00c4006801d00562e4c011800503fe2e242af832d0412082c1af8913170629345c28619159a02240fa822112a603fc1ce80290ba612bc2cc8a4e806305f41c8853a804700ac0028209041607fc5f48015171e083c0118b9306be0ebc3c88487065a157c1ce8429006212bc4bc8301012a0f941ec83e7047e171c20e80790156111c145825100e613a2011c01d127600345c980cd000a0824105835f090e2e3c5c18a4d065a157c0118903108e01644bd817b0716264c2c9402b972600d40028b87041608241af802b05360174150854d0ace149c0d289e90a8d00ae5c38567006a0014150820b04120d7c3e88b83003a00ac5c24035972607bc5c3403385460824063401d9726001410582090f1a00cc5c18005003a0a8c104820b0f1a024452e82a1001a0e44288847d00ee0f045c78847122607d41f08b850c3a00ec53e800280672e340198814803b00745c680050412082c1ad8b93102a00ce066805900a1007600e800303de2e4a00ecb83000a0824105835b03f200345c9801d14322e3c48981f500762e1200ecb93053e24ba00ac005003a0054006803317122c5c1064033800a07fa010c20101be0082013c20103a100865c981730f5627a406d8390803b00140ff8b89002a2e0c006801d000608245c9820d05422e3415185610196031c5c7401d83fe2e2410582a104120a8c1068a17171e03742598892802b2e4c00a81ef00050056002800d003a2e0c00a820f041a2fa410581ff17122e545a289c5172608241af81ef004229342af8027041a2e54104820b041e2e4c1af8a4d164a31ac5c786d5147e008c1ce40278cb611dc51f84b311262ddc48181c500472e4c2af84af02e22ddc18987d7170900865ca8b45138a2e4c2ee855f004e293449d8987019a2e4c5ca8b1f163231ac36a8b630042008c0be817f170a23e444486190052175a013c4770966008c5bb889d12062e1431d831302e20712011cb93127612040668a4d1126279c02c897b02f6164c4c9803c804324ec46481570b3a05f448b8b84803b007400a8005041a2e540ff8b89168a082c104800d041e2e0c1ad8b93019a12040eb808d0af22e3c1cc812d164a244c33286e30e96157c259824b0c1a2ddc2cc889d108e293c1f089530a960ca407580fe803b000c0f78b92802b2e1c0f78b92800b2e4c0ce8b95004200140138b83115e008c00a86b316d200744db8b71170a1dfc29d803317062e545b486b3115e2dc44db8b850efa1dec0ac8047171a293449d8a430916269c083877f019a0adc29d84a7093a0e444e383650aba154406b816f1426032403684dd0a9d00ce5c7866f026a0ae42f3401d9706008400a819d172a00140138023019a2e2400e8b83004200540ce8b95000a009c01189a7093a2e341ac8b83115e293446f855f170a18644be8607003204dc3798152803b00245c6801d05a600cc0438b8880672e3c39480b3170900765b48040800b00140118b8300420054359819d172a2da401988af101a2c9c05685d9006a2c5c1e58b7102361df43d6847d075e00740ac8071075a198c262865b14be02ac10384e50f821594415824703d210ac5478048806b2e545b480ad1712171401a8359006d00d65c689a708fa0ebc05480b1008200d2019c0050066000c074404995161c6a020c403018100de2af849d16ed00ce010819d172a010440b801516d200145c1817d06b200dc00a8021033a010458b800502fa00ca01bcb8f0b9e244c32380370cca18f43a54033875e0b041ac80cd00660adc059853505ba2e7c2d8815c808300145c48a2c805f27dc3cb401d972a205c3598b69115e17642018acb02b2198c40240178ed6189a002cb83033a2e540108023002a) (ReplayFast.packedGroup 6 0x2c1a009c0130001008e5ca89c500462c9c45e8749101e087c0ff80c300e1008e0bc8b94804300045c780131725006e1e3801a803f2e4c1b0401d823a2e2200dc9c50605001e0038b92802f00045c18951079900461a7854316ee0e4425884af0d6a2d32003c0170022001c000801d00020d3c0668b9508fa006c00083468037006c29187bb072214e200ecb890b8a0d3c29c849d0c520e4437889030f76085c5a784ef01c1006e0008861170a0d3c5c180cd08ae0c2c23e89b70036003429c849d0c522a941c886f112062b0c3dd80a509b6136420a401b800221841a780cd0616006c0f7800280372c945c28001170619bc40388bd0e9221ac4288acf0c6614e40e7401780260002008c0111725002e000800b000500465c7800100250026182832d0abe1e3c53f4007972a00045c38009000e2da45c98561069e006c0c781870dea0be419584af05fa117c1b886f0800f00045c38009000e10fc008800d172a205c5c9834f002d006e5c9834f0ac20e44330843b095e1bd4365835106ee024200bcb95164a062c22e840a802b2da45108b9280232e3c00080131725002e5c9818b0cc20262004cb8703de2e4a002cb930ac2062c24e843a8003001400b820517262e540008015001600440028b8300361e040048b8f038629544c78235045e008a004c0010036002c008878100122e345c18015172a269c0cc801680372e1c2b08b830002005c0088005093a120c5c2874300360d8c1b285f480371bc42cc802c8003005c0028205172600545c18011001622bc0048b8d000a2e54000813f00362e4c5c1800b00122e3400a8b95134e005c002820103a1006e5c781c300c629543378b2b0d56263c484849d0ef6047c09a853b046a1322000cb83002a002c5ca8011115e2e1c0008b8f00c626cc35583cd144e241400e8b8480032e0c0108b850c322e4c5c3856100122e340058011115e001424e800106ba007c19886ab0cc601bc0c786df07b6006a000cb93000a005c24e8b870ac20004303836506c617d2000cb93004212745c385611706002c00886f3170a18645c98017115e00245c68005046a08cc10182010f1a0cc439d87ff031e0a341ed800106121b6c48a80b507e500865c38005002e00845c9401f86ba0c6c3ff85110de500763d4811e802f005c002820c803729740a14017971200545c18011001600141078b9500362e4c00b401b971e070c52a866f0e2e12640e38b2b1726263c2598909032e060c0168235045e132200bcb83172a00245c680150016269c0028032802b0014106800b0022001c5c38015170a1dbc5c186190f0200245c6813f115e00141078b95002e006c5c78a550cde2cac33d89090e7a11f4054863310d61c7c56780650509006e00b8b93000a12740138017001600440038b87002a2e143b78b83115e00245c68005149a1acc49d805b01460a8457f40178022002c0038b87002a2e140048b8d172a2e4c5c1876f0c321e0409f88af000a2e2446580170022002c0038b83172a00545c28b87171226dc0028b930065005e5c78a550cde2cac33d89a505421d4c24e8025007d0056002820900162e4c00282a104161e341c8853a801f2e545b485d880170014106800503fe00245c686751dfa394c774801117121a6c69885151c4a002c1e98767000a005c00e8b95001e3fb45c98b830d2e3f3c00a8011171200141078017001e1c5c25982090416284a00acb851b76058415787d50d8e3efc3258825019e14743ca8ab107a2006c5c18011170a1f540678161000a083c5c48b45032200245c6850b03722ae400a401b9eea006c4a08ef100d608642c18f4508fa020479d807706ca211a00bc00503fe00245c686751dfa394c7748d310a2a007401482af0c96130c1e98767104a1e5455883d100222e145c181611f7e1b1c6dd8fed17263f3c28e801f1706004400e802902c214747e78009171a19d477e8e531dd234c428a82af0c96130c1e98767104a1e5455883d11c4a2e240078b850892350c7df86c7117a18646dd8fed17263d4452a8b95000a083c0dc893b157201341348155045201140d38dd10c8a107c4a08ef100d6086400b81031e8e2b6c04d8b43167e0ac200fcf750036007a014c005041608245c9817d0f1a0e4429d40238a761274264401d803a2e4a00fc9410d2500760f78b86802b12745c48b8d1276005438387030a0e00740db880b0f7e1ef4088401d82fa14ec0ab81a90a9d00565c68a671276197c239850d13be06dc0bf812a801f2e4c0028fcf002a147424e81ff001d00565c981ef170d003e0048f3d1ca634c428a80151b76090c3258b93170a1b1c00d86770f2a158c5c1801102c23efc7f68b8d0cea3bf477484c307a61d9c23788bd0c32003c5c78b95000a083c5c48941168a01ac0c88f4508423dd4526893b14ce070455c801902fe1db4405891d0956264423985710e0e04ac3de8214802b2e4c0be853b094e0e441b28516801f2e3c0078b85172605f429d83b107220d9428b400f800a07fc5c781551ea23cf47298009171a19d477e80111dd234c428a8b891c4a1a6c00583d30ece11bc3b5800f1b76090c32588250f2a2ac400a86c71726006c4a08ef100d63fb45c1801102c23efc28e8fcf0071006e1218b47020a191200acb8703de2e4a007cb8f1726007c77480091dfa394c6988515114a)) (q (ReplayFast.packedGroup 5 0x1c5c78b25136624440088b45013e03740e3800b0d5e182c3bb84b30c2222742da88b1088a091c54780b68023000c21f8b86800700145ca8009000200540078b83000e00140068b95171e2c944d98013001e2e54002800916d200045c9834f0b02000c2af801080272e3c5c28b2911661dbc08980f280132e54007800d00122e3c5928007000a26cc3f58013087e2e1a009c009001e2e540068b8f164a001c00289b300262e0c5c2876f122222cc0a34013801e2e540068009171e2c9400389b300262e4c0008017171a150c25983148027175435b820f002600240078b95001a2e3c0038005104620845c18a490d662e3c4d9812d02a600ba00bc00f00022e4c1a78017096614a42a183150005005e0078b95001a00245c78b25000e00144d98b830baa1adc10788211046039c009c00700122e3c0078b95001a2c9400289b30fd600045c98b890026000c2af801080272e4c1a7814d05c2010c1c689ae80132e4c004800f0006004c21f400980262e2400480008027003c0068005000e2e540008b13019a006a007c005172a001c0008b93069e00645c78013093a1b3c00b8001001e2e4c24e834f030217bc05e401380022e1c009401980022e4c007834f1341003e5ca800516d2001c5c9800117061acc1a7880d093a27143fc8811170e2e144db86cf0f8a0b7c0078539154a173437882a105de2b0a007c6b3172a20345b48b850f8a0b7c4db8b89001e1d240118acd11d9004e5c9849d0b55002e5ca89cb15060c8a002c01f000a2e4c00180010316158421d84af001500160108b95000e0004002801917260d3c29c849d15ee004c00b4019800a03345c18021170a22f400f8b8d003a001c0008b8f17260d3c29c849d0c320e4457b819503260f7c51a8a41157200640af81b6800b00040028b8680430544000401f80020d1a00ec007172a00844d98001003e0034592802500062e4c1a786eb0ff21e0c049801c804b00845ca801f001a2c9400389b300022e0c1a28b9310c2157c5c280d3004a2e1c0668481160a009c0668001068a2e0c5c98481160a2e1c2af80d310c22e145ca800d164a001c4d986fb0f06083c40e84b307fe106418a8acd0496182c299853f00aa293c488851f088a21e430f88f505b60b0c2f08139151e0b7c16482dd0eae16ec3988a150f361b3412d8253015e0a0c05c897709e62e7c4fe80d904c5009e5c481ff05a6029c03485e100aa23d4488851f048e280431584af010900965c98345172a26cc417818b0dd624c43c180930d15007e0038b95004200045c98861003e0d3c29c849d170e2bdc009801797062e1445e8b2b1366295443e80ef002e) (ReplayFast.packedGroup 1 0x22fc002800900022e5400a8b83000a00045ca8b93069e000c5c38581170a22cc2b0800f001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440000020000000000000000000040000a0088000000820000090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440000020000000000000000000040000a0088000000820000090000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440000020000000000000000000040000a0088000000820000090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 53, 59, 87, 91, 101, 103, 122, 205, 230, 234] 0x440000020000000000000000000040000a0088000000820000090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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
