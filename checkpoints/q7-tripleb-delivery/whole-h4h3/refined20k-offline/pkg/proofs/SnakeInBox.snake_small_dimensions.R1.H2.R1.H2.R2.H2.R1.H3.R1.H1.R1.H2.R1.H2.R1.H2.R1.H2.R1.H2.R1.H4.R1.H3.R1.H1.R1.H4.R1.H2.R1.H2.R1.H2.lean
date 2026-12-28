import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232463889)) (.fork (leaf 0xe619c32863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x640a813024043084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021c436851) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11e88c)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xd219c32829) (leaf 0x134838))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f44087d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12689c)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee35c69857)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xde19c17827)) (.fork (leaf 0x1762744d88b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1d439865) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd159b244)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b43584d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb155b2b4)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc39833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x120890)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1d61bc3686b) (leaf 0x114621440))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1722dc5a8b3)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x12622c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe3dc024e)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xde19c27847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee1cc2b837) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd85a9248)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda13425845) (leaf 0xb956b236)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf05d9256)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619431843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61d439863) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1d21a433849) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c4e89b)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x146685508))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe0dba24c)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1ce1a433863) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b62ec4d893) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21dc39837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd4da2246)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1b42682d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb5563234)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xecdd2254)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa34c62855)) (.fork (leaf 0xea1b434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1101e9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be36c6b8d3)) (leaf 0x1141a1))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe65c5388)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b634c6589b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x20238440861)) (.fork (leaf 0x17e2844f88f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4778b1)) (.fork (leaf 0x1021e43a869) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdbdb035e)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1bc2782f) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x11d80a)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x6604c)) (.fork (leaf 0x16224446889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf45e1258)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(bitC h 15 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c6588b)) (.fork (leaf 0xe61ac32863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2744a893) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d239c53867)) (.fork (leaf 0xf61d439863) (leaf 0x12c651278))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc3d802fe)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d21c434867) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61ac2d83b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdfdb824c)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xde1ac1782b)) (.fork (leaf 0x17627c4d893) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21d432855) (leaf 0x140850))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd2d9e33a)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d639c71863)) (.fork (leaf 0xe21b43282d) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15a2744688b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xeadce252)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219431845) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x10d197) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c54869)) (.fork (leaf 0xe618c29833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcb58f240)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1d61bc35863) (leaf 0x115623444))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3946a8c5)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3945a875)) (.fork (leaf 0x18624c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x128820)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1ce1dc33827) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb215c2a853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12581a)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da39462865)) (.fork (leaf 0xfe1bc3382f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbc5712e0)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x4e01c)) (.fork (leaf 0x12223c46889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf25dd256)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635469893)) (.fork (leaf 0xd619c31823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xba1340e80d)) (.fork (leaf 0x10e195) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61dc39853) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21a432829) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394568a5)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043f879) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0xee1bc33863) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xba15426845)) (.fork (leaf 0x1ba2744a88d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd65a5348)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xe21bc3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11b806)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2444788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ca1a432825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x14227c1081f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xcf597242)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d6394718c3)) (.fork (leaf 0xe21b43584d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc728e3)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13623445883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe75c738c)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10de14266))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2844f81f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xdcdb2362)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021c43786d) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc05792f0)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x79072)) (.fork (leaf 0x340580a012223846010) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12d82a)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d232462889)) (.fork (leaf 0xce19431823) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1d439863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc357f23c)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a433849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc3583b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be35c63897)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x131832))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xea1cc32855) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd1d9c336)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1da1b43584d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13a2444688b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe9dcc252)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b635c69893)) (.fork (leaf 0xe61ac31823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec39863) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xca58d240)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1141df)) (.fork (leaf 0xf61b43584b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2ec5b8b3)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18622c41803) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe45c124e)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xa213c2684b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1161ed)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd95ab248)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239462865)) (.fork (leaf 0xde1ac2782f) (leaf 0x13a844))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xba56d236)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7)) (.fork (leaf 0x11018f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf15db256)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xe61ac33863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a815) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61d439833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1d21c434865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be36c4f89b)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12789e)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ce1dc34867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744d895) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd5da4246)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da39471865)) (.fork (leaf 0xe21bc3584f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb6565234)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc778bf)) (.fork (leaf 0x10f18d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xeddd4254)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba35462855)) (.fork (leaf 0xd219422825) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13e2744d88b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xce595242)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d239c728e3)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1922a444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe6dc638a)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1ac32863)) (.fork (leaf 0x14227c4781f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xdc5b1360)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbf57723a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x72064)) (.fork (leaf 0x16228448889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf55e3258)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 19 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd619431823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x18620c21803)) (.fork (leaf 0x16a2744c895) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21a433829) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2dc4f897)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe05b924c)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1622b41882d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ea1d432855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x123896)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e639c718a3)) (.fork (leaf 0xda1942682d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb4561234)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x110a1f)) (.fork (leaf 0x15a2744680d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12a824)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b2354698c5)) (.fork (leaf 0xea1b432863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722644a889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239454869)) (.fork (leaf 0x1e61cc29833) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x121812)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ba36c6a8d3)) (leaf 0x340380600a113c26048020))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13224444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe5dc4250)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be36c698cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x133836))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1be2844f897) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x114a27)) (.fork (leaf 0x106a0b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1de1bc3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbd5732e4)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x5702e)) (.fork (leaf 0x16224447889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12c8a8)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e6354698c3)) (.fork (leaf 0xe619c31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xda1341680d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239c728c9)) (.fork (leaf 0xee1cc31833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc8589310)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1d21a432849) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee39c5b8a7)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2022043f841) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe35bf24e)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646a859)) (.fork (leaf 0xee19c31827) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea1942a845)) (.fork (leaf 0x1ba2744681d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3ac5686d)) (.fork (leaf 0xee1cc33857) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea15422815) (leaf 0x124898)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3a4728a5)) (.fork (leaf 0xe21bc2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb8569236)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023f460881)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12b826)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ca1d432825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x1762744d893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf21d439865) (leaf 0x13766727e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x122894)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d639471863)) (.fork (leaf 0xda1ac3284d) (leaf 0x1378be))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738e3)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13623c45883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe7dc838e)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21a433865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c440871)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdd5b3364)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021c437851) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc157b2f4)) (leaf 0x3542e8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x610a212422843084)) (.fork (leaf 0x16626c49883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b232462889)) (.fork (leaf 0xce19431843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2644a893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de3a473867)) (.fork (leaf 0xf61dc3a873) (leaf 0x13c848))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc2d7e23c)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21a433865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xdedb624c)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x620bc1682b)) (.fork (leaf 0x1b62744d88b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d632c5586b)) (.fork (leaf 0xfa1d439855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd1d9c244)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e63ac738e3)) (.fork (leaf 0xda1ac2682d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe95cb252)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe61ac31843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xba1540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc31853) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc9d8c240)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10d1df)) (.fork (leaf 0x1d61b435863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14622c41803) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe3dc037e)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ce19c31827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x10e1ed)) (.fork (leaf 0xfe1dc33857) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd8daa248)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3a472865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xb9d6c236)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x85)) (.fork (leaf 0x10d18f) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf0dda256)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xe619431823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xea1cc29833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xc658523e)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1d21a433829) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ba36c4e89b)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x144858))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe0dba372)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ce1bc34867) (leaf 0x107607262))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21dc33857) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd55a3246)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1da1b42682d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb5d64234)) (leaf 0x348390560a814a28842024))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x10e18d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xed5d3254)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 1 5 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1a432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13e2744d893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcdd94242)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc6b8d3)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19226444809) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe6dc6250)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b634c6585b)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd219c32863)) (.fork (leaf 0x1be2844f88f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c4768e9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdc5b124a)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1de1bc2782f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11d88a)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x6704e)) (.fork (leaf 0x1a224446889) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf4de2258)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d636c6584b)) (.fork (leaf 0xd619431843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61d439853) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc4581300)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227c4e899) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021f42e83d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdfdb836e)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1b627c4d893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfa1d432855) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x123816)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1b43284d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11a804)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x10ea1b)) (.fork (leaf 0x15a2744888d) (leaf 0x148860))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xeb5cf252)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e636c69893)) (.fork (leaf 0xd219431825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xee15c1b817)) (.fork (leaf 0x1422644b889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239464869)) (.fork (leaf 0x1e61cc31833) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023846f8a1)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13683c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b8c7)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x18628c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ce19c23827) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12589a)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da39452865)) (.fork (leaf 0xde19c2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbcd722e2)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5602c)) (.fork (leaf 0x14224447889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12c828)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635469853)) (.fork (leaf 0x1c61ac33863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4c897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc7d8830e)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21e434865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3945a8a5)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2022043f861) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235464859)) (.fork (leaf 0x1ce1bc33863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xda19426845)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x124818)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0xe21bc3382f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb7d68236)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xeedd63aa)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ca1d436865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xda19416825)) (.fork (leaf 0x13e2744d81b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x122814)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1b435865) (leaf 0x13783e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac738e3)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15623445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe7dc8250)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21a433865) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2844f81f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xdd5b324a)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021c437869) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc0d7a2f2)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2102202402803004)) (.fork (leaf 0x1a625449883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12d8aa)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d636c658c3)) (.fork (leaf 0x1c619c32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x11620c05803)) (.fork (leaf 0x16a2744a893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc357f2fc)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a433829) (leaf 0x110619268))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1be27c4781f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdf5b736c)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be35c63857)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1b62744d81b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ea1d439855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd259d338)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21b43284d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023e4748b9)) (.fork (leaf 0x15a2444688b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xea5cd252)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xea1a432863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xbe15c0f817)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcad8e240)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x116a2b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe45c1380)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda1ac2684b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee19c2b837) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd9dac248)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3b472865)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xbbd702de)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x87)) (.fork (leaf 0x11318f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf1ddc256)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd619c31843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61dc39863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc758723e)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21a432849) (leaf 0x1358ba))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x17a2d4568a5)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2022043f87d) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe25bd24e)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ce1a433827) (leaf 0x132834))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x20230440841)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd5da4346)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ca38c52865)) (.fork (leaf 0xe21bc3582f) (leaf 0x139842))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb6d66234)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x11518d) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xee5d5254)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ca1a432845) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1422741081d)) (.fork (leaf 0x17627c4e89b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3ac658ab)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xced96242)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21b435865) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3ac728e3)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x11e23445883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe75c7250)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xdcdb224a)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x10616f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbfd782ee)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x73066)) (.fork (leaf 0x1a22c448889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf5de4258)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1c61ac32863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12222408809)) (.fork (leaf 0x1aa2744c895) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xea1cc31833) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11f80e)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d21e434867) (leaf 0x11161b268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee35c5b897)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x146685286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe05b9370)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xd219c31827) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21dc39857) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd45a1246)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1da1b43284d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb4d62234)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12a8a4)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1ca19431825) (leaf 0x130830))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722844c889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x121892)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d61ec35863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a8d3)) (leaf 0x10e1a1))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe65c5250)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be36c6985b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1b23542c855)) (.fork (leaf 0x14227c4b81f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021e43b869) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xdbdb024a)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1de1bc3382f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbdd742e6)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x5a034)) (.fork (leaf 0x14224446889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf3de0258)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635469893)) (.fork (leaf 0xe619c31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e27c4b893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61dc39863) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x120810)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21a432829) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac568ab)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2022043c871) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe35bf37c)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b23544c859)) (.fork (leaf 0xce18c23827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbe15c27847)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3945686d)) (.fork (leaf 0xee1cc33837) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd7da8248)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da3a472865)) (.fork (leaf 0xde1ac3384f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb8d6a236)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c460881)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12b8a6)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ca19422825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b62744d893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d638c658ab)) (.fork (leaf 0xf21d439855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd0d9a244)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb0d5a2b2)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15623c45883) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x129822)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xd219c32849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e440879)) (.fork (leaf 0x1be27c4b88f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12681c)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021c436869) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11e80c)) (leaf 0x10d1ab))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2402803004003004)) (.fork (leaf 0x1a626c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf7de825a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ce33489e88be30b3c22845ef824e04a422d45ed86a20d3c22845478a8e1d5a1a2c345068211422f5c9e907b201fc07645e993d20f6404180ec8bc30d241a3845087f30fac1fc85df901a21fa2eec327065a116a02dc46100f201f422d805b00ca048a2e8ce7b1d15147e28f8ce28b9f147c67045cb8a3e337a2e0c51f19b916fe28f8cda890f121c5fb45bd890e2fd22ddc48717e516e62438bf08b6f121c5f744b989722fa22dac4b917cd16ce25c8be48b6312e45f145af89722f82260c4c1179516b62608bc88b5713045e345a989822f122d3c4c1178516960058bba8b4713f45b245a189fa2d8a2cfc4fd16c1167627e8b5e8b37136c5a144f589ea2cca2ccc4f5166113de27b8b2489ff13dc59144c5962a13fc2628b068b2f13fc581459393c61fca2c8c9e30da5163e4f186168b17279c2f0457193ce177a2b7c9e70bb915b64f185ce8ab70254296c3ef0231137e4f984df0a570aac18c40ff81fe1142294c4610c162064300452199ea33dc156c2ad13e5147e66b800119b114765e686cf179d14560e789ec8a1f046402b811e8a1327b4282c05113e5140e03f807889f3233c468845889db27ac38b82f30b9a00f44f4406193e20bd403082fc89d32cec59e84d58c2a27ba260cbbf08c62f0225ccbdd17be05d64f681750dbe27da258cbcd147a2f3a249cbf917f606844f6448797d6121c5f6410d97562ea45bf8a37170103f607e8b948017002c5d28b950566002c27d84fd174a04345aa8b6516ee002c27e84db174a04345d38b8d171e2dfc5c08b7316c6140c5a942b396d228d45b5410d972a2d2c5148b4c8017141408684fd16ce13ec5ac84f9169213d459c82b3096212e426084d50926002c7448e871591002e0058ad68927124c57244d589d22bba260c4d515f912e62608b0c896312c458e42b389da2caa086c4fd09f6136c27a84f716f62df45b48b6b16ca2d545ab8b4b168a2ccc592810d098a12e45828b0716022bd41598af2821b2c540868b0e8a0b13f427d84db17222e4c5bf8b810a022ddc5b28b570a072d0c59d8a25167914065c08b7f16d228c45b544ff89fe2bc422f8af289ff12e457a44fd96b611e45ae44fb89b613e45a344db89f613f426d84c509722c5c58c8b11160a2c1c5808af505622bca27ec4f7164d13ee27a8b3489f313e427b84ed165113e627a8b3689ef2c7c0018b2089eb2cb42308b2e89db12c426d8b1a896313042588b0a898313542608afa89ab13a426a8aec89d313a42768e871d0a2b1a276c00b15a913a62498ae289b712c42628b08896313042588af8898313542608aea89ab135426d8e851d062b1226dc00b15a513562498ae0898b12c425c8af6896313042588ae8898313042628e831d022b0a262c00b15a113062498ade897312c457384b9098239fc73e8abe8983002c56644b989262b6a258c4b109723a0473f8ac08973002c56744b195ba124e4f28ad880172784565400980122a0c005449180122a04005448f801229fc005448d801229f40054489801229c400540078012295c0054005800a28540034487800a284c0034479800a28440034003800a283c00340018002283400144638002282c001446180022824001445f8002281c001445d93ce278c500445b93ca27844ff445993c6279c4fe445193c227944fd444f8016277c004443f8016276c004443793ae002a20dc9d5001510664e9800a882b273c005440f9386002a1fdc97300150f764b8800a87a722ac00543bd9152002a1d7c805000d0e96400800687431f9c00143738fca000a1afc7dd00150d6e3ed800a86b31b8c00343578d76000a1a9c6b900050cd635b800286671ad400143318d66000a176c62f000d0bae316800685c317fc00142c18bfa000a15fc5ef000d0af62f58006857717a400342b98b82000a15bc5bf00050ad62dd8002856716e400142b18b6e000a157c0070b66001214dc0070b5a0012143c0030b560002142c0030b520002140c0030b4e000213fc0030b4a000213ec0030b46000213dc0030b42000213cc0090b3a002a13bc0090b36002a13ac0090b32002a138c0090b2e002a137c593001109a62c88008844b163c004420f8b1600220e6c5710011072e2b78008839313f400441c389f600220d9c3fb00110616160800483070afc0024181857a00120bfc2b9000905f615b800482f70ad40024179856200120bbc281000105b613f800082ab09f4000415384f600020a8c2770001053e1378008829b0614002414b830600120a4c1810009045e0bf8004822305f4002410582f6001207fc153000103960a8800081c3053c00040d382960002054c1490001029e0548004814b029c00240a3814a0012050c0a30009027e0508004813b027c002409b813a001204cc09b000901de04c800480eb01dc000407380e60002038c071000101be037800080db01b4000406b80d60002033c06700090196032800480c7018c002406180c2001202fc05f0009017602e800480b7016c002405980b2001202bc0570009015602a8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1c544f5470f8e1e27aa49dc49113a10c8e19189f286330c644f94931930e27e2497c00913b123f64c089f88c031d5c4f745ab931227e22cfc98513f116564c189f88a6314c44fc44f788c21802245c0090b291216242848b140500f601e89f0856716ac1598bb317562ea42cf82b3176604345d48bab176a1a4c5ca8b99170a13dc5b480cb16d5167e09789e8856723f42cf8b95056624c447e892f09ee2e1c5b6859d10b613a42cc84ff1152165c57f8a1b160124c647e89e917022e1449784f685672dfc5c282b309ed24be5b480b516d506e60dc89ea85b30b6416f8450925b27e44db8743105d24ae06380c308a1245e4f487b30c2617da488c9ed033605bc28a490993da05a40ee81d8920f1034228431d93e60c6418e829d120b019422d48a991522c4a2cfc59f17391aee35d8e4e92071aec72648fd8b3e2e7a274c4e9167d216e42d8b4e91ef259c4a648f593e200e403382f691e727bc3c8875a89b3139c26c8a0291e338a44b58e2a91df35241978d4a91db32043ca8c8290b3364c42c8d9487eb09b41fa86890235143e287845a91c327c417a817d05ed237665e826d197523666478c8114aa320a17cc2f913e123361558476919727c417e8a1905f122f606980a90a2922e614a8362916b0cdc1e3836a83af075c4f648b184da27b427580510a2922ae0b889ec90af264c4c78a0490ab266c14a8442900b215c42a8a048cab0a542a284428ba713940c684b48b871bc437b84588b4b272c2e9426d84da27b22d0c24d0479166e103820508a10c7e18f89f28a031be437d845889fb102425e844288e311c44fb44fb89d6201226dc45f0b8513064f7875f15361d6a25cc6c50ead12c636d878f0f05121e40c881508b103f608e8a27024503de1cd83971405034643e8aad10f1002e25888ab090e12e427a8bdb098216842cd800b09b613ec27e8bbb17522ef45b4850101ee2dac5b48bab17522cec59e80d10caa27a207bcb4316ae03f45b48ba901ee2d2a07ecb6516a62d8c5bc8b8d01fa2e822cdc59b16e616940868b888b43169408685a1171a2e8c0058bbc9157124c60244b19832305c4558c0709623022455c4f517ae16d42de85ad8926300a27ac5ad1156167c5d184f50b422e3a455cbb90b3e2e745ca8bb7175628e45d4459f89ea2e2c5c4850109ef13145b744f5898a166c5ba44c58b3e22ac45884f509ee22a426248b189d22d02455c85b16a122a64f989ed1622014c587489f9992001c66548939a060014682486f9a22202c689486d9b7e0fc46e048659c3e133c71048639cd6124473645a39ce6002473a45a18b362de42d1885b09f62d522cdc5a110c613a42cd486390b62d4a274cb3b167a13a404189e890c305ac0ee81d690bf27b40f080450c1d1ac64fc86b110bb19a44c0485b9696025c5a6484d97522eac35386a108b9074e2e48660839f27b40e7811103a5212e23c845a908727e44cb8731130d210615182d9050520de00082cd05160a0a41ac75d13dd125670184951c0918d631a85c90b851d563aa89ee89a727c426980609063023422d482f93f2260455789868a6b14d44fc482d93f226d44618980904f142429689f2900b0aac2364803917222ec22c47118e2227aa400c68d08b91fe64f882fd00c2112c22181830296116a333c66713d11fd625f840b08851fce23f848108b51fb605b80bb08a11f9e212842308a11f964f983f106451f8e2ee82f68d4b07944f646a392ba0a5417a469f8d461a94502469d923e246c48c891d08ba1a7434f8a048fc3380c4908e048fbb216c42f845c880f1f7420389448fbb251446489f6899f133c4f847db82be11223ebc2610312185a289c5130a1608ea3e7c9f7054211fc3e1c477148211c2369c33b0da51ee635486ab14091c9638f872514091ba64f689f30dd213943648319039e05e4088845a8cd320ac33447b58c7e20ac43d47af947e0752016c02d13e11e6e46388c508b11e5e18e89f28ef730d462546e188021b82359c9ad0d651d8624d8a028e8b27b40ec8a410c1d1ca613081228d871b0c35e47279c66123471a469984ba1a62390c4090a711c766c9839f1b291c5e7018e05124e24a422e4713867614d2386cd6d1afd1c166e584891b991b9e72a86e68ddb098408e46eb94d614da374c9f309ca0c7235cc6b91cbd1b9e35c8e5c8dcb246c48c8a0487e30fc44f946e3936226ac50246e18a8a14e21d0c91113ed0cd61d083348dbf26c43eb89d88daf1bd44a646338c661802369c5450a651b46322887e8d970d9c52e83688d9327b4272860e8d8f380c2418e048d7739242a68e4a8d7339642478e5a8d6f1d2c3a484588d6b17ec4c046b393662812358c7470e8a116232fc65f13d11a6e37a894c8d3307fc11d41d983b227b2343c2ed06b2117232fc6611522197a19ac33508b111262238a5d089119fe41587470c7e1802239c47314c611d2334c82908b119764f9832114c20c72190c32113e515ce24785728cb7098412246598a6627e232bc2cb058a11422f8c2d50be118ee231873b0d821af2317c17308d918b64cc89828c57057c30a461d88c61b0437886bc8c2f0914529823e8c2b0e741cc845a8c1f074c4f6460593f2263c4d585fc8c071e5c38f87de8bff26644cd83628bfb261c4fc45fb9196233422c45f9880214ea2fbc66513d117d644a88991409) (ReplayFast.packedGroup 6 0x102c4834a39936e27da51bc28905051b8637089f8946b27ac51286151463057c0df4a2993e200cc5074a27851a0a0a512c1dd03c2185250dc16f0911286620f841d08a128560db8a430371284e0ee81e108b5284606483e90781283e4f88295099a0bd24e6c4130a8a14ea3e1c7c313ed272e4f5803903c206f2460c0310346252a324c64909ed22fe45f88c108b126ee404887893630f6c4f849ab8e3a36724d4c9f708fa154c23b49a193d203d451180ee9337020407849959bce37da2e0cddb1b6e17024c8cd971b4926362d88d88931335cc6c2496d9a9e3592290c5211a71258e6928d38913f349469f486f913e21ba46ecc87193522a66438ca0914f317463848a198ba31da2dbc5b71895124e2498c26912730346134865892630822dfcc0d184116c62d889ab1ae916c62cc89a91acd16662cc88dd1aa1166629088931a75148629085990b6216fc67645218a42349a2ccc8650b322684659486590ca266c64e486590ca2654644486590ca2644639486590ca263462f48658b6e262462645b78b5e16dc61b45af892616bc611450388c2004c2f085028927169c2498c0e8057003c006845f009a195c01547bb87e2228203cc461016e01fc0fe80788c071eec00386028baf229c2eb45e792da179a2f2c9cd0bc91fde4e587f68dab272c36a46af93961aba30cc9cb0c31218e4e58962898b13144dd44ff898a2e6427f88651761169e26285a710c62e6a35dc8a90d751c9e39389b0941b22a44d84a0b9c023842504cdff1c21281e7008e0e940337fc70749ff9bc237c24fecde11bdd27ee6d785ce93eb36446d049e59b1e36824f1cd911b3d27866c78d9e93bf35b46c049dd9ade35fa4edcd451ab527666a38d5a93af351c6ae49d58b7634c228fcca70a3d274e654851e93a331fc64949cf98fa324a4e4cc7f1929271e6298c68938b3154635400b8016310a4e1c00b188126ee5cc85a6898b26ec2628b7093772db45c345a39cc6168a2dece610b4516d67318e668b5b398473342b3856630aa2cbc2b31851002e159800b185913d62cb8c10856726ec2d685bd0b6a0acc27a8bd89377165c60a49b38b2e304a2d1ce650b451ae672b86b88d77391c35d49b19c8a1aea481ce43120526b672089028e4f387439348a99c361c9a436ce171151216e70a885a8b9f36f42e745cb9b76172a382cdb90e0a21b46e247058e0a37424d5cd631353353446ecd371127148469145bb99e616ea2dcccf10b7116ce67785b290df33ac2d845218b7e21bc4498ce90a4233e2449c8931a0d21be4378d148a3f32e428f45a9996e16a22ceccb50b39227e65885988b7f26842df889f195e237465f489f913e33324d0cc99133732144cacc6f1323316c4c6cc49131330cc2dbcc1f0b5f124c60545a7975e13fa249c865092616dc2d78bd1175a169a249c49317f921965cb886396da2e0a274cb0109d1174657f84e88b4717442d188631ce1168e2d18e788ba3174443288631cdd21962d18e768e4f1c9c71888651c4d1c9e3938e3a915322a471788651c4922a63938e3890b7216c71688651c45216e3938e368b9f173c4368dc88b9f1c146ea45cb8b9621b46e345cb8e0a374a2e0c5c110da370a2e0c7051b9d16ee2dd85c10a4234022e0c8931a1d16ee4378d1c8b7316e42dd852119fd16ee4498d0c8b7321bc68d45b38b6616e42908cfc8b73224c68545b390de34622d8c5b10b66148467d45b3912634222d8c86f1a2d147e28f85b111ba331a2d8c89f19a916a62e785a911ba33122d4c89f19a516762e5859d11ba330a2cec89f19a116662e0859911ba33022ccc89f199d165e2cb85bb05662f542d945978926300227fc4ff0b7216c42d48bd289ff124c5ff44e98b3a216c274859909fe165c45445cd8b9a00f44f4466591821b1439d86bc85ef01744f8812900ca04ec4f482f7111e1992466c99713360a54225485593ee15744664841800221020abc463080a05740ab4721932e2152369c9f90a8a1c8229cc9f9067615143698a530a71246e36989f88c6b117c31a46c388c61b0a3edc461012601e234fc4810fb51a7648c891b0d3e1a724c3c46100fe0cf403c46df88c606640b881568c671184319467f88c219fa004c0090dbd26161c78a630721260e32887370a51048e0318059024526060508077071925d604c80a5071925ce1c98a270719198e4f48663151217ca4b8c87b152a220a3afc23d148e09023aec9ef0ebe2a2c3ae417d82fa060c223453393f214e45298532815711e405545378a6e27e2297c52f13f125be29c89f888db11b44fb475b8eb627ba3acc75913dd25ae3af89ee8fbf001c3ef47e980021fa2246c48d12e9243648689f6922b24544fb490f921e27da489c48f1391242e48589f68b1b244c4fb449189221632078c0f113d1198633089e892bf198c4f4463188f218c2141c0010505189e04b89e70c4d1226231815687fb12241fe495d88c201e2075c0eb13d103d607a89e881db03b44f440ef81de27a2079c0f313d10bd617a89f09297117c01541d583aa27b2179c2f313e10b0e00282c288df11bc4fb447788ee27da23ac47513ed07460e889ec838307044f541bb837627aa034c00300d106de0db89ea837b06f44f541bf837e27aa35ec4630d7909ce003827286370c6c4f942fd85fa27c217dc2fb13e124f617b89f08e2b))) (q (ReplayFast.packedGroup 6 0x2dce329865108b12dc61498a22945b0464516811a96df26e44c54b6d855a25ca1c6c38f14be0e3214bc29713e1288e1b58a2306c92d9e149845a96cb0a541ec836a96c70fbc4f94b61812a0e3a374c9ed0dd227cc4f6804909ca1e5c03386c8947f1ecc30986608107020c51f4b5b93d6130c5ad4b5f8e7226644c54b5d8e8626dc4c543a780060e9c22d4b5b807606e23f1c9f105921f8a5acc17108d92d5e001845c96ab27c414a87f896a71ffc3f44b51932e262a5a7c9ed03aa287c0eb46e980a21ba253ec9f107b229f259ec3d916792d3602a80fc9697099c28a4b49915e26d44c54b478c8a04a44f44b4593d605840de4b43823a026408c4a8b8ca619a2325c64b15152d064db88fc81db03b404e80ee95ef0cdc05f83e715ed2cfe1f780950711200634588008bff17fc14a4b3d93e20a5425e82f4967706e40a481ba967327c414782fc966f04ac0968a02966b0ce41548a369667061422d4b3193d61b344ac870e965f024c4c3405380a627ca584c19303711ad64fc89b70d692be657c85a695b327c41798a6705f527ee1b08a6906c50ece4d883f10766220a28ec9ed02d607740ea44ef89de2b6227ac51d183a27b44f58c0903ca13d46128c388b5b13bc2d646bb89de1aea2e8cb0913f517062e88b090b81216e277885a8e0b2c2438249b38a3a26ca437caa910dd16ce55485b28b732aa42dc49d5955227522cbc51d0b2d13a628e84f4892713a428e84928567147415945b189d22aa428e85b11b091486274851d155214822ccc4e90a3a2aa42cc8d6490cb13a428e88648b6f147427485b68b5f147427485ae8b4f147427485a6821b1474274810c938f002c4e349c5801627124c6c51d155213a44c64a0d89de2832393c4ef0e4d21b6277886c93ff17444ff49fd8ba227f22e5cb090b95173e5848db10b9d2cb62e88ddc8c8317446ef463d8c7a190422c4b2b8372017c0df4b298332067422841a5834a069c2284b2792a6255c5024b2586560ff45014b2393d609340ca81b8964303cc50b80f087530cdc30a86ca87470e8c1d48a02963f27c4196803705f52c7616682d308a12c6e3a18a7896332eac3498ba889ff35c438e84fe962f067c12e8242962b27ac2e487c10e1d2c4e274851d183a16da588c88d0c8621ea195c3290656280a2ecc5dd053e0c8a2e3c5d90b8e136a587cd3513e6355c6ac8b0d91de34f468f8d2895af13bc6fe8ad714161c9c4368b078d7226b43738b0696171e04550877e960b14044a247338e6627ba4e1c3f10631002e28e89c31616306c4788b0500152c2e2cb800a91e3079460345d19bae10846ec451d979a2f3c2e8851d13dd17460b089ea89df23c44fb84ef13d913a658584e90b9a1742585c9eb13e2174401f84e895532aa44f84b099b6a0f6c6d94b079cd2168a582c4f505652c0e325861f09ed2c0604c807701e12bfe058819315e12bf64fc89b7118617f254ac19315d5010e021802d129513ee27d89f68dc327e42ae86e094630774518498181622a524bacac914c6116a07ac98112ea03d257dc9b71186262a150c2a1073225ca57ccbab025e2ea256dcadb0b192bde1e583c095eb192c326845895e711643cd86dd0c392bc60268aea95df22dc4c54aed93f2208c5744aeb805e252a574c9f91372167a26ac4d50c260da2543ca8712bd2b9e26a86130d952b9627084b495c7187c3194ae1851a0a9256fc7c90f8208fc0c489ea86b318041ac875a854b0a9414143db87b627c256ec0331295021e3f9847280f7021c03d4adb874a242a34bc54f0a7a14ea34ac6970d2a2812538c9b714e112de25b8a02954f09745534ad99bfa282c2d68ad79c1638343638df31bf11fae3f587e883e730bc0f98c3095ab27dc0b5848108e52b4e60e85be89ff35dc262cd871b310436262810d09fd2b460408a129573093455c89ee959f354c566cd291a791c6e617871b18612b2e4f5818914c12b26040839d0d95079661781e518610eae6c983ab1b2929864f5845b142600d4535447193ee11c45308474958f37a46fc4ac5812e1dfa561cc5918c11f766c987dd1b290b7616e82d708a12b060fd81fd08a12a5e36084588f2709340c4823e88fb11f454b424b84a2092c501478d8f1a1e4a55fc097156929c63c78a7095731b344f54ab584c204623c9c79314092abe6c58d9c80f701ec4ae4aa999ca0a5c6734aa7833e08ea153c2a70505070e0e18a02953725544ad8a049533170c4a345bd9bd637ec70544ef9c5213bc71545ad941a21b435c89ad0b5a1b9c2de4a9788f6280a54ac24d0fad2a463c8845c8c631e44318426384c6280a547cc6118e9291630384f6848308ec52282409517188427b4a8993d2184c3e0866085d718041758834817b27a4345860d0bed02e605c80bd08a12a0e3d888d30f552a0644488910dc929fe051809f01e529f64f884c300760bd253cc55d0ad223f2538c6db0f0d28f62a28a3c94d727ac0dd8a3b0381298e149839906d52976030861481670fa405983c091a71bcc37784589193101420184508843234c4fc8421119227da520c93d14b60bea361c6ef0d85163e520858e94af1ec4524c6f50f55291e3c48a9d0f09247e2a685450b3d15ae2b0856b11f907b60f381ed0c29247648e891f08b914462888a3c9483020c51fc4d513d11ebe4f687af0c1d28f62a68594920f) (q (ReplayFast.packedGroup 6 0x14fc2a18c2c9343150c24842118b0a28ba01ac9e9006a2682106c211041a1452644c39301360e22643c55d0ad224c2642c3c7066e0f024eec66908c62b822decd291a86320c4eb8d6b13ba35ec4f08d8b0ba236745008bff0b7a16b2641cd43161d32063608b448c5b27e440b862c98ff014455a4c7d93f2208c47e4b2393d600ec59146378c6e1ecc3d548bb91762fb2561cc8f11b223b45614b1780a203f2553c99713dd235626788d50842110a517cb17145e2a9a63bcc2f0e4630c2639cc8d18ae229a241ce031c0a24a42414c71888605860b089ee98df001422e4c69822e11da62fc4fd097a052e0a5844a98bb095c3004c499012312262dc9f309d6014418c4b8b87be2e2a62ac6dd0d79313626689f098971cc457d455f8abe27da624c64d1531128627984a11299310e26689ea8abf13ac2af4c41867e23f261fc54d0a8a24c261eccad04ae32aa159c2b3183a309261bcd61067e357a241ce0309063812279c4f313e530d64f789970c012ae631f85288c5f0a4c22042c185820d5c22c45078a9a141c498455f93ee157c3174197832e2ae2619c097055a213c1f78388985b078c0ef8a02953f182427b4a73929e2a7c4a2446f93ee13ec27582ab14e611ba615c59b17ba1222614cc09112627ac61c8c3b03ca306c2df4b91890e2e42497c9bd125d309e4db87311847265c577435986b21172610c9c10aba242a5c6c001050a166c5c689f8983f032c334887894931f4c31b8a48983314043e986370f552fce04185f29553142428a463584fe18d20f8c3cd140507a60f481f10c292a66411889b10f118d62e1863494ab354c47789f294670fc444d8615130927fe11e8a33048527464ac8a98939327444e48c81190631e452a8c6c907720ec41e887893fb2f742a285328c8320244a345cf8b9e19022d9c5cf13f916762ce85b28b2f165c61e42b3856630fa320c64113fd1c163208dec8b771c146cb8da88b7316e455485bb1a652cb62dc8d2e8f9316e469647058e0a2cb22e5cdad0b951f160668bf289e713cc4f642578f8a27bc3e4825713d11f164f587c513dd2646142899095c30b64228890717350d0616b834115c12dbe40b8b5e901f0a144074b6590222dba578c54d16c928c651889ea957302bc5784253849a094c55c870e982f100c5704adf8f662b7a59ac7370c161922579c73913dd230616a88c08a0700342814aeb850e2bca420c04b15d50a9620e82a4904b0b3c20b8b348c9720943254483893e120a205c40b06720a344204a9581762a5241bc40306960aa441b4c158e6a1b0437786bc948329044f84593852e164a449c9b31125304e446863910fd266e4cd89e897b31cbc5ec469d8dca1a743de85f6982320244038458981f20342108bdd119227e44fb8999181b26d42d54121824228cc08d4bc384c22f0a605c9990b3d30160e48a0298071ce42ca4c018d8218025ffcdab0b952ff621088c30a612fee027894a97f3032405880cb0bbe27a2574cae913f12fde513845095d320444cc873115d12f964088be497eb2324570845097e7033c2284bf18b9a0bd25f7c9eb0b922cc25f6c6c50d79203e13f880f0ffe26425f5c32b05f92fa64fc85870a6918ce304863297cf269449d4be589f22dba5f1c44508960584267870e96df26643988b6e97c3161c5494bdf95e61162075c0f3145e03aa5eec411082611423aac9ef0eaa18025edc5c509b52f663058ba483eb0fac1e041ef93da0144279860f03ea07bc5014af3850209f43968af28bbf22342ef4bd7818203142284a1f823e287c09045d18ba227f2575c0af03162baa2dbc7e113ed16be2d785b70ef6079460d405380a627b25eacd9917a72cb46d3870497a30b244f846ed80a21bb2542c9e90bee2a143334bcf8fa61eaa5e6c9b1111a0d8414a89f097971d0439f845897932eac09a8ba89323200c3f787e88b8326442e04bc7900e14025e2c7e11bf237946f44bc380a2046a536c9f90a6229b429b4bc193da067c5bd4bbf8ca619443cd4bbd8df2231c4a24bbb911a22120e0c9eb038228740df4af9825e1a844f44647975a116440388788c471cbc3118a44816b02d43238b6b021a2e5458c80b116fe169a05ac9e9170202d45b58af8977318fc303872f17492c860c8819308a12a8659089e88eab2a843aa447d88fa050c0a387f28303060422d4bb798da23b463a8c8a976b27a45c08af88b7b19042de4bb39c1621b2430c86113d92ec65a18a129527220c5498878975f13e440387e8975b20844128458974f201c410887a974b209431184f6916322ac45842a5868e0a2416282a49747069c00682d500622e6225dc03105e912de25d84b691b3324446c8c6d18e92e861218a2f04752e7e4fb88af173b24742c64a5f93e60c7c52f879697370a8c19c8a26973311443f6894a972f172426d4b93902e2e46446887a95b326c456c4b8f81822d5a5c6c7310d691d867018e05092a1d8249ec9eb049a06ea45cc9f105f2296449e46cf93e212f43f141f99362223445c89f083ef07dc0fc8a0282c3058436789ea96af02444ae40ad815a02bc2284483890612744fb845b124e2d5a5c5c3d514052d964cc8b6491eb238447a845a971326c443f4b879b5637ec2e58b858c8237aa5c1c2ab12e52df614e839296f7139428a4b79812e0e325bbca5906cd2dd64fb84e108e9) (ReplayFast.packedGroup 6 0x25b45f64d6d9a5634f26b5c8a7199d35a66a98d0d1aed359e371898a9acb27cc14e83270641358e2b08bd7012a0d3c6a38153071132366318c8c9ac300144264c8d98da2edc63a8c8c9abf360c6be8d4e90630e4c1c7829d1061357664f859c9ab71dec6318c749aab0a8c1c44d5193e200e419682f89a9f362c4fa89ab0ba22ffc5008b851a9b37ec583ce0b10da2c1a6a5c29d0641352609f8a02943b28744f84d4785460a0a0f8c9f1058e07c24dec9f7115a2a744de89ae9a8b27c4163894b006634fe1dd82f49a772b3c6864a1d85fa287417d49af92ae27dc59386e5135e1632644c54f1911030e0618091023134e624e849f08b52fb66bc8d870e3a366212ac9eb0a7a30f461682550375230636e8bec8db3022c50f40af809602bc46046bf8d7e1b6465a42018402286a69bc5e50ba934ce4cc8c4a9a630d341e780bf07812cd604a8a2c84df09bc59b499f977e21ea407c9a5133e2812310c6211669166640784588a4314842cc896d1a3f23bc68f4d2f92c625b2696c9f70b1a270429c4d278e5a1cbc22c4d2593e20f3c17a4d239686116a0a7c23b029e08f23fec9f70ffa348a3fdcc1117251fae3fd87ea81670d341e780b294931d0c52440d781ae0bd267fc44b088e153467f4d23924e243268ec6cd0ea9346e4f684e513e534662318c1098bb27bc22c89ed0e5a1b1462e87d69a2f27c401f81b29a2b0afc2fb44b98c26269c25c4acf9a6a27cc4f88d2111de2b3a689c59b0a5d1f7644686608edf1ecc3b3876f0f562ae428043a79b2636541d583a70fb918263048ae29a23304444d888497b714045ed8458928325042ca4d019a0217da020c801195900b601680409247248c4928a049a1727dc68584589a1f05840df4cdd8c7e188a635c24904b2090a629c72f15c5252e4f8803312960c2c17c4c4597522f24659845a980b1dbc3b5890a8aa326b437341b385ea0be40d98c048a6f27e429e85510a6d30f629e8541140530de406889b18252da62b381ed13ed16f661b8cdd0b7913be66e84ee8b5f31145b485ae95af337456b4b13988a2da458945ad99ba16b24b6cc3712d9277e61b89de8e1b30dc386449396d2124a2d8cc3716d2311461e85b08a432da4622852090cb2da4432410d96d204323bdcc450ef5271e62289c6801731140058c5318d5263661b8c4516d230f44c646b999ba1ae2373ccdd0dcd343661b8d6898a331146284c4f988a313a681cc371ad52fae4f88beb05f9250e4a187aa8cc7184c3d98663057e1982331c9f10f66245c68186629a171e6c36e890a8ebb13043ae4d0993f214f42a7896e808301044a54a5193f225bc5288530999720043354beb87b6332a0f8c1f117d52a463c78a909a0f2234682c64510f500ae019802a9a071734680c3db05e931c60ae8488818f00cc063802a8ebb1d6c3ae854d18e133fe0b0860099fb0594244474d8c8a1eaa0e6c7b3111a19143a641c3888e070c22181cd088d072e4fc853d12de072c2254599988a30dc5b48d350b312c1e66e8727160d33ee57289f6991b323462c88a699f30cec6204cf792b21bd44a34cf58aa6158c6164cf3807a136a678c8a7115322a42ce4cef93d600ec6734ced918624b2675c4cf128d300e4fc8997180533a653282f299cf27ac0ae8ce5899a06e21b4c33f102e0da2671c7d307db1cac52b405780ae018c3a24065814a01940c0416787da122a0acc16702b21222670c9f1099a0bca66fc9f9102e302a66eccdd13ee39444e08e5299bb39442b48e52938b311462889c491b331ec46c41ed93f2230c49841e983da07a407b4cdb8a8a27e42a68a3d157a167a3a6c74d122e198415f868699b3063c4f64a978b922a5a623c6010d0e1d6a50dc15d143531166228733188d2c664fc8b190a5d335e031845a99ab00e419688b899a72e146fd4cd193f2158448d44bb87b212ea17fc3d905fd333e46e886e8d9f27c422d80370d9d333614a8ccc8b9b173401f89ea80f3024c19e8078999b15142254ccb807e1982664c24f01ed331e14a82fc85ff00dc17f45c193121702515c39114560e4a662c44b120e01f41b24cc38c2a0cec1b64cc184be03241204cbf942632f60af81bc96d727cc1f7805116d52ed622c8bad0fd12dae4f984e505920c622d3cb690b4e2ed25b4cb6901962daa639cc6318ea31ca389c5610e2532ee24389708c531f246a046198c3218a258cca770a691cde39a873708b1169e2d3810d16322e5265cc7c5196f0f9c6424b5993ee28641558b58996b1be435e4aab87422aac2c64cb380ba019417c4cad8cce17dc542803f04ae06e20f8c3c503e12c264f5802f161119fe04b867e806b27a4094803496cf2d9c30a8cad08b532c61558567167d32be1ce808b130932b63f982c2995705844b54ca98b3a322c64f4ca786721142534c33b11e50e2e1c48a690715325664a88fc994304cc1fe4a5588021952479c61505420e3c045845a9073223441c489f913e29521acc8f306b132760ae844299370d8c050836a9073184c41c459d987a1672437cc3d10dd16a661e85a893a730f44e9451f987a147a290cc3d0a41166661e859899331514200844a992b2a8c2d54c9388b6185414783689923022c1c84111822204140df44ef9be627dc3828dfb09de282c6f485ad1bca1f847054ad1818e012c4a54a2f86d60d9c1478ad08a87)))) (q (q (ReplayFast.packedGroup 6 0x1e243f889eb13de27dc4f889f9008213343968a530c2627cc6d18d8309e6384c45689a71b6625343bc880711d23044141877d10720cec3978a9f0a2e29bc5bc47f19bca27ac4f789f1099a1cb45ca89f31b4638fc64b88ed18ae384c5bf835313f20fbc529880b062e06442098a1b13d91e26446894510f62c4431f879a862f097c2b08d630ab6013418b85ed167d1cb644686131b5218e44b88c131012304433d879b0e5a31544f6816103122604656477d819618fc3218c5c8ef31cb44604773888e29dc22047719a4227c44f98d3511de34ba372c9f1040a081c58e834d099a35142cd8bdd1a8d01064fc804113d633644f985a193e2133410282070cae16841a784111a8d1686102859b17ae367a289c9f10076202c46589f3061636c45cc83578bda351a134cd21113e27c2122c2b50cc108f668a8660808327ac02089f90b0e0324120826113d901064f589f90a2627ac4fc8041130227b2020c9eb13de010411e824509e6184c446887b019627dc588863f0f36253c1348e1318ae23b466c8b7f06ad144e4f4898113d910be4f8803b099a27e46cf83010bda0f5461e8a030a9e1962215c15f03850d5e6f2888d10f6032c5ca89eb13e213346d18e3f13f2325c4f983530ac236b412f855b06160c5c18a82f9167e06d4289844286a7348460484e9056627146288c651392147c4ea810d1852313c63088d9194616a43e489f113e623bc4ec8d351a82355c68189df1be627dc6c189eb18da2edc64f859d159e34346be8d5f1b16380c70289f5135624a449385d117fe21341a9426993f227bc4d388eb0eaa095c3eb89ec848b08f45ca8da3008227ac66c8e3f13f2325c4f788ed1be6315c2798e13101624fc4f983ef048a360c7098282848b37942158de513e60fbc4f78613172a27ac4f884cd1c7e27e464b88ed1be6315c397863f153e025c13485610ef2097c3be877112161d746198257069e27fc1228bd70a163272134c26906ad10ae608846313da28844c0826116fe0d5c6b1855a86af348460484e9056627146288c651392147c4ea810d1852313c63088d9194616a43e489f113e623bc4ec8d351a82355c68189df13d613346c18c6d176e327c2ce8acf1a1a35f46af8d8b1c0638144fa89ab093a127c2e88bff188a0d4e5c285af15ae229c6f488dd1add0a0e4fb87e113de348460484e9056627146288c5718ca272464b851f13aa2e540868c29189e318446c8ca30b521f244f889f311de276469a8d411aae340c4ef8e3f11da37cc6688c6d176e327c2ce8acf1a1a35f46c589f513562ffc2e78a01141a1ae42da85a30dce26b44368e0b1bf61c145e98bed12da258c43788dd114e04343ba426996fe00ec46582f50616039c090423d93d627c4266804119b227e411e8c5713de13d46278c611b5227ac4f884cd008223b46f989f709e6304c44683f113e625c4405893f182235441a989ed14423594134888d12e224fc4fb86e51382246a134cde51a2e380c702849f08b627e419d85390c2a30841568c90847b27a401d824d14d6339c1348cd9101608f446589f30b420c141a7828284d325c44d8830113e508f62ba822519b227c440588cb13e60c141848329064e36c44f685ed1911010602089eb13f2053e209841117ae27c42668cd913e60fbc6cf8bdd012231fc4f6404193d627e40a780410b0e3302020c9eb19b227bc47689f11be627dc62b84f309ea313c6308041047a10844f58cd9085e1dcc3de89e8847b379468b414f93d633644fc89ef13e2133453b841108260d5c1a685870f8a2fa46de814f047a09a42a789e904ae093c30987f1058e27ca1abc9eb13e2348464b89ef11da302427482b318a2315c6328c6d18f2323c65185a90f92336471f89c51392147c4ea8df313ee384c6d184f5189e31845db8c9f0b3a34a46418d431a06275c4ef80411b4227ac266842119b2269c21787bd13d2304c309888d0c72314c4b88cad182224dc33b868b0d1a19b4199835306ae24743c4842b11f136866f28d5f159e343268bcd21192e302427482b318a2319446c8ca30b521f246d18e3f13f227144e4851f13aa27c44f58e1313e634d447789db1a82355c68189ed13be357c6868acf0b3a327c64588a10eea33962d3898116fd1dd660489eb13da30740f28da08ee727bc4d38613111a314c4b886e518221dd43b983330eb11fc64f4888d1a2e197a215c7f1152101064f584cd1c0638142158929124e1ef44f48613111a18e402047bd93d6093467245a18fda1682372c9ef134e27dc6098613113a225c6298c1106660d4c3aa858d0f7a1f1c3724dbd817e16826ddc02f13d136e669e8d528b7b1f242de4ce593d600ec6724db7828a11f26dacca30b5106064d8830080cf019c0c04c399872313a180c30105e936ce4a48ab7128936c605d8d9e9b5f0c9c59c4dad90f6032c12f86169b1f0d446c74dab98222c426d4c60b1b25354e6a98d0c9b4f00ec49e4da584ce156a180c30105e536862df877a9913284c6448c2c9b3f27c4165894a9b2f0fc4184887f136228726cac63f1721364e3978b028a531cbc2944d91864e0b0a6c7c091071118263a086089b1334e47024d8582f6284a6c0c77b18c535fe10084509aeb284c0ec48d591aa25226b9c77b114d20c630a883099db161c481cced13f1216e42d89030dcd35be4378bd312c6) (q (ReplayFast.packedGroup 6 0x22344f689f113d606244f984f100560d4c02089e913e627b45108c3704d202246d243538d3227fc635816501960304127803f10f6202c0d9c9f1099a303c29b81b2826318fc3218458811301044f48c3713da27cc2788a2104d2223427980cb10f62e9c404880b13d222344f980cb07f203042ba89eb13e20624015825d13ee26fc66e8d0b18220ab423186dd064211445558327065a242422d8089181e2f0c15380a3014a04c428c850b06a60caa27ac5231a8d09a64fb804104d2230c5b289ee84d327ac4f689f91302010442c8d21192e302427482b3138a314427a8c4f18ce272428f89d518da31e45618ca30b521f245bf85a70eea323464f859d1a52350c4eb8c831a06277c4f589ed031209843738c57114e27bc47688dd10de09a46868d7d13c63074279893d047e093c4f984f10b3124fe2a28a6c8dcf348464b8c0909d20acc4e28c5109ea313c63389c90a3e27546368c791586328c2d487c916fe169c3ba8c8d193e16746948d4313ae320c68189df13da010460e89f913d6216427982250aea2b3c6868d7d13c627bc2ccc9e9186e27c44f988ef1a6a2e545bf8e3f13f231b46d18d2103ca325c6f989f710b2384c476893d0fae095c1248c57114e237443787711af236346ce8bff0b9e16646f28b851bf62b5c5058de9141a2f4c35c8d990b6a26342d18bab17521b9c09f89ad0ec22eca2ccccdd0c26269c3aa86c518222c442cc493d93d2337444689f7137e032c5fc8ba710f620244238d0a862b0c4418a8118926f1dec4504839918e36ac3cd47c7934e20e234ec9e90d3a255c3e38be68d3b1a744f4491b825e03f2474c88d0c723442291c34f06a22c844f884cd0a4603146cf89f2898b13142e548c1806a18520dfc1bf142e06f244fc4f5189d09be2c3826e909727ac126819119dd1fc63288c108f7b27ac12681890f9e29823c4cbab02762ea2020c9f3008213ac4f6477d87de363a1efc9f100760f7c26883008edf230c4a2476b850236523b2c44b14761112015c0c500551d660b081b68e5f0984123442b825604b421585ee8e5b2ea4372c13d1a911aae54887670ec62b6a354c15108a1182e54684b0869b27e41a68b188c1301fc5ab45af9c06381438b849f093a212a2d0c0c1018a2f5c0ae8c2a8a47148c2858c9d0bd9162e0ba858c8a7b00e46704529860a287228bc1870401144e1338118886f2ffc5e985cf0e0a28046a6442f87a610dc33b87ba861700cc17c41c9893a112a0a7cdfb15ae282c6f48de50fc22c1a020c9f713de34cc02040f58e0a37ea020c9f1029e27a44fc804113ee03d4676826f13e503d64f8814f13d227bc020872b13ee13cc07a86510f522efc4a2842e81eb01040a789ef13e627ac4f884cd13d2093401d89f903920c0466c83df07aa223c4f68ce714d636c443d84f109ba17b4616880b01ea09542a780f90a6909be1f382c71a6107264f589f1099a27a401d89f90e560c041ef888f10fe21ec1f8880b119607241858a9501f203d421784610c16364c2948bdd012e29b40908a2d0a7a09ba217c80913d627dc608879b18aa05843de818913d903d640589e913d627c426688cb06162a5407c8305049a00ec11b82391676339c2ee85ed01ea01ec28b8512874b1734330414f829e27e402089f719da27ac4f7842e86af014c2c541cd8492091a0a7c04113e60fbc683880b13d627c426689ef0f6627e4395814f13d627cc4f884cd1a0e202c6a883ef13de1ecc3958223046e08ac11c81cd13de1be41ab41cd8e9a27b43e98a2114623594691414f839a15341d28d07100e27cc4fc8cd90a0218240a785a114d90e963a689ed0fa606242d08a6d0822104c5eb894b18fe02445ee41cd9a0e201c404864513de184c3d9872b13e227dc4f584f30eb61d543b781610b5e058468388070c8a27e439589f113d613cc66c8501127e1ef43048a9f039a053c3b58c05074a34b22d7c74d13da1d943b1818913061ef43cd8adb039910be4f98645111a184c3d989f107ce0b1c6988661078e00fc266830086af1cac683864513e6202c6088d970c122a7c04b823918fe27b2020c9f713de34cc0204353893615ca18bc0bf00761e4c0e3893c850727c416386e5032603e2020c9f913e201044f982c70b0e0f9c0648c84844f060c22d4165831209844ff824104ae032c33040f9840e08142cd8bdd06ad01064f589f1099a27cc02089e900760f64180404193d627e40208b7f130227b2020c9f7008213cc3c48e131b06315c4f788ed1b46089c4f589f713f201044f9842f172a04346148c4f18c20a0c5d483ef13e2133471f8c9709e6202c07c880717562ea43538af90d521aac4f7861313ee22b44d3891d129a1de43be88eb137a30442c6872f153e1dac3ac40f99bca0d4c0ff825f062e0904009800f002e06440ae80f9185635940b28c44885f27c4266872c8507348460484e9056627146288c651392325c28f89d51a6a27c44f988ef13b6236465185a90f9235046ab8d0313be38fc4fc89eb0b5e22846458c9f0b3a2b3c6868d7d1b1627d44d58bff0b9e13bc5e98bed0ee221bc46e88a718da15840ff833b1631089e4f989eb13e2133402089f913ee27bc279822514a615d41f7872d0f12202c141803b049a2bfc46580b10602072418580e701fa0484113825b0122339c5ee842e850713cc4fb804113f2) (ReplayFast.packedGroup 6 0x2fb44fa89ab086d05964f6816509d627ca0b2cde51b46325c4f788ed18da302427482b318ae319463c8c8f1b6a27ac4f681e5183a309461c8c61176e35745968845102e27e467287750b6a34ac641800b139e16e46a189d70e6e38fc4068d830956384c4378c9713de315c4f581e5181213a460e8c25187231845db8d5d11da31b41598c6518f2323c6da8b2d1a6a35045878df30e2621ac6c58e031c0a27d44d5849d093e17445ff8b8515ae37a45e98bed02ca2dfc2d387750b6a1dc20b2c54513d6093456583d90032020466140b593da02d427589f2816b27c44fb89ed13be27bc40b8d1b13ce21cc05a88ad134e253c267831713d2184c26789f913d60624475875504ae27cc26e84f1050608fc635834d0ebe071c2a783bb038207c421e8490816b277c4f38875192e27ac4f681e5181202d44498c3918da13a41598c6718f22b0c6da877518e6357459685b51a56320c00589c90b72350c4eb873713de23b462b8c1d102e38fc4068d83155a346c7098de5099a0c5c4f988ef1a6a21bc3898d8b13ea26ac2d98d2112c6059211fc243047e033c07c416593d2184c5bf8df313ee325c4b68bed0b9613bc5c28dfb141616b47058e031c0a249c494849f109a0e9c2dd85b1172a2004064826102c9279e64b89eb13da079460480b5112630e463684e90566319c63c8ac31b6a277c3ba8c731aba2cb42da8d2b1906002c4e485b91a86275c39b88171c7e20346c18d1b1c26368c43787131b1627d44d58bff0b9e13bc5e9877117d9277e68d89ed007e13ac4f9431793d6062418b40b584c202d24eccda713d509165568245090d235646a894493ab161440b89f881f30814103865701f10b5e16b8d4693a7081c060824081670b44059430b93e20b2c18549c598c22eda437c9f31a6a23bc6dc45b598da21ba2d1c5b50b4527063d9874c937b166c39749ad8bf62d724d2c9eb02be111c0a681bc8ebb184c3d9875c8e5b1cb45d5499f8f6613024c8cd990b951cbe058872e931b2cb46a049659b36172a4a5c56116c124f62cd824d048d1e4e5a28600816b169c05a879316fd248e5db8d5c83eb0b1c0fa490980560a942cd44b993de1cd43d984b88e5f09340c4872e91bb04342df48a99aae1b9a43bc72b0c6d21be4f78c5711da35aa422c4ab108921ae3898d4e90b336346ce48499136193c43f484593e600fc27589ec907326e457747fd87b228ba3fdc013001e2d623bcc017002630aa3b5c7b714911d8e13f8285175d09ee13d876a8d7f231c39a86be8e7f00440078ba28b73274c2dc451f8a3e16e239ec9d313a91ae628f89d48b6b1ae42da47379a06277a389cd031af91b9e6818d7a8b2f165c62842b3856631422d4cca50b511b0e61d8c4e8a8315a44e089f684ab150412a469d858e32e234cc76517c5198e4fe89f88c6b09fc5c6462399aa27c225dc4bb13e1177e38989f88bb727cc1f880510f2d175e13d86348b5709fc4c8459d87fe063425f8ae48a2310842884599903236a228bc4130a2d164645987788ae3181c629456f955627da250c4cf09410d06201834088e711cc4fb45378e7e22cc36e86c28a4705842c8449980a615c224bc05313ce176a0c9c0530add00ae0c9802a8857125c24c85ee858304ac0968b37085630f424b87648367248c702411d8bde0472044c63d057a2f6a01fc9f313d627c44fb81b3099a0224160803f00760c0444783cf133d00fe16089ed13e606cc4fb88ad118a231c2108089008227a431e8d0713e20b1c4f789e90c261ecc4f584cd13ee13cc4df872b0c461d7467f85010f1e1d34446876303121ff401f42c1836627dc044804113de231c5df8bd918210afe0c5818708a106ce4f589f3036627c401d84cd07b20c020d9c08913d219144f7808909e606cc4a289f3057e253c26789ed008227ac4f882c713d233644fb84f3137e188c28087ff0fd6242c36d888d007d080610082c0807f27c44f589e90f66184c28583270cc2198c01f845d08f232fc2ee41b3836627ba1fcc499092e116a0d9c1b3057d0cc66c48e02836727a404487b30c2627c402089eb10ee21ac4038661007e06cc5ec850083670f1c0d942bf93d202240208d070c8a177c4f78899112a202440389e90c8a22344f889f713d613cc30987b306a6245c39b803f057e15b42eb8965099a0cc434e83f917b214021fcc94d0e9a0fec4b089a50d561d6a198c809100e1cdc4fb8aab07f2260c6088bc7066231521fcc84507f1146639587aa8a172fac17c44f5991622a21fcc84912290efe09a85dc86a728fc4f442c196861772134cbdd0a6102264fb808913f2230c02089b513de26642d54201877e34fa0d9c9f109e62514266880b05e902260d980890b0e27cc4f882c7196d06ce064808882cb2b7c2fb408993ee01040b289eb011226044f6416593f226d446185ab133227ba044c9f700820d4c02089e913da09a44f889eb031227dc279808913e600ac4f789f3118626d461b81891332262c39e873b18221fec4a28a931622032c16083f10d3231fc0008525011e35fa044c26913da27dc04489e913d627c44f78189084208040ff8041107227cc23084f10056195c228816513d627cc456842109e905964f48613111a27c40c489ff18d60594127803f0365022604489ee86a727e44da88c30b5626644f7408993d2184c13481ff0082))) (q (q (ReplayFast.packedGroup 6 0x167a438c9f305560f9c62d809105b921be0458985014a046a435c959128d21161f580c918fd1b6609386d8836706cc701451382c20baa047c08f0a2506fe0df89ea903f27e4334859483e7338c0c489ea83d730bc61889ed03e607aa340c0970d02046240ec9f90e862d0240cc74311f90ed61b2833f06ca0d845e683b510f51fee5358b3b19ad1eee4fc882310591e3e4fc89b518f91e0e19f839914451e0630a8a228ef32cf44f8477583c201243d7475f93d618545128cbc886f10dc16489f08eb326644d647378c9e14622b4c09105b110de39b89ef086e108428544378e6e27e44f78437102e127a21bc73713f227bc4cc8739086e13944fb8759033e27c425e84b5047216244ea859f044625042b48d0710f6034410789e913620fc446585dd1602338c63f475d8fe60a7c23b47598eb219144f44759819627dc39b89f913de1ce466f864f0ad2083c3e783ef0bde1bb226fc3ef09bd172e5028a9b0b951cde0cf840909ca161425a84bd13e11cb608b81050ee5052e0a584428ba717ec62a41798f2e05e418c45cb92ce254228cc7d30a310d2e3278ce285af0d2c16b45c78116046a2d8c3270b6116ee38689e0864b177422d829d064916d60b4845a83b7063450981da84c71c6c63b845c84b3096413145b1853a0c8a2d6c2c913e1159636e8c14886f10dc16489f08a1727e439c862c82cf15940b3449f93f21ce44cc80f8886f10dc4fc849f118624b225cc26d1589127e1f7805109be27da24ec19f0b1212d20f5c1eb08b511c64fc8739181510de21b82c913e1058e0ad81630ef110de2c28436842f085c19544378812067c27284b514b627c21fcc65117b10f7e39a8c0087ab1f9c25a43bb848623c461c420180a2099c10043a182d62dd21b9c781154a1e0a194c5c708b10c7e2ac8a02828f051c03443018ab2059a160c09307190a0e156831e84ab130c2e9424391262b4c361411d839e0472112c9f70aba1fea107c9f702d61204238420187de2cd20dbc049065a297a07cc59f157a1652020c04113dd02d664585a88083010427980b50e5603e4107837313da27ac40c8aad10e2140460889f313e213ac4fb88c7099a31540b08243041e206407c8c1113da27cc27589f709e602d41b985010e56231c62a8161008208044f589f1099a203440d880b044a0f7c01d88cb049a0fbc1948305064e32240db424386a617340c4822303710806107881713f103e607c89ee838f2eac5d4813b074103e612180410b0e27b44f5818913e227b427980b50082083c4f984e5102a2064556820109d627dc07c8bbf177a121c2808949099e21f41f8872b144227ac14189f113da27cc2728041048613cc05a820f102a20642808949099e2ab427589f701f22efc43e83f1115a0804395823f09ba206c11289eb07be093401d82c1038e0c040dd87d307aa18dc616854f04a90a0e4f48353050627042e285cd04da1f4c5488223047200145d881ba838f28c451089eb007633bc0dd81c7145a022c04885dd14c2195c6a5425593d600ec2668189044608e4299825507aa03ba1d3c42112890e865e483f90e59091648a8a9d0741090e107881713f1083e4228040839734dc1ab4041808227ac4f884cc81f3205440c8b04808313cc05a81cb13d201041d38d1b13da27cc27589f70c8a27a44f786130f6612e440c82450485010602083a710e603e44f840c384c2030a07cc9f309e602d41d38041039627b45108d1b01f227ba100c8151032140420340f993d219141f389e90e560b1c4f5881510322ab42808353080e27042e6826d0fa606244d2820105f101064f683a71a3613cc05a8815103214044f984eb13ee010412189ee808327bc07c89f113da27cc510880b074e203427980b50082072c4f48815103214044048bcb09d627dc3cd8c1118aa05841f78d6509e21914556881b13d61ecc30983530a1617340c48329060a0c0464081b9041e322207cc9ed13e613ac4fb84f3016a0e9c40a8d1b1032140440681cb13d219145568041103621f44a28407177a1e6c22f89ef0e56245c4e087b30c260a0c1e987d30faa27c43c787bb01f2228c5fe86d50a9a148c3aa41cb8396346c4f689f309d627dc45684f100820e9c40d84f3016a27ac4068815103214046d989f107be202c4048c110076232c5e58c55049a0c241948305064e0eea0e5c041074e206c27980b513da27ac4f7872b13e200ec4f984eb144213c41ef830113ee203440c83d507de072c40588091822232c6b2879b0dba093418283bb1969072e4f983a713d6206c4f8803b060213cc05a88191a36205428083d5102e27b41ef84f1080e072c1268c2d031206ea1ddcc890eb108fe40f881d0a0208fa1d3c9ed007e13ac4f9434d8b5216f218bc9f711661b742c642838eba27ba020c9ef008227bc4fc899909e602d44f684e113ee07b64fc8743136e07b2020c9f915d2205c02042438b2230446d9423f92fe25120f8c01b0032007453041c19aae1cda01fcd1b007d05964fc84010aba196205ac9f1016a211440b89f90b0e325c4f788ed18da302427482b318ae319463c8c8f1b6a27ac4f681e5016a211460e8c25187231845db8d5d165a205c4fc8ce50eea16d46958c830016273c2dc8d4313ae1cdc2558165038213ac4f941c19b46205c71f880d1b06384c4fb8df30fc221bc38987711b16) (ReplayFast.packedGroup 6 0x27a200cc0a713ee0ffc2708ad5006a167440587a70196054400c864f0ca2194c13080ad0aba29e427c89f88033008400c80cb0c9e191436c83b3145d05464f780a713ee00d419f86e105c20ffc2708ad50f4e032c0a880a713ee00d419f86e11516029c4fb83ff0a8200d419f86e112fa2acc4bb84e115aa1e9c3ce8197067e0e745c189f2832f1ef460a86c1032d0546327865309f2098461f8a490bde2c5c4f940ad93ee0ffc2708ad50f9e0e842f780ab808a03f201ac64513d2193c11580a713ee0ffc27080cb15aa02ac01a89d50b0a029c4fb83ff0f9e150423889ee815717bc58b89f2806b054432289e90c9e194c328858513f208c41158223014e27dc1ff84bf09c21e9c3ce80cb0f4627bc01a869f015a2a2c19f882308c62b0c0558021149211fc14987cf010e15342248cff0a822cc4289858e815b029c4fb83ff02a212fc34f82230196191432780350ca619442c289f904561e9c27c89e913ee28f43b28127162e27ca055c5ef08b602b405581db0c561e542a0854d0a0e0cd441a41518ca619442c289f9117e27bc0a88c02855315344bd896e83b7049c1ce88eb0159054617080a713ee1e9c06587a904461614115823113f2193c329864510462a2c19f88bf13d22b0c0a88aa7190d054623189e913ee138415081db08c605440ba866513dd076e3048417055223ac54688c082a327dc270815108a202b4025812703b50f5604184c0832f1db441a419589ae138c50140a7897e029c2c281950c8a27a43978205040e27cc272819705b20f52053c9ef097e1e9c32889f90ca617ec59d864513d21cbc3d187a90a161ad44f4824d13f2065419f8669136e24c461f8a490dba029a315c339051a1d3c3158a228e9f0a343fa40a78d7a18ec0b0874f14622c245658787158202ac14680a6967712fc3d386510ca6191432782310456088c06587a913d227e42fd86b513aa00d44f789f90cd2065459d81dd0dba22ca59dc61513f219a4231833f158627e459c8a49144617bc14680ac967315342fe48b38d7a18ec687450d8a9a1434498425393e60fbc1558c5a810f27dc1ff808681e71e9445940f193d203c4079803d04a517662ec845a96030f1c5c44aa38e4a1c424dac9b516022a8c47e4b3582ea2f02597cb2f15c1210e4fc88b710851d9622d87f30ec92cc60ba81730efd05fe0bf8185088128be4f485ef145e116a587c5f3160f17344f84b0593e20b54514456b8ac215ac33489f887870cdc1e18a62863f153c18f4b038a9a151440f4ab793d6057c0ee81be949b007c00c833f0c2a0e324d7c36b144626c41e38d0513d126161f48c848b2f165c61782b309d230246038a4d18611bf64f689eb031e1bf24b0c4cf12c115b64f885cd0ad914a6162852891d32adc4d745b58b6a27b243bc80d11d1040e3a18c1881f703ec0814011802226122e9c27d0ba51e0e40b87829073208c41c47758eea27b22d8c5b113e5137e26f89f282c7003c0b14255859209520dbc1b713e51bae3e988768a5f27e4375852e916727e44988ab30b2902ae04080aa90270d4410380b700f51d1e41587468d0322cc4f542df84da1a020cbc2df032d188640986208ec720a43b14b01981a27e257fc01d003207aa57cc9f1058e27ca577c82b1489002644e896900112b9626789de88db03a40dc415182a205b42364adf8c2a28aa2cfc8571acd03fe42b859e805305b401480fe95af230c4fb46b193f226dc3584ad3916e300a294c2890a5228da50aca1513d5206625e8060864720644fc432193e60c84510832281f303e44fc47cb8f9624ea1e4c8c309f227dc22f8bf487870f241e18c2c8ecb0a4c3b2462f9a7218bc22d4acf831a27aa23ec739132e24c20a0c0490c1d048e4f6826110bd042e23e8db702821fca084c9eb0f822cc2083c3eb00a22d0a081c127020e042c08481030245266e093899a8abf0c9c17d82f310160b2c26789df0abd16d63d781d7009216d202cc1d700b214524efc9df12912b1652181d0958701fc5c74aad93e613ac02889e718b52aae4f584c313b12a9645b8cf680cf326c033836a95430fbc08d4a1993e212f4663455f93ee286414f855e953f1e343958a46953b005c00885ed0ac20e2254ac3f107d221f2546cc6908d9048e0e7860f0246116a29ec9f1065a14f23a3c747160517f64fc8731136e17f253bc3d70a960a541b5475d93ee1d7422d43a193ee116c3f983a094df1ce45a84a61852a317a52dc451051a110a524c81705261e0a056c0ad08a2012c07e47e593e20c9c14e87e510fa26c459c4a3f93da284c22d816b169d28ee0888614945f02045504a1b944a1ff2459c18d1165285e3348c26941712fc64e46278bde01a230cc997117e262a27ec15d09f9163e2c786190c4d21064f8836305ea020c1d24609815a210430484508ff3326c3fc49ff932e208c5a449fd8ac22cfa4fac9f309e6142418c89e794ca0c6a4efcabb128d0e3e14486571a8d02860508077071d02960528099071d26ae6088cba934b114432b898596522fea4b6cb7706c90eee4d989ed183a30941dd496398c231ec5614941803e00640458615071d04864a08121014a02741b2494180ee026c1b2492993de1f0468e491793d2184c44685f6814f029c04f836491d70ce4154897281570e740458127015522ce25f8a3086db0a541b648a38b0a)) (q (ReplayFast.packedGroup 6 0x48422344e38f2e0be432e84f3099e138c4fb444d93da01444f889e90f660a5433085c9086a21fc1f8844d06760482226c4470f2e0be432e84a113ee230c536430380a227c414a89eb19ce29ac26684510bc2077417c8a370bba0c0c09044478bba0d040e784510bc20c1451b4435867614c44b786688683058c4f642fd93e20a5417e8a1915c9056e4d889f1052a29b419d83ef0eda17e429d836b08c627dc1bb8669118627d40ad834113dd056e26784bd129904264f8829505fa2d542ee810902b631c408b844c868314c429d8c9b0e7215046118b5485eb230c4f884a10a12073c30785dd08b6017c17d40d7893e27c414a823504421bd44f689eb143a133451885dd0676326a012c239045e00944fc854514d900964f98025016227a2066c9f107b200ec507402593de1dac24f89f1004a0f1c05f829513da1ecc0668235019608844f584cd1aa228c41838083075100964f882950f66033406580250dd61bd45e389eb0c0e133406b8306851b07a42da40ad8a8a0cec0564025893e27c414a802513da1ecc39c80cd047208d40658221051a032c4f880f3052a230c4ef897d0df61be44f58b030cd213346a889711462035c30a81b9060d0a364fb876b09ae27ac26689c48373020c5e640f3897a139425a40ad8ac214ea012c4cf0f66033424f82350452032c4f8829501ae0c1c0418607051a0cb401280ad01e606e41a083c705ea06ac3b589ea868315142a6832d0f661ce426b81ed126a17644fb41b9893e27c414a87b3019618541da8807020503ce01282350452075c05480cb019a1ecc267849f13e20a54146832d01ae0c1c303808304421dac4f58a6b05e227ec2a6854509ae040c0f6800113ee1f144ec40ad829204140eb402593e20a5426789ed046a08a41108025146205344ac8446804b27c426780cb019a1ecc24f8295051a035c1838083046a08840128295099e151432a895903720bc44fd4025819603343d984cf13e20a5414680d7060e181c19684cf0e4208844f687b30e7208d411780cb0ed6135c08181ed13d624d4079800113ee02b44758c8700490a3617e83db05190c1e5878d00829b053408b81d681af27c41ec80d6851b27c417c85cd1196257a066c0cd0ed627aa066c9ef13da0a3424f80cd11861ce461f859f099e08d411480cb13e20a541a08307052a1ce41ed83c70da218dc33b8d47067e2c02183c2fd064e10d451b8c9b0a520c1c28c4341819608bc11a868d0d16167c14687b3093e03344618739187e0d044f8829510c2133c6388c9d02ea2e7c49984d690c31f144f882950e7230fc3d980cb09ae1bec37c86d10cd226c41918a2913f601b43b645199426183a21ac34f18810d064f6828d093e03344618739187e167c267822f13e2188c1a0843513e208a411a89ed09d621843d9873901961f1428c807500da18544b6451988a228a44d886d109ad10d60ae86de8683305c1528c40819b0a342cf84cf13e2188c4f787390dd602b624f829513ee133c11c8235045e032c11086f5126a10d44ec8c3f11ce033c0668341015910d649a8c3f131624c419f85f885af27b40f08140851b0b5c14683391a8d0b5e11789ed11d60b5c2a08235045227542758861136e26e42cf84cf093e08d4065822105561f0c3b58025086a27bc3d98519138a27c24eac9b713ed27166a889d8804b2cac0dc8615004a114403a807107190b5e16b87c491d7057436f8a388b3f03242cf48b5852a22d216bc28d05ad167e4e2849f047208d40658221143627dc4f88a210f4a23ac4f786fb0df219a446180090d221a3c06586d11122167c4b3894f13aa2f1a510c0cb13de1ecc28c46d18df61be433486d112e219b45228bc6943727c426682951aa21dac4ec89ef0f6614624ecc4cd0df61e9437c89ed0cd228c42ec89d509f117664f684eb0df61be43348295160617644ea8bc68bb32a6443c887b07e226c41558b1b0716176403b89fa93ab15c44f749c58ed627aa4bec6f5118618ac4a884bd09e612d2325c6070c95127e4f889ef046a08e405889e9045e127c11089ed111a032c1a980c1018a27cc2e6876d04a6118c67389f70b92121c2a28d3314d925ee3008161152e310c0dc49778f3631524b7c4630ed90ad64f4888d0f660d4c28c8599056a1be44d543df87be27ba24fc9f9102e27b412989f7093e27ba4aec15b19f924862a28655052a248422648eb93da095437a89ea9183202426d48bf93e2130c16486228393151469c81c908921fd60af845a83930a4c0e447bd8a8a25d23d4c9f1052a14f23d3ca1b0375094612882468f47153414a89fa8f1f1e3c4fb43b9877226c44b8479d851e0bea3c3c9ed144a075a3b6cbdd08a217b43b2c28b1a8d17e62ae85f88e5f05c423946e98dd227ca34fc14d19ad02ee159859709d226cc60d8ce5180d00c605d80310021075e4f681d714420762315c6f513bd18264fa83f713e5138e28985c309c620244ef4513918a201c4a744e38b861e6c4a644d78e862f3a248c59b0a7510ae414882b0cd2170c32042798afa0c0213bc27904ee13641804245848a27da20bc0ed120a29021d9c42b166d0e860ff89ef18ae271219ac2510921076e4f5818913b1065e1028c7082a327bc62b80a6815b327422840a798da23b467840858aba0cec150403586761652010c07d010a257200cc0190c8a) (ReplayFast.packedGroup 6 0x1d637c8590804f13cc5544025804a009c4fc841108262f5a013c0c100ea009441180c511922f744fb8027105901d603a872b13dd009e3a587490f4a00940628907182227cc1f7802681af150428340758192009406280c1120e23245ee89f700ea1bd44f983ef004e202440384210d622bac4f7407580ea035a013c0c1046a08a420384f30a12009a06bc0c5004a03045ee89f9119227dc4838421046a08a411089b7125a07b440e8c410a9a20ac414850113e60fbc4f6805101ae27cc02883ef13d6202c60889f10ba6133414a8d6502c22cac518812108b5035e20384f3004f14540728bd7004e054c18c4075804a01d44fc841108262f5a03ac07513ee0094201840517ad009e0b6802708a101d605889ef13d227b43d98025084208d411480cb044227c414a80ff08c6103420980e50a16035c03a8809182219a43038ae280eb01d43b589e880eb339c2e6811300ea14541da84f3010625142f986fb0cf6307a07fc22113e227a44f68025046a043c08a8bd702ee054c1c8876b014d035e3b580a793d613341a089ea80e318544b64025818227c401281550442032c11782350472009440589f100e202c406489ef0222035c053854513f21ce407f871d1b0638f44fb8d7113d2368c5bf8b951a4205440b889ec82a304344d982b30016315c63289c90e7215344fb86c71bea1ecc638848913d6301c0b08433087a090c41a84731bca27b460e896309c216fc39e8a571c260c0c3b48c8d02a1055632b89f282a305441a640ff8a8a27e441189b9123d029e053822f046a08e401289f101ae27dc060822901fe27dc0aa815b059227ca0adc9f913ee0a544058aa5088627b40ad84eb13e5056e4f6850513e622f432b415582b6195c4f940ff86760222053c0cb045e08e4012880b13e202c406489ef13d21ecc53384cd13d6133c37a89471292029c0b08b150e2a0f7407f87b302121ce44bc84f90c0e1d5a07fc9f90e72234427c8a570cd21ed420d835f1112224407f40a7819608e401280271a4201c45ca80c1016227a45bf80c91b4627bc110822f046a202c4f881111ae2035c2668a671c26133c4f586f5129213cc05389f70326032c11c8025004e34840388b95018202c44f48b7f0192368c4f78221045e08d440589f1022235c406b84cd14ce384c26789eb0dea252427980a705ca27dc14a8aa5088a12040608027046a08bc1148155018222ac32b89f282ab1224228815506d6016430a419393f214c42f086df13d903fe35980fe814f27dc3638545087610c44fc8e3d18ae379439c8193021a26cc159800b180e090c63389c912c61cf463089eb1bea27dc4118d830e3a11cc4f68c1d02e616fc5db83030b52029c2de4193923e150423a847711561aa2088c9e90f6622345c9827b0c2621ec1a9881b102a1734298854d0e5625ea06bc9ef018227c4012880b047208d4117822913e60b2432b810908c60a5439c83ef118627b4028811109e627d428a88bd055a11ac0ba89b7187e243c0c986fb0dea19a44f580d71895064e4ef84cf11be110a088c73908c6253c5398945099e27ac37d815d11d619a4390898a81af133439040758a8a2ce2038c07113de032c6714071832627c401289f301ae230c40580cb058e08d4117822113d613340388ce7109631c401c82e705c627a4088861513de2e4c0ae84cd0e721c844f688eb187e24c419d836a80e327c44f584cd032600944f980d71186202c06582c715320b1411a82210cae1fb403a807100da27a45c9829513de1ce44f68a3105ea0ed41c68541187d035e012880b032627c44f982c7046a08bc114822113ee02c44f480d70dea1bac4f740d793d6056c266865700ea01c44f786eb13da035c37c86fb146228cc60f434194620bd65128615007229aa0c9c22f047227e419d85450a61042649f89f881af27b40f08a6b00aa1d12044c5450bf10096012854513f227bc04480c1018a08d411789f301ae08d44f980250a8a27e44f787390196295c5cd88b117ad035e0ad8b9b08a102264fb88c31671009606080c513e600945cd8450804b009406480cb045208bc11a849f0162035c4fc834106ee02244f989f913de1ce452b810913f2230c40e4109916227da044c46313e21bd44f989e910560cfc3348c110b92136c1f780530242359404489b113de1bd44f9810905ea0efa044c463105630444f486690b921bd426d882310521edc4af887d011227bc39c8a57085e22942f38192877f27dc12989ec86ef0a544f8434186820a544f84341845e08d406b834117ae27ac4fc89f1099a056c64e89f713de265c0f64341973627ca181cb130ef60bc65e4871b1ac207aa0adc9eb18e205c44f640d793e6009406480b10182031424f8239046a08bc11480cb04420bc411c822f14da08bc11a8239093e031406089b101ae056c40489f113de0c0c17e8341052a0cec64d43418bba0d043b643038e72035c05889e9138227c411a89f7054a22c45eb42f193de0bc401280b113d21ecc4f88295019203040628239046a08bc06582210df61e9437a80d713da10d44f5887b160213345e383f11462181c52285f70cc2025c2e68bc3077e0be2178c9e913de1ecc4f8829513da0c0c2e6866101060cec29d836306ca0bc41f7837706410c0e4f889ed01e627bc4f48303089a181c19d83ef13da01444f8829509c6))))) (q (q (q (ReplayFast.packedGroup 6 0x27e2127c3d7049d0b9e14e82e68d6f256c44887ca8d2f187c3a0864882c706640b1463591362eb444240b38b0602ca313c8af0bf9186669080ba8a570b1c29545bd939216f228fcdb50a3d16f635b851e85a70b4c5684243821a26ca05dc5bd017613a4159800b13de315c63289c90e7a258c121810d172a0d2c44f417382e611ba2e9cc6d11da1132140c72b05021bbc36085d28bcf0a4446545bd817613a41598c970d72002c4e48c5718c90eee461881c817702ec4d982b30016315c63289c90e7a0eec4b142e386720b8a05dc5e7017604345ca8c090dea169c5c086eb13dd02ee05d8c970b7a1ae22f3cc57138e27e408685a717022e546048c1d0b2e31944e486b90ed6325a2dec00b1392315c6324591982225422c7c437159d15962a08b68814b022c052811a8a6327dc4f9822510e1055e0b8815689b7008422d44b98a1213cc4f681d11486009a177c5dd05de052a25bc5bd13e512460418caa85d7195c4f8423f82c23152047c051011d062e4aa88f680971f3454f401d8c8a27a419d89f313da014400e83ef11861d0c4db80cb0c9e2dcc3cb86d908c61b7465a804b02c2062c4618b6f13dd062e17585450202116c4f78c1513d631340c580911569062e4f58545156e062c5ee8a5a803b27b400e89f300a20a1414383ef1186032c4f8834d055a193c5458c1116ba1d8c2a6829713de1e7419d89af06f22ad200ec285050e30444f8801d11860a1c4f983ef136e032c32289e90c9e2a2c5ae86d90a9a29cc4f5803b128a33644a784cf00a208fc55b89ef0bba0cec1ec8af114c625d45128626847f08fc5af89ee85c32adc2f7401d803a19144f4410187322dc2025c64f01962d1c0228a1f097203f200ec9ed003a193c06589f30096068c007800d07de0b6436c86e90dda040455a401d93de163c26d858f0fce193c32886530bf627bc170833b0b0a1d0c4db80cb0aca2dcc545800116ba1864228854d0c6a12440d2869713da0cec1308163003a0a4c2f78b1713e5007600e8a23072e12da26dc9eb13da06343f386530ca2193c3a189b701961d3c25f85310ca619443a785fb0e861b7437c84da8a632dcc54580010c321144505815d13e60a4c0df83ef0a6112de1b8855906fa287c09585ef096e052a2c7c013002a179a175c6530c8a194432789ef0e8627fc30c899715161b742c886c50f321e7c61a82eb0b1e1dfa170c9ef13321d5c1708c4a8eaf1d5c4f7479d8ca21d5e32987568f2f01446d247818f7e1f7a011c9ed09d605cc011826700a22b123bdc33b0f0113fe6c184fe8e1f00f401d870e8ed3344c4fc443b8e561eb421d475993f213e431645eb83ca27b2273cb9d13ed017602e8b4c8917032c322823a87ef0fdc273848a804727b402884eb004516c6228803313490b9644a82e4891b2464246450f87620eb461644af85a2160c25a44a78592067c0794323894e12ac257822b0446292c118823913e60b242c2874313ee240c0f689b7118615346208323105620a4280850f13ee16140f6899713dd143e14a814b0886058462a86691516117c287829513e60b244f78ce313da0fbc02881210dd1143e4f58a0b13de2b8428786eb0bd627a2287c9f307de024401085b10a1d17ae01d85ea86a727a432283528eaf205c3ac450b93f2142c55e8cde8e9f15342a285fd0bf627e23a5c58915ed199e543866687830fac064834307811d264f68051178111c64fc881108e11d1e56285148e2b34d44f985d913b6347c3e4401188a20b6401780108a5727cc1f3852a8dc3277c4fb46d1867e0e6451546b792c636d2141c9ed03120a0a251c9e90c8a128a359c7b10f6636ec4f54303860627da29ac53514f6196212dc18d16f5073612d81cc8d6326dc39888c315d62172354c2830d37158434d430189e20c0234dc33b106119de14189ec837706ec4f5466b8a022512332c7ff176919764578a6e89a3133437a89ea849f093c2ba84d1134118ee2cc888d1355179e19d84510b362b0a2ecc9d71a6a35022dfc55d14d116f602884e5063116a622885ed1aa9167e1f7809505462a7229dc5a70b7d039e07380fc8a6f049c0458124804727b40b98b4a803b008c00e87808a631b645094529901a2eea28ccc2518710e861d085a88853380c21440f781ee288a283c33b0141141640485d689c71f543c644db88c618ec33286bd08a227ac0b0874e85cf008c00e82e6882f03bc470841689471f744f440ed81de03b43fd449f903227c2244c9f7121e2aec486422593ee13ac112447793f21574200853888eb20f43e344739122043a226cc79191d111e4058622888b27e419d86e0887b048c51f443b8f9a1eaa21ac38d01ae0d9a219c33715bd10c6446842f8c2619aa1eec80b04a50efe3d98103076b181c3a3439193de1ce44cf4377811a29321afc1e902810d365b189f4868333dc29b8c108607247412242f592b21a6a11ac873100e202411a40a18c2a116c050896c85cf18541478d9085cb222443f42e3854628da141c16903ba075a11ac6b711f906ee01c81e1037508be4da89f882ef05dc4f642298f6e1bd43a64221977214044e0419393da01444f6817102ef13ac28a416d93de1ce441a415b8842128c675415589e601620a8c90f09e60a0a08ac3270f39044e02984f30a2904464a284f30a29043e43e8ab110f503fe44d864b0c8d) (q (ReplayFast.packedGroup 6 0x9b4322875b09aa0a5204cc099038627c44fc842104da0e444db847c872327cc0c48645099a0a5426a87a90c2a057c0a684410a9a17f20e1c9f1013209b4029816d849e10840c486450f66133414a836309aa020c1cd8397144a27cc30784f10f7e1374501896b0f5209243848a34813309b4029816d08d6014c0e1846b13e227cc13687b300a6152c3ce824f118606244a284f3039e183c16b8279072218540f181df01060d9c21a8c930a8614fc04c878e8a9713342ff41c38aaa27c413687b3092213044f980830c0e1c642798db318221b7445d416d93e227e44f988c30c8a05b44cb85fc82db06243d984cd052a05b426a8161073a0e641cb8a250892110c307814d0a9613c43df81c308b61c2412481ba8e3300941278189039e183c16b8279192630b41f086eb16850d8e14a854506c51a9613682f50d9a256427987190d4a183a248c4cd052a151432a849106c51e763d9816d07221b143038c108f1f0f8459245ff8caa05840b6446b83121914136805313e61b2451284d513e20a520b6c96b02da020c2ff446788ce11ac3a3475b93da0624512874489ab1ecc1b284d50a9a1d6a39fc09715691cce0ba8d748dcf0b1c4f946bf8faa1f34407444b97ba112a13ec4bd099e13444a341d384fa09fc0e94343902e262a0fac343078e07d2097c12f08611ace4548b0d0dcd1a7621083ff0f1d0d961b58a2306ca27a404183db0f66198232fc9eb097e2ada2fdc9f708021f3a2f3cbc903d516d627589ec8b13202c4d883b710f515de0f0804900d115562a7853f0a6512762e98c5912c510be01286ec874b009437643779a521e72191c7b3085d03ce20480f284a311642808c54848f098458b420b8aea09420fec5870fb907ee1ec876283cf0cf465341b993620f1c4404115822a27c20d3c4eb0e0906964b4892e812723746b940558dce34d469e404380621142004c02500121e5c4f6400f93e212f450c88b913620e92004c00909ca27b2004c0090b0a27e4007873913dd003e004858513f21f7c4f881a5102e0cfc41488c3052a003c1bb839d01ae288c4f783bf13d1003e4f880091496069c012857f0aee08ac118858513f2003c0d28817067e208c4158043097a0b243278055001216144fc89f10ace0c8a02ac09308c6257460885dd0fca22e422d80551221024e5708093051a0e32021c9f1052a12f41648421081a241c597809315e61f6c4f489ef010601f43d989ed051a0e342aa80d706d626c432f8b0700860be42c485b503ce17720d2c7df001216140c340f988a2241c505400f801e27ba021c9f1097a0b6a007c45f001216144fc822b14961f7c39c800f01f227b4272804f0a2a05d44db87d30d6a1a5c30f87510f15003e3ef80090b0a27e4007845f001a102c1158a4b004a20ac33485fb13da1394027851502ea30544f585b113e1002601281a5149e07f40fd87df13de1ccc0ff8ae1009a0b64021840b13f208b44f684e5009e2fec46181cf0a2a1ebc35987bb0012181430a820b04120e3419f80f919b6264c0dc873f13e106e632789e9160e06e434786910d3a27ac37a8a9b154506e64f48b07161e06e4333404d809a156a0d2c025034a193c3cb89ec834b00940d2879713d906960d2807913d21184012833d0fb6020c03e89f1097a27bc3d982c9052a0c1c345868d034e1f7c4f684e5033e097412385b51426338c4f54247800a1f9422e86bf182106962058025034a179c16c8451048e338c4f7424793d627b4272825d009e2fec24e82468d3b00944f885b113d9179e20689ed094e27c2193c9f1064e179a2c4c9f106560be224ec1af0f5d0b6e4f8832705220be20d3c40b0b12069c206869d13e1069e0d382db13d90ff6026812485b70b6c272849c834f12f44f8414382860ff2021c1a700851f7e4fb856702e627b225ac585081212d2361c80912ee3042055c12901550c7627981cf06390f061e086c3183a14ea3eec0c904c208ea3cac79509811d1e3a389ec8f97143c509428d851a27b23e4cbd3029d1c164f6805104c2073a0a7c705029d0a361ce839905191b8e42b86e312611f1e6b988f10e751efe27984e512990526555814916b51ede4f982d904a51df64f982ab16d51d264f682610e9118f62ae82ab0ef9074e31e87b703a514b6028852c8f5b27bc30989a712510ea619b83a914c6027422d436f86de0df432c46a9999a052c599417382e627da086c10d0d86307446e45eb8b4e36042f58c068b7b271c2de451f8efe1e644e485d30a3d157e2af89f089271aa44f642438486124a373cd590dcd1c4e6ac87128f4b355c38945d9965a17623d1cb2d1a851e7e3e485d88f3b1f246a145978b2e319a005c59700150ace1598c648f330acc633477f8566002a3b6cb1311411cee58988a68b4f2c4c63143c18b4e224a1c7c5a713650436086889285df1cec45942218e560882174c2e905dd09de2c383c0802b00541c740f3859203ca11ac23513f109c613882768ed7195c3b645658ac215923a5c2db0e951d9640b8d3284b7096c4f646d190461b421bbc82306ed11f623e89f88ec726643d147579b5e27c23a1c2c50ec9022619d80888e83266c4f441978826065a018c2cb00611bbe19e8ac287772b4c4fc4187877627e20abc18702ad03ae07589e88d8332544fc402d818a0b540d3802c8ccf199c4f445358a6a) (ReplayFast.packedGroup 6 0x1f343ea807501d20ae460884970c0e178c11e81050cc103a64fb88ad1b6621f44a782b711d2125c1e985e312be169415d856c81bf000c4f88a5904da014c26680df0312183c3a281d909e605d4074826d00a6037c0c484ab0c1d03a60df89f7031227c426683d9078e0f6c32287b30266230c40382b901d21984303850108b2088c17741bf93f2151439689f30fa606340c786570122009418a418f882632720c6c9f307de070c4f840df800627c41ec83c707b6191413687b300a6037c4fc81890c1e1d140ec84f313ee05d40c6826d00a605b44f9418d8266230c40382b901d21984303850118221af43a981ec81bf27c4266800307b22dfc1eb8a59078e0f6c0f2864504da014c2a280df0312183c3a281d909e627dc6f9872d031a27cc26e84f1031e1f4c1f781bf1016070a0dfcc1d071e309461c85970ba61f4c5ca88ed18da384c6d1810f037e1e8420341bf9bca35c469a89f113e623bc690800b071e309461c859713921cf44ed870d0e3a360c4f085d11c7e1334666810918ae071c1d08c6110ca18a463a8d73115213d46c581be8387188c6b2812108b506fe69d8d9d09fe2ffc3e4418f8a8a27c426685610bbe294428b82030412195c5ee8623061618541828309072906364fb88c3026627cc40582b90c4603a430a836481d30aec07484991a6e15b2099c8c310f625145de82b70cd1037e136805302da27ca001c00313e101de4fc88af08f901865a2896a80071ecc00180df144a01dc099854d00a6290c5838645099a0a543658ae714ee18040b0870700c2063c5098005031a0c1c6708a6513e5063e2a4854d04da1f4c0f68aed07aa27da099c36b052901de06f81dd03c2000c15d87b300ee15340998a13192600140418358826709b402987d30266150c1f98025168501de06f8a2504da014c1b3836b051e284c03b809d0fa62a844f94133811604cc1f1811a822f0a542a2836a820b16942b640df800609b402980df03121d14307810501be000c15d82b104da014c3a2860f13ee13cc46180e90ada17542f28498820b27e427989f703122c1c26682950a8a0dac082870b17e2202c315410594d61d7c3d0821b020a088c5fe4105929a251440584d281d31c2c36b40df84da014c0b689f281ab09246644099839615b2001c9f1000627e404c864504da1ecc02981bf0106041415b811707221534300833301d219a406a80df0b2a03f427c867d0c91045e029826d020a063c3a289f7056e000c4fc86f9118619a440e41058f6606fc0418105072215341ae8645099a00940e18a13000a06342f9803b019a0bcc53289f2820b06243d981bf000627e404c864504da014c3a2860f03b227dc08281db02da27ca082c8c309e613340418295004a070c113894513e6202c3d48757019a116c3308105022e219c22485110881089e25684a91432127c67f8117044d070e0418053159201dc04e85f30ce21ca20dfc1bf144a1b2a0dfc00313f21d8c136805303121d140f689f6800727c400140e981060d6c33085f311120af433882ed03861a1a030c03b08d9000e00183910a89016e4f982ab07de2ab2001c54504da014c235818f03b2016c37a82b7013212441b184c1099a0d54041805304da1d144fb860f09e622b40ec817506b619143d9806f037e03a430a86610be6000c01c806111120bb4273879310161064207829689830dac14a4297964e253a0dfc26d00a607640ba860f09e61d1408281bf052d12461ad86450f66133414a836306ca020c03780e90cc217cc44482bd0ce20bb41ab85e30d5e1ab409d875f0c2a06d408b877288d7016c04c826d00a6062430781d909e613340ed85450c8a0a541b2846b02be18543d489f288d71dcc46a8117101629720edc26d00a606240ec81750e8a27dc30784cd09e61ecc45686a503b60a5a02dc9f10f42016a21ac0b101f9070e1ab80050bc6284c357809d0d59016e0e183910a9a016c261864504da1ecc0298491010611ac21a449183860e4429f826d00a627cc272871888d70af43388c47000a284c04e802501f910d62a385f302c21b345914391944a191413687b300a60d9c1b587fd01060a3c2f98a130ce204d401280fc852f27dc1ad86450f661f543b386ab0b1a0af4540895e838709b4029816d13e5063615e8c4680df06ec51d405b8986191413687b3052a15141b1840906ca298c27e8c9b14c2020c3fc86a90be200e4036807f00de01ac67085f30ce2016a04cc09913e105b60c686c881330264322826d00a6152c21a80990c8a09b43d9805302da070c0c782b70df22eb41c886f9031e19143d98745144a135414b84c10c0e2f1c4018bb5108e27cc32385b50a550e464fb88ad0722289426a82970982181c5e38b530a010e464fb88ad0c8a183c0ec84f302ea15bc248860709ee213c428890a838705b421a864504da1ecc0298025049e070c4fb89f308d6289426a828f14260e442a6853f106a13043628607182236cc2798279185a0f843758b4288d722b40c4860f03b213cc0ba8945117611ac608454b8f7627dc14a875b09a912464568bc70a02253c46d8b5288d7181c260416d84da1ecc02984910f4205b221ac645086a289426a8294886b063413680530d9227ca04cc7a101310f5643783f307c630b204cc9f100a609b404c89f70c8a1d6c26a829487230f541b341c380a6))) (q (q (ReplayFast.packedGroup 6 0xa8c14e87cd0d622ca408e8a05056222244af409993ee27c407383ef13e501963e9805713f2191400187b313d627c437a809904da014c0128295097a02744618605030e0cfc03288c30dea224444487cd0faa172a032ca950232024435881ed08be2fbc2a6890700c902763be89f680cb014c13680fd0c8a1ecc0a58065050219a41588365073218542f7813b12bd01961ed836b0c2a019402e8ad880af026400189eb00a627c406c8585047215f41188575046e1f4c13680fd0c8a1bd414a809d052a151419d84770e8a2a940f48057135e25fc13e409d93ee277c2678959013a27cc1f7852d168602440828413080e195c18e410593e60fbc14a85450676155429c814b06de0e0c2ee811712da288c18d83db01f1036600189f1013209b402980d9033e03cc4f940d98fa627ac37a802501b22a944ac84770dc1036606c819d0332209c4f980910ed503664f586f501fa03644ef84cf052a02744f983ef0a5a2d0c04881050826101c175831c820b02444f983ef16860a542a2814b0a7204242ee8383040a195c19089ec81f3020c26e86e5150903a603c8042813b1bd44ef84cf01fa230c4f98a7302220fbc279834d0e5a2d0c307829d19ad015e14a8545067632643a2805708fe027206cc545067627dc2ae84010bf217ec116874500ae02743e182ab13e50276240869f013a01c2059c37106fa046204cc7d30c8a2234309826d00a62a5409789f104da000c4f580990c8a0cec4468a950f66184c029802501fa046416f8b430236024455c82b1160e03a4059858704622e4c5c88aeb13ee04140b240b382360ac40488645016603645948001106e03e206cc11b160e0ac4322833b111a2a5402980b301b21d9429840d985a603644fb879b14e61b9c18e412f93f2009407e8119023619fc1588758820b15341ef40f997be27da074c411082626944f940d98aba20dc3b440b38676184c3d98d0717222bac1ef89f70aba0aa204cc9f10f6619142c2819f0676223454a8053081212f401280fd0232046c04882b1013212f42048b931a3612ba04ccd090132118c57585f119f502665c880b305a228442578917078a0f3409e81948007000c446864501320cfc06c86710cfa18cc19182b106761d6206cc12f01320cfc00183371a0d02663e9812f0f66000c309805304da03a406c84a305621914446810506ae178c2d2856d013227c409987b30006184c029826d01d2036425182b10c8a223408283570bc6169407c856c826718ac4fb8a9501cd03e621b89f281d31f4c0c48003111a191413687b300a604bc54a816d13e204cc07482c713e503a607c864500062234082826d00a609ec0748d0713ee205428089df01320d4c08d8434826704cc2c38a108267000c446864501f22a540c487b30c2627c406f826d00a609ec07480d11a0e27dc09988150a02277c26788e11426183c2798bbd17220ac40128353123610c20b6c9f90a1618b466f881713ee10842a088850e8a1f3c0998a12825f1914001888d020a014c15c83dd06ae27dc2f185a5025e27cc1f7856d0e06009438382df15721b0a097c9f307de046c217409985621c2c04c411b911a19143d9812f06a503e63e980f8820b0af415d832281f303e440589f109861ecc001861301be19141368053020a0fbc4f941058236077408288f4823709b4029816d13e504160458a2d020a046a07cc9f1000603e44fb850b02f60b442c18a1082f7000c4468645152a27c426187b30c26037c02980d102f6077409987e313e505ee136805302da27ca099c26d011628b41fa8105826a245a07cc003111a191454a80e713e103a64468645152a039c4f840df8076173425140038c8a09b40298003067e037c4f880e9160216241f886851aca284c0128b4281d3037c0ee8003067e0ce419e864504da1ecc02989f1052a1334074880b1452033450e89f308a217742318c110c0e291418380970cfa04d455040e993e2000c19d833f066e2a4c07483f101cd03a60c389f681cf27cc1558aac81bf000c19e8339057e09b4029874513ee0cfc19d8186814b27c414a8b0501f1000e00180a5078e27c2052c0df00a627c405289f3101609b43e983ef1aca284c0128b42814b03a400189f107ae0f4406f8a2503be078c1ed864504da014c087887d07e21a1408289f701ce27e418f8393014a284c14e89f281cf191443e83f102660d344f9829d1426009407340e981d227e42c287b30c8a000c1ed80df13e20f441eb80e902f6202c4fc84c314b2077413680530fa627cc0c683010a8505ee0ef81e313f20c7c2618a2503ba07841368053021e21f41f8868507260294509817b038615ec53d8c2d0a8633340df80708387077c0f189f9063e1b4a0dfc57301061e52074c9f10986000c52c80df03ba014c3e980e910160ae41ee89f7031a336c415874e81d31f4c00189f107b20f5c52c83d101be28940f183db0c8a09b4087887b0f6a2a54074810513ee06fc334874f05020d9415d8098837f19143d98053056208e44af83650afe03f42a486e4820b07740f08cf511e503a6322800307b61f4c54a80df148609b402989f316d60b2412d825505461ba40728bd701cf022c63f40d981b2039a06fc0df000627c41ec83c707b6191413687b300a603a4136805302da27ca074c1890c1e1d140ec84f313ee05d445682f50fa6) (ReplayFast.packedGroup 6 0x27ac005802f13e227e4015801517ba166c084402f801627e408d8545067627cc1f78051004a2ad40488261168627ac0c4842f0aea088c01789e90c8a01bc4f8837d00561dac14a8365160e339a017c9f90a8a0cec4f58189025604b40808a1305c229ac264802f063e198a08dc00b13e627ac1f78051004a2ad44fc81890122046c4f489f113d609340158cef0ed5046e3d989f307de01440128ab5012209844f58189085e002c4fc864502362c1c0e9830113e200ac266876b17ba212c102815d122e073453681bd027e078c61e41d393e60fbc217811b160e01440128ab5012227ac0c4800b13f2088c4f8802b0551071e5d586a71751056620f815882e31bd44ad89de8277011409d824881430b3405040d593d2184c44681d3172102760228744801702744f5800b0dea27cc06a80250dd61e5a06ac09d13d61ec400586f513e627a439b8200818700c41ec833b0ed6058c3de409d8312030c0058267013a0cdc4f983e70e7219dc06a8493106218544fb85410aca230c417854d116a27c2061c09d13e6002c00d80c3038e035456b40c393e605c406141c78eea13cc250844712890276061800b13e6027401286eb0f2d027606187390016099c0c489f30df21bec334809d118615ac0b881870df21bec33486770c8a1ce424982b707e2025c5498aef178d05c64f886f90df619a43228039065a1ea414a84d10b120be206ac3e709d60aac11640c393d227cc13e40a1807613341458d2481331724460400b93e6002c04c89f700b627c204cc099136e015c4618739187e0d2c13083ef00a233e451682d10202024440e83a50bde058c4f88015008502664f489b700ae230c39c8c3f06960fbc0288cf915d61914012873f18fe27c45778295182229cc4fa8379135e0d942e48668802f27dc202872e80171ce404c800b0fa60bb431b86fb002e0b040c3401793e6009400b858703ea27c2005c2ed0c8a02644db805713d627cc00b8845012e09841f3802500a22d0c217818905da002c012858703ea27c2005c18711861ce461f8aef046a20a433584f3063a0edc00540178e7202644618057136e33e417689eb13e619140c480a10fa618dc1df82030df60a144038829142e096c4d6881d13e20f6c2a684cd052a26bc00b80a70e5a08643c340a1813226dc39c82ed0c8a27cc01283ef00a21cfc258826116862ad412389eb01421ce40c488c3136e33e406140a18312230c02b8cf90f6630fc4f8827d00de0a541c180b313ea0dac4b683db010617dc11e86a108ba00143998ada80df09841f789eb13e2133414a80a109e213740b889eb0f0e0354037417187260d94186830502e102861f781230e0a18545be80a082e32c1c45c40c380a209840e382a081330bb44f9817107ce27dc4f587390c8a062419b8099119e0efc028802504c2030c39f819305ba2bbc1e4409993d627dc39c833703120f9c2758051195e0a8421e82610e0a1d1404c85630aa6035c31683c282e30bb44fb89eb031227cc15584eb02e210844678ad5077e01441f7802504c2048c5a18b670bba27c20b8c2ed13ee19144f982ab13d61ce40b889eb04fa27ca0b8c2d30fa618dc1df82b504061bec0128001100e20a412d8b03152629e44f883db07e211bc1c5829513f605c417742d383120aac275805107de1474012826102462d0c5b385dd13e10a8627582a105a50bbe03585b085db27cc4f4827d13d50b4e1f78caf087900d619f803481db27ac01d87a6817327ac4f483cf0076133467780b901d90b46461833f0e72205c41589f313e20fbc13089b715d628b46088a73187e0a544fa837914450b0610186688007000c4e042bb93ee10042fd82ba857f01fc1b4407793f226dc03b42bd98de07aa08ecd710e3a170207dc0fb02390aee56a85ef04910ae671f84ff17a6111427742b7867618541c642b192ce254c24642a999ce1daa14bc9f307e2279c4e1427d93e200ec1ec8295019a2994670409393d6301c38d809284b719a443d424984c2009407e423793f21a4434786e2845b1dd421942278e0a136a10dce0308520cc42138c9a841f1ce44ff401793e2045c3d48614802b0cec00b8411002908260ff89eb031200942a285170ac20cec58c86590446104405382c10b61080e39a86f91381076e3958002827b04f41b541cb8f960daa0e3c46908ca1d1a0e1c1a90c5d06fe6a98712832b2c1c1b2418d841e1d720bdcbf303f105ce4cb883882db12240ba84b882cb0a542a28c9a829f0d8c0358118827b27c42668545052a14f464d86a88267010c097c3d900fe0d8a082c98d0d650156694805481cf1194234851481b3360449b400b866e298c1f4885f039e002c22d409d93ee159c0b940998e8a07842df4057902e34ca02ac7a300a9002e1d485c6800709b4029800313d6301c02b82b90fa6002a032cc571ae5002e4f889f311de19140128d351a42201c4058c1d00162e542ad852d07ba0fbc46e810d18da025c04589f71be635942cb88ed17be2ee40f589c9089a2bbc5228ab91b06360439e8e3f10e635c463a89db1b461c7405a870d13c218a44548d8b1b3a2ffc2e780651c26053c5e984ff1a7613d462b8d7280cb067c37440578fa61ecc00189eb00ae27e403280250c8a27c437a826d00a603f404c89df118618144ad895513e629cc1f7852d09e6106c1a680910f72)) (q (ReplayFast.packedGroup 6 0x1b344ac86f50e1e1de2008c04503b1003e4f889eb099a0b6c07c400b8c42080c43b40038016000c1ff89f70022003c14080030016102401287b10e72108440e882b105219a454588d31506117c26b826d120e024429689f2801f27ac007824d13ee004439c80170a16002c0018421033e17f44db854d19f229d407689f0801f27a44fb8011002e000c210881d10520efc0058003081a009400740178006002c204401180220d2c001800b13f227c44f98423084a2f5c130819f09ca0b2429683ef00a2022c04887e7005a1c14192401193f227c400889f3001627ac0cf824d029200ec5558003084610943f68a7b09ca0b240218bfb06a2081c03d893d0bba071452f401193e200444f989e90f66002c4f584c30fa60064395800313f2108c2128a7b033e139401282c9128616c419d8207027e22fc3f282268023002c4f5800313f2108c212826117ae27c409589f2801f0984005819f13e614b41f7808b01220b64374400985c6010a001c00b0236000c118800b0b0a01dc4fb84e1002e08ac395802513e6003c3e98035001627dc2708ad5001200940cf82d7002100d64f587b10dea1cda004c0090236002a004c72b001627a432287b3004a000c0cf8585044608ac118807713f227dc4cb84e115aa27c44128017116e210c1dd8035105620a428083bf0f5600243bb84511176117c40f401793ee005c21c86de801327dc0108b8f010624a461a805d11ae321c3e740038016000c00489f2801f27cc06a87b68007003c1a58003001627dc012819f04c227cc12981930ad214b2001c00b000627c425389f2802b052c4ba4003801e047c14087390016161400a822b00ae0094005800313e6202c0cf83ef019a1ba2001c00313e50056328865315161ad2001c0030016047c0078087046208ac1118057004a13940cf8b17002a1bbc38283ef00a21d242f786e9053a129416c831b015205f2043c585050226dc3d887390fa61cdc37986690d6a228c34b861f0ea2291a001c00b023e1614001800e80af021c02b89f2810f27a4007811f00161614322800280af002c25389f080071ce437a86b100060262007c0570016067c4f5800f0cbe09340f88615025a02944fb859d13e2212c04340cd87de014429b40a58016067c007865f00ae27ac12681f10c2a047c4db89f1019a029442583d9052a0afc2f8412d8016067c007865f00ae27ac12681f10c2a08c409a89f702ae27c4066808787b20b542f881e7025900464fb815709c2102c008833d130e01ec04b875d010e150459841358016067c007865f00ae27ac12681f10c2a047c4db89f1014a033442583d9067e17c4096c07f0d95005636c80150e81003e005800f13ee1df44f8412b8a5a02442d8410387a2045a007c9eb0016003c4f8825513e50356048852c801f002c1118681023e16144db89e90f6627ac00c84bf00ae1ce40cf84ab0966230c0f681870a1a33e441588290a02040c091861513e20a540388721119a0d941b5808302c22c1c4d885f7001e1b0c0c180d480af015c005811f0e72142c4fb89f317a2094a02bc00b0256002c02b8bd113e504ae4f5843713e5015e005811f0b0a167402b89f6823f27e4005858513e6002c25389f0823727c425389f280bb27ac22d8a1300b903564f580250276098454a80d501f332fc22d40d5811604d408f40a587b200ec39c865d052a247c50789fb059e01fc052405581b609ca017c3311c0d00564d88a948017002c00a847713ed005600a802f13e6035400589f9002a27cc02a802e81ab2564315880b115a0bd44f8802506960d04123846100a20fbc1308537037a0d32059c0310ed501564f8802515d60d2c123805107de09840938129025604b45168097012200c4061876b130606640b18205182217bc2ee820b0c560a7414884cf063613c426e83b3187a112a00ac9f3005e002c4f48645004a1bd437583ed048e09b402883ef168614b4048801512b222b431587bf05ea202c0de8318802b27e419d89e90dea1bac012864507da09b4296809113f227c45758015004a27c402a89f8802b1cac1f7805116860b7c08d80d5002a2ca414a854513be133c1238195052a27e42a2852d0122014412382cb0cae198c5ee854f0ab202cc32a8a7706d625b445e89b101f106566598195063a101a0cac7f905d21aa40ca82f8837b0c741518b2882370fbc02889e90c8a00943d8880b182235943038a4510ce00543308a85160e04ec4d2816308b502d610b85dc80df1c6c63b82bc805f00bc4f9800b13f227c410440558b0e04fa017c9eb0312002c4fc802f13ee15744f982ab09d60cec4b9839d073210f2017c9eb13e609f401789eb181213a43bf88ed18da273c0f2800b1c26360c5bf811b078235c460e87990e3a14ec2e98d8118ea02d42dc806f037a368c0e684f50bb23484386805513c2362c6ce8bff0b9e34ec15c41cd93d6079462b8d72837b27cc012806f027e27c2037c00b005e046c4fc85450676193c4f5818913e600942ba822313e2005414a80a706d60d944b683d1160e339c53585b103c6077c035806e827f0f9c1638c84823727a437586fb0fa6080c3d9864f0e56166448b8487111a2f1c280879b0d1a22143f58a910cda291a05cc9e913d627c401d84cd01720b1c1e788e080df0c7c1c6405d80ba29aa017c9f307de01440128ab50122) (ReplayFast.packedGroup 6 0x18944df8b530ffe20cc42940cd9a4223bc69a87990ba636d431487a51a76248c62b8c608187001413140738096002c157861102662e0444687c10b92332a024c8ef1a4202ec4ed81c10c5236d42e98c57056500de7018e050e2e16bc0d9892500920cb401b80070fa201cc0a38760816722b436689a712b227443f788f914e6205447f87e881570cac24a84830ec22e2c1d183e1028502a64f889f30156003405480b717ba0422054c9f30156003405440ab816627c2054c33b01ba2c641ec8545067601fc281837d06d902264ac842b184d006e4f9801b0826104409389f0810314640f582610199006e03b808911860cec2a2810113e627c4054812f01860f6414a87430102006c0718b1f022e2ca436784c70996202c1cb839b14e60964279827902bd022604485750afa27cc19d854513e204bc06183d9052a0124196803701c6045c26381e901ee051403440998fb222740d24089821227cc05989f080ef27dc20080ab009616640b889f3102e02242c3857d0aea149c03b89f101d6234427c8c1116220f6404c40eb82e2012c05588170b0e27c42cc80770a4e15d42be89f313ee157427d81750e62187460883b912e2223404c408993ee04a40444099801a27dc2758855055608942ae89a908f6042c3b580b71026026401b80ef01d6092c03583e1071104ce09983c082e327dc23b414183d2050430a415f8676288c1af877a815727dc4f98225015627c2059c207040a02ca094c207040a27dc094841d13e6010c4f8414b89d204ce4c08c0681b7036c1e0412993e60814103800913e103ee709886c812f2bac60885c3012d038e0f689f081bb151413440b9833e06844ef4017802e116a055c2a5024d02866b985e70f8d026e01e80ea812f2bd4194407798922f92025c9f1001627cc13080b10a5a0244006804b0c2e2c5c06e80e301561dac0b185ef05221514661404b83321daa022c199040a2e8201dc27b16222f7a016c29105e500766c88017875a0ec4501400b8006005c016800b002e27cc21b89eb097e16b4272858f0969002e00b8003003a226c327800b01a220344058849111e30dc4f8803b0696007201dc9eb099a00ec1268a1502be009420b400b802e000c00e89f10c9e0d2c3e981f313d6002c12680a1017227ca00ec003002e2ba400e89f304f900764f98201003a27cc02889eb002e000c39583f9137e2bac012807702e218ac4aa804501360fc444a8899156a1e3404b83730f0a012c35f85f5100a244c48088fb14e5026e01289bf00a2203406888830ca62efc5b9811f0ffe20cc42983ef012e2ad2022c9f304de27c200ec9f313ee13ac02881c4802f005c4f5827d13e5005e1a580450e72000c41180170136336c4f9801d01f627c416484bd064e014414a83d902962d542f78081004a04a200ec04501360a0400189f313e20a541ec873910461bd446187bb15f6062c00e81bd1326263c52b843b0faa215c2fa812d1376191c4058461163e030a093c00d0bc204ca086cd771402361c0b98991032d026e4fb805b13e101161a5804480e7113c34a8602808b098402289f3004a0332022c9f9067609840398025008901ce04d89f913e601442728545030a27e42a2809b13e601440938003021a026c11c819b034627cc57080730a5904360868534830b073c080845a824f000c4f9805101361b4c086c3ef070e28b206dc8f10a31034e09a85a281530f641b1409b869627e42a289f107b20a540548081024e0d8404d89f300a2009439440a9802e04344f8829507b21bd44fc85450f62000c3958aeb03e20d241a389f30152133c4ef880b039a2c7c041804306c2104c0b181848153005c13e80510f621cac01289f1052a0f6437a854503a62d5432a814b14ca195c0b082f309da02a406980370d52116c1b080050106036c4b586ed15220c4439181d483e32bac39589f1052a0f6437a854506c6045c097808313e607344ef84cf03e106162ee845b05f6061401e869883e3074c35481ed806e0cb417941d393e20a542098bdd05d612ea0e6c7f1174a3042094c1cd06c104364fc833b13e227e41ec8165022e000c01289f7080215741bd838106ea1f0c50f81290fe501ee08688f100f5073604d8728838b27dc2ae82ba837b0f2c4f886e704ee27ca0d3ca0903221b1c6f9418d9bd206320cbccd30b46382c4368156832b26547044191970a281a0c6cb851bf9061e6c589e483071dfc4e7417d8efe27220b9ce3d1419055e71e8550829338fc506413b9c7e1c9a09ace3f0aa104b643c83bd10f504ae06082268013195c004404b887e012a08fc66508b1046e3cd8250822b1ac44fc41058e6205ca07dc4090d3903e60d389ec81e309d413840a5814a1db2076c2c505c500c60c88196801b003401840af820a27ca052c3c10b4d0116094804501f902664fb84eb0319021e0ba81d080f7090c61c407787f2304202ec8ad12a6259c4a7405794fe085201ac70d13c500b64fc89b908e100662ab826b07ed005e00b89f304f9005e00b89eb0696000c39587b10dea00944f886cd12b21c3c4f980510032016c4f8401993ee22b403a89df0f7e0d0440587f117722e9413080830bd20f6408a80f1043e03ea00bc9f1002e27dc4f980510592137a00bc003041e27e44f9801713e202bc1648a7d051216144de401793e227cc16489eb0f62)))) (q (q (ReplayFast.packedGroup 6 0x3364fb89f100b627b2061c00313d9004600889ec803b0a3c00e40a193d61f0405040bf8b922a2203dc07b13d902ee1e88ca0816f27b40c4803717ae16c2050c6f717dd005655f8a9e800b005400280a08127186c04940b58676081c2cd8bdd0546289a03ccbb900f20a1c5dc864500f209fc31a409d9be602746fa40b3819619143eb40b193d218e4333866f0cf22c2a055cd830e3a2aba054cd830239028e0b68244813f27b4133820d023102764f6805104c20fbc0c480f90012039c479406596fe14ec0f28c9700ca333a04dc2610915025e4fc89970c4d024e306868b0c61023639889b70c1629c2004c189001102065eb8261048101fe6c1871d098901e628086ea80ef0cec2ae89ed00a209843ad8b8280e71c7442c4015980e2dfc4f48093002900460f08010809f0624163804f019e2b7201dc03b06620cb401c85768077380c70284950662126c09b803a80db040c18f40498b0a0122035c29d0da1018e035806d023101660bf829306d5015e2ed81791209015622d80630c1d01363b5804b84c2030406a40498812129a022c0c5009900a6321802880872bfc3c48520807b03240fa403b8272280a014c63f0d690056426873a801b1b1c2db400793e609f4003400b84c2041a004c1e104c20272003c00b007a0024210800713f2266439889b70685002e01e89eb000e002c4048114801700244f9804300f227c40068907000e27e401e80090842002c19f89b70d81002e0228c0709d227c462b82b3001627cc0068009008601e44648df30052001c01e89f913d600b46c1871d1ae218644778d3513b61c344f08421183a384c01d8da307b20a54690825d192e2b2400a8b1f0436012400389f9001200f421089970bf901266f285d1140205cc2d1815710da382c6698bff155e22a43148db512c61cc44db85190a1a1b043c181ea802b108453984f313f20a54016865701ca038402c851506260c3c5158731136e045430a80150a1a1bdc0a6815b088101164f88009008601e44f5842114e62ca40a9834c8053010c4f58009084229cc279825d13e6059c01e89f107b2001c4fc829500f2080439889b715d617f408a86c1188230fc57886f70c9a10ac0ad80e3066a25d414681e902d200a40e886a300a633ca01dc9f3008627c41ec803b007a27ac00484210e9629cc27980bf13e204fc2c08579000e27e457c833707b209744db8aeb0bfa0454360876315e21bdc215839b051a07a417e86a3016a087402a832a80871c744f98d71007a00242108c0709d227ac00389f90016325c39889b7108631044988de50a9a040401681151b06117c37b815b13e2348430c88ef052a0f643b180e31592315c03f821b03d60acc48388c90ba6384c6f98db51a6a30743cf86290a321c344548c6113c22abc49185b31a76043201ec00713f200f400484210e6218b201ec9f1000e002421089f90e6227dc201840513e60034021829507b2079c03f89fb159210b406b846f02d6038c649401590d61bdc4fc899710d61bc440f4009807a0024003876513f1002601e89eb13e6005400489f0802b001c01e89f9118626dc3604009800e0cfc1ec829500120b2425e80450029002600389f9067e0f6414a88c30012118c21584cf01c60052022c32d05fd00564fc88c30e6226dc4218c3f002900f64f8805b13ed00ee19b8ac8806f09840c94009800e27e44f9800900fe07ec3988afc805b27e441188c3045d006e0ab85a2800f002c003898113d5001e4f8800700ee006c3b281ff005a000401b841319a100de07489f2805b002c0038077003607fc1088aeb0096166460880370eca170c024804b0036002c003807715d62bd42cc8bdf1822161c068803d0b8607fc10889df099e27cc00687650ac200ec40d802d016e198a016c3d9005900ee02580770016001c575801b0b3230442e18bdf03fe08444ef84cf0b0e2bd44f9800d0ac209744b8803b111e00b411980b7008a1dac046816f042a044c051809f01362302024c3a719a100f63e085050b9219cc218402d93e600340ff856104ba01240b781630332055408988c1007a00b40468056805b1774016845a809327cc03c876a808b003412e8233016e1dac0b7816302aa044c22d88c1052200f42af40378016001c03b801b0eca07fc2b0825d174201140ce85ed1631001e00d80770eca27cc003819f0b0a03cc4f8400793e601dc575801b0016052c0258c971c2634d405485870afa15d46d18599013230440598de513e23484477803701760a6c04b89db04fe2054462863b13562e04443888b02661e6406685d31b6a18a40e080070e3a278c2e880eb1bca2abc5ff81910292168c09a886d1c16334c23b8df2806f00dc23b8df2800f380c70281b30936001c055403793e623bc0058077003602a42c3804b0b322bac60880b31bca02646d185750afa34d4709814b192e012413f8815118a18ec4d58b81110e222c690803701761c7460e89db01b61e642e98db50c52070406689e30ba228040a485a3026a21b47058cd317fe03ac5574049801627cc03b801b0152161c025859915d630440598de50132368c2ba857d1a6a384c0a58c9715ea170c5ef80d113be226c44b895b1b061c7401b804913c2174450081490b4604d44368e0b19a62ffc5578c1d019a146438d80b10016052c040851900e6030a075cd831136) (q (ReplayFast.packedGroup 6 0x151408e833b1a6a23bc6c188ed192e03345bf838f017613cc28489ed183a036c3cc8067019a27b413089f1069a0a7427983ef15d627a431c880b182206dc23085710c3e181c5948867004e1c1454281750d36141c33c85411615019e0338189034206640ce8b29180e21ac5eb8113004214ec6f28c5700de348407785bd01b236d44ed8ca90c522b34039406793da098413c854513e200f419d829513d218e4382860f0162020c04989b1022e019c30a80e900be04ba05dc9e9001a1f044f9808713f227c401e80bf008235c46d184771be6151408e833b1a6a0a541f788ef019a2bac31c871d1b06325c5bf838f14e6202c40488071822348469384610ae2187c3038867150a198411e86910d2619e438b80bb001a27cc04389f9067611dc1f789e90f82033404c89f112b2038c18189ed129a0ab438089fd0642291c19782b10f1902ee6f28085180e0f043cc817d0d72276c2dd85d11402040c2d181350216334c5ff80ab115218a46da849d04be02542b08663018a0ff2058c54506760d8c4b683d701d1024e542867b10f9021e4f880cd15d602644f4863911861cc44db83b519f230fc60889ed14e6098402884f312ce024408a8669007a03344db873113d22bec549812d132619ec344868310ae1e343c0871f010e1e2a048c9e90f8218e42eb85c90cea03da034c9d30109011e279830280830cec4f4863913e2024c05e839f1362045a00dc11301b900364f889eb001a37944f98d35008203344fc876513d2230c4db873119f223f461f8c9713da07945bf8c0907820e3c3cc8c1d0a7603bc6da871d1b0635c40be85b90e2a16ec0c488ef0c7223b40538da30ba2348431488a901562ffc00d8bd51b0e35a45668ca918ae0362020c9f113d627cc01583ef001a133414a89e90c720cec2a2811d0226063c0428bd7171e024404189ed04c201443eb812504ae1a4c18385f7161e29944d88ce0801b2dfc1c78c0907821e640be89eb11da325c06689f1012e0cec12789ed04c206240f2806913e634d402383ef00a2307429d80ef1b6a16e438a804113d627b40f28b7f18120f041c78799019a27c404b804713e60fbc60e853b01de05f464b8db50b721c546f988ef1a6a06240348da304c2133414a871d1b0623b44058d511a42124c3148c6d01e2356c6548acd021a02ac5ff85cf001a27ac4f884cd052a202c6a88809019a025c015811d0b36062419d89b7184e19a443384630dba02c43b58bd7160e0084007400d801a2f546c380eb00ca1dc2020c06d008213cc1a681230e0a183c13c829d0c2a116c0ef81e31282153c18f832b017501065bf8c0907820e3c3cc80ef1b6a37cc4f888ef1b460cec06688ad052a27a431c871d1b06253c69088df0c52091407882ad13fa31b46ad8ca9159a04340558bff0b9e00345ea8d871ad235c40688041052d01b6066809713e200ac08e859b00a20fbc0c482610a8a093c19d88ad0eca26dc06484f3069a048c382860f053a185428381df03c601b2064c33b129e237c122858d02ea16843c382410a362db2023c55d008d01a61308587019226140fe89d3040a2c72023c9f3049e0cec4848069008d03ee44d89e90c7227c41a4833f0bc2195c0dc8a2881ef05ec33340a793e227ac2668295078e0b1c45a8869014e210205fc0cd15d627a431c888d017e18ea079c0ab01f5029e12b80a680af195c02b4073915203cc2e88d69006a01cc6c3848317fe0eac07b40fb97fe03ea097c4cb05e5041e08e833b0b0e04fc4e687c481f7334c081810b026a168a00dc0fb031a37cc0d386c7003502b612f8045015901fe6f2871d1b0601fc08340ad83fe2f7405641298842230c4fc81ff19a104060da877281ef2f54006c00d01ed03ee07a8a090202168c0ab810b178a03ea093c10b01562e1a07bcde501ed022e2c38b9080ab27b413089f114e627cc27988270a120d340258b1701160a74594870500a90476208834f0e85046e6698191003504660668aeb13d2223409880bf17bd041e6c3810682270814103876a820f2f5407bc18d034e040c07b85a280370404085801a81ef04d408580fb0d8e37cc56340a98e3a2f545638d831ae202a40578989032a02ac4b28cd301a7282407d80f6806b06fc6b4803500e6034a071c9a301c503de08380f70b4500d638e8034821b0ddc0df8d351599034e2e88bff01a5003607a8a090206168c09a810b0019034e6698191021a042c069405787e2015a01bc9ed033200da06dc38f01b627b207dce0d01f50436705813a8217382c07d41099a561e8a083ce1310b5040e70981488203384c0b940f79c261aea079c1c1030d03c60e089e081df360446c40eb9aa635e2074c14113d900a643a802881bb03744fc40e79796046a061c221018501a62be8068807b161c01e407b80f6307443285eb13da24dc47880a4810b00ac266818f08a101a613280f0801300244f6404793e600ac15280850c7a2e0c1f782ab164211441ce8397073605642ee845b03ee011c01c8069063604dc26c401993e6242412789ed0032035205bc2a5016d038e44889571275038614a8545099a063c01585e081af161c608880d17c22c4422c87ef08ea16aa06ac9f3054a27b400480b704c2062427580510692030401080f90256183c2ee828f053e143c0ef82c3155a0f9424240cf8c862e5a05fc0bf13d1) (ReplayFast.packedGroup 6 0xf40c4824f04c227a406689bf1a16190c2a289f1052a043c44689b102ca00ba008c01103b234e40d48772805f27b4685890b0c8605d4087851503b226c427881ca802f062401689bf10162024608802f0c462f7c36e820701820084007856f0cb634e40804013819a001401689e91772004c4f58aeb1822005c4628a72802f27a40028bb9019a00b4006801313d62bac60887c1080215144f8829513da09842e18bdf08be1724067869900a6115422b84530a2a06642f0876f0a65004e00489f2801b27b4066800513d22ee44df88ad001a27ac0508aeb17be30445d687ff16a6004c00b89f100b627b200bc0cd12b222b413080b9004e05d448788e4802727a40028bb9019a00344f580a117be2564289400d800a041400680cd115a27b413089bf1042201c3ff8b5311ca11dc051400d93da06240028105019a22b401689f1002e13cc09189f300560034529803900260d2400e400d819a001401689f313e200ac4f68261097204144e9800c802f0334002802d0a8a27c414a89ed0312093c456826113d22ee44df80410b0e15f402189f30056005c4f880cd000a27a45dc8041008627cc015802d14a626fc4048c11005e0c5c1a480c111c631740418b8e802f253c46f83170b1a035c0988175021e004401881d7136217840ee81df03c6059400b836a8073098401c4043819a0014016800913e501064f88295000a041406688ad13da098401689e9177226fc4e9847713e600ac5ee802f0082195c2f08451054e028c46f894e808327c426680cd02ba00c4490858a80532f7432b8028805f2f7440588091822342c23182ad005317845fb401d89e627c41a682a3053a04ac228400d93e20d3415183850b361144072852e801327b402889f1005606241278261019a24241528037016e03e4004846702ee1d140408bd70bc2008422d845703be078c2be801c800b03344f889e9001a00a40228c57019a00bc4568de513e227cc01e8da31b06325c0948b7f071e307406d87990ba636d428f88ed001a2e54014842101da151414a89ed00960214603853b008632a42ec88ef0e3a31b40028ccf021203c42e888c31a6a35b40df80ab008201fa022c9f9012e04544618731136e0a5422f88090dee033c3208c3f13e629cc4f68053099e13cc1a6826100960a8c2288b29117a009c072844280831dc4075402f93e600a40068b9511da325c4f88b7f005e32a44f68c1d0096011401789f3001a27b40258c9711da32a45ca8c5716fe307406d89ed07de0cec4f48a8f00f631b45d58ba9038e1e24658859f13fa1a6c3508b29055a0102022c2950a8a04740428c070a76315c021cb7f183a036c4f4807b05e20362020c0470e0900be4f9833b001a2e544768c9718ae00bc4f68261009600e40208c57005e010c4f98de513e200f46d18d83192e2dfc1c782b3183a036c2de89631b6a1764477871d1a6a263407885d11ada06fc055807f0ee203aa021c02f16fe0e3c62b82b313e227cc01e8da311de0cec4f48029001a2e5438e8d8311da325c06687e10f5a27b460e8d7104c2012c06d85bd12c636d42ec85bb08ee37cc01c8d35015e02ac5ff85cf1402040c2d18135021603d45ea8d871ad235b4020cccf000a31b42b080450cc500e623b833b019a27c4266802b0cc62f743b5854100620574033402f98ae27c44f9803d1b460fbc19d80cd00522bac0068b9511da325c3b282951a6a00e46f28545023a00bc23080c118220152017c08513da0984028805b165204846f9802f18da02542b08045015a252c2d4857d0aea07a40b781d6805f35c45bf838f0566301c1e089631b6a02bc0558bff19a6307438e8d8313e223bc2de89db0b7617440028ccf1ada35a46c38bd501522b1c021802f01a500e65758088800b30745bf8c070a7600144f64029801a2e544768c97019a2dfc4f58c09078201044fc88c30e6226dc47e89f307de315c0148ca9014a2a3c5e4878918da097c035828308b500a64f889eb13e60fbc02089f9019a26dc461873111fa025c61f829519f21d946b88de516fe0e3c60483c10f32003438e8d83192e27a42de89631b6a17642dd89ed013a01440c48121007234d44c686b3015616cc08d8bff1b4600a4053403993d627c426680cd13d2120c198860d0f2200e40f081bb04ae0182020c9f113d627cc0158041067600340668295099a04742a2847713da0984025804d010a2f74331803102ba22b42a0806782ea2484051858d055a0d32020c9f113d600344f9802b052a13342a2804113e200ac00680cd184e20ac4f68077009a34640364041831e01344f6401b93f20cec01589d3003500364f889f3001a021c4fc803d1b4611dc6f98545023a0cec69a829511de27a43e086390e3a360c4768c97019a2dfc1c780bf1ae2010403388ad02523794636818300e62dfc1c788ed019a019c0948c6d030622b46f289e9001a1f044f9808713f227c401e80bf008235c46d184771be6151408e8d35052a23bc57586390e3a360c64b8c111a4211842b886070d720214433823d13b6301c38b85bb078217443cc849d140236d408186290b4622a4037407381221e6c2308607010a024c6908c0713621ae41e08c9b13b61e6424e84830b7636d42e88629140222a4079406f824e04d2033c9e9001a1f044f9808713f227c401e80bf008235c46d184771be6))) (q (q (ReplayFast.packedGroup 6 0x54005834b0dea009411481db019e2f7c3cd800100a9002e0028003001200544f489ed17720334016864513e227ac266818913e60a542a2818f00161be437d8501000200345d689e913da1cac066802d0c8a27c400980ff01f6013c16380b5005e041a006c26100a2003400089f1018e0d141e3892b07d61144008814e801b043c32389b107e2003401985e108a2018c0fc400b8006033401680090a8a27c414a89eb13e627a4002872b13da062426680150c8a1ecc3a6800b04da00ac028803d01c2043c00b89b108220e9c5ee87a9001a166c279860f025606ac02c400b93e227ac4f980050006002400a89e90c8a223408782c700f214a41f887b30c26037c4f68189099a0094005842f05ee003a00ac9e913da2ee406689bf005a27c44058809100e30444f98bdf0f36030c07380250dba27ac1368161099a06244e5802b00a20a542a28a550caa03843b9841117ba05342cd80210bba18bc0a8856e8027192c43b401193d21ecc4f8861301be003614a84cd19d2283a004c9e9000a1ecc07180cd0c8a000c4f689f30e562ee403a8c1100ba0144004810f1112003437d80ff0c8e0fc444c801113d227b4002872b000609845dc80cd00ea0024322800d0df6191c1f885010ffe03fc4568c11023e27cc0288cf713d606244df80230146236c012851309e6027a008c0250f420052006c9e900062ee4066800500ea30443228009021e22244f989ed00a21cac4568cf713d6062402e89bf0f66038c01689f104c236cc21d874d0222093c4b48a81140a138c0ba899d122620ec4878019121215f406a400993e6000c066802d007a27c2001c005000627b2002c0cd000a00b419d8005019a26fc016800d0022004c00d80cd13e227a4410880717c20fc44fa889b000200244f58abb13e600f42a28295004e032c02a402793d2201c13f828701162e9c4d8837b06d5006e4f48005019a00b400880131042201c4f889f3007a151414a89ed1526226c00d8199033a013200dc0cd13e2208440389e915260fc44fa889b13e6142427989ed04c200b40e78029004e032c04d80fd1686006a013c80713d209fc1438b91174e26c41bd836a8037081402b400993e227cc01e850909e6151414a89ed04c227a40c48009024601a40e7860f17c200d413084b902ea27c414a8545099a063c4f980e10a120fc444d89f502420ab45098489053218bc5eb81a90fad004e4f880cd000a00b400889f3007a14244b484f3001a151414a89ed04c227a45dc89bf00261f0457585c317be1724608813108be11cc00d803106920cfc1a385e117ba0b945948037117a1a64013860f0caa05d426784cb0e221c94247892509120ab44fa8609007100c64f880cd000a00b400989e917722f7c22f8aeb182227cc2a289ed012200c40cc804c80630334008801313d200145dc802d006227c4279850913da15d42be811915d630444f9803d0262043c4d882950a8a0dac13081cf01d100e61f281ee806327a40668005005a00444f98bb900262bac6088131001a15145ef809109e6142422f811913e2170c01e8545052a27b406689df021e133c4d8816506d600c40cc804c8063151414a89ed04c2073c30780290bba2f74179805f0d51007607b89e8803727b41308189099a183c0d681b10caa1f5c0608bdc802727c40668005005a00444f984f3001a151414a89ed13d606242668123005603840c7801314a60072009c9ed13d6033401689f3001213cc0c4812304c2142430789e91772004c01889f1003500d64f884cd0a1227a4446880d186e21ec44180cb01660fc40d489f5168636143b94031819a098425c817513e227cc01680e1099a00f42848545052a26fc4f4876510460fbc54989f511360ab409084891426072414c852500d1004e4f8829513d61514266818f13da098427980cd0a12062430789f301c200ac0918abb1016202460889391a4e08fc32a841117ba166c5eb80210fae06bc0074011819a004440388c5002629cc4f5402f809a0dfc44d81b9022d004e4f680cd000a00b40088001001a06244df88c500261ffc48581750b421f5c12b86db122a20844038b53075e09fc14389e914e6144c4a286fd07f61bfc43186d50fee25842918593082a184c3aa401193d20014066801113d62bac0988bb9182227c401689f3007a00bc08c810f067626c406688c308420014016854513e20a54299837f06d500be066800513d200444f58bb915d630445394029840e030411d4011819a0014016800d0a8a27c414a89e9177213340c780110842231c3cd8c110262117c2f089f3007a005e087888d136204f2008c9f1001a0a540668005005a1514266818f13da0624009826113d22ee44df88ed13e600f401580e100a2005c00880cd000a27a45dc89ed001a27c414a8013099a00b42a289f30056038400b803d031e208c549889b0099004601782ad0052081c060865b14e600c44f689f1049e0a542a284cd031e00ac1568029040e0304070802104c2274c2be803b18ae062432d8051007a379460e80110e5a00e469a8c9716fe0e3c06d879912c636d40f28c090a760364654898d13e223bc2de89db052a20fc6048da313e223bc6f989e9152600fc1f8889b1ae2023c01a8c6d00ca35b201cc1230386183a018c58d02ea1b7428a81d9026206bc0c0810e805f27b402889f101c2) (ReplayFast.packedGroup 3 0x25c4fc89b713da1cc427284bd118630fc25b82ad00a2098459a8253121e33e4360800b052a06dc4f4802b000a007c23c839d0242331464d80710c72023449389b100fa200422e86670b8a2772004c9eb0dd20024090400d93de27cc00189f900020fbc4f882c913da033427288c30e6226dc67c819f036e1d2438282131061002e4f780cd000627e44db873119bd00264f487c1019a000c4fc83b50e6226dc31c88c30012045404c8aeb0dee181461f8cf90b920074348868f046e2a6c4b385908013264c35b4005852a34e417387f50881000e00089f113da01244f9400193de03344f48005000600243958bb913da)) (q (ReplayFast.packedGroup 1 0x27b2001c0cd000627e44db89f1000227cc16489ed00a20fbc4f78731033e098414a88c3001633e461f8009001a27bc0668003000227cc1f789f10592) (ReplayFast.packedGroup 0 0x4f78001000e27b2000c0cd000227bc0168002800300044f889f30092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800500000804000000000000000002000a000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800500000804000000000000000002000a000000810000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800500000804000000000000000002000a000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 85, 87, 101, 174, 183, 204, 206, 219, 235, 250] 0x40008000800500000804000000000000000002000a000000810000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j8.mp hpred)
