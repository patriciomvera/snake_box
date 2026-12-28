import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1021fc3783f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x103e00260)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xd0d9a244)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x137e684ce)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb0d5a2b2)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11ae2e26e)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x129822)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x14f69728c)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x14224447889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1348b8)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12681c)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x142e7e4fa)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x11e80c)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12a64d276)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xf7de825a)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x15deb4566)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 49 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1622bc1882f)) (.fork (leaf 0x19626c45883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x109e0c264)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xd7da8248)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13d673282)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xb8d6a236)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x122e3e272)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x12b8a6)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x156ea6290)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3ac578ab)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x114621440)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xe35bf37c)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14968b514)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x120810)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x132e5e27c)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xfedf625e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x164ec2582)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(prev h 51 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xf616c1d81b)) (.fork (leaf 0x15224444809) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x106e06262)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xd45a1246)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13ae6e280)) (leaf 0x1ee39c63867)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xb4d62234)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11ee36270)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x12a8a4)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x152e9e28e)) (leaf 0x1fa3d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2644a893) (leaf 0x2bd))) (.fork (.fork (leaf 0xa212422809) (leaf 0x111e1c268)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xe0dba24c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x144858)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x11f80e)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13d84a)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1616bb574)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xb215c2a853)) (.fork (leaf 0x19a2744888d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10ce12266)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdbdb024a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x140e7a284)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xbdd742e6)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xae15429813) (leaf 0x126645274)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xf3de0258)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x15a6ad292)) (leaf 0x2023e47b8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba36c6a8d3)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11762726c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xe65c5250)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14c691520)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x121892)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x134e624c2)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1308b0)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x1696cb29a)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 3 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 19 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 48 5 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 15 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14622c41803) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x105603262)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xd259d338)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1408d0)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb2d5e2ba)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x138840)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xea5cd252)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x150e9a28c)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1a626c49883) (leaf 0x2b5))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x110e1a268)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xdfdb824c)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xce19431823) (leaf 0x144e82502)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xc357f2fc)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12c651278)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x12e82c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x15eeb656a)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 45 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 13 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 35 4 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xda19426845)) (.fork (leaf 0x19a2744688b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10ae0e264)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd9dac248)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13ee76282)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbbd702de)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x124e42274)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf1ddc256)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1498e2)) (leaf 0x1f23dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea3946a8c5)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x115623444)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xe45c1380)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x14b68f28a)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0xcad8e240)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x133e604be)) (leaf 0x1e639c71863))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xffdf825e)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x165ec4586)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 18 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 14 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 44 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [115, 121, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 51 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15a29416825)) (.fork (leaf 0x1922a444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1328b4)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xd5da4346)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13be70280)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xb6d66234)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1398c2)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xee5d5254)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x148860)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de39c578a7)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xd216424809) (leaf 0x11361f26a)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe25bd24e)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x148689510)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0xc758723e)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13065927a)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xfcdf225c)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x105175) (leaf 0x1626bd578)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 14 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(bitC h 57 0 2 (by decide)),(prev h 50 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023e440879)) (.fork (leaf 0x15e2444788b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x10de14266)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xdcdb224a)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x141e7c4f6)) (leaf 0x1da3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xbfd782ee)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x128649276)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf5de4258)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x14a8e4)) (leaf 0x2023fc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1d239c728e3)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xba14426845) (leaf 0x118e2a26c)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xe75c7250)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14d693524)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xced96242)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x136e664ca)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x102dfe260)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x10617b) (leaf 0x16c6d129c)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 44 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 23 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(bitC h 60 0 2 (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xee15c1b817)) (.fork (leaf 0x2022043c861) (leaf 0x150870))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x131832)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xd1d9c244)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1386694d0)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xb1d5c2b6)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11be3026e)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe95cb252)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14fe9828c)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2d44e895)) (.fork (leaf 0x16224446889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x110619268)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xdf5b724c)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x144681286)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc2d7e23c)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13c8c8)) (leaf 0x10d1df))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xf8dea25a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x15e6b5568)) (leaf 0x4f01e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 45 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 13 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 42 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 5 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 35 1 (by decide))⟩,(bitC h 46 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 49 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x20230440841)) (.fork (leaf 0x13a2444688b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x10a60d264)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd8daa248)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13de744e6)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xb9d6c236)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13a844)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf0dda256)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x157ea8290)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3cc5a8b3)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xb613425843) (leaf 0x114e22442)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xe3dc037e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x149e8c516)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xc9d8c240)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13365f4bc)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xff5f725e)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1656c3584)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 2 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 18 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 14 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 51 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14227c1081f)) (.fork (leaf 0x15226444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10760740c)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xd55a3246)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13b66f280)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xb5d64234)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11fe38270)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xed5d3254)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x153ea028e)) (leaf 0x1fa3d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da394568a5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x63e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13583a)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x12781e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xd219431845) (leaf 0x147e88288)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xc658523e)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12f65727a)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xfbdf03de)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x161ebc576)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 24 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 31 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(finish h)⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2744680d) (leaf 0x15687c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x10d613266)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xdc5b124a)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x14167b4f4)) (leaf 0x1de3b4758cb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x11d88a)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13b846)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf4de2258)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x15b6af292)) (leaf 0x2023f4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be36c6b8d3)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x117e2826c)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe6dc6250)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14ce92522)) (leaf 0x1fe3bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xcdd94242)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13666527e)) (leaf 0x1ea3b472865))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1025fd260)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x14e86c)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 19 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 48 7 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 23 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14624c41803) (leaf 0x151872))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x105e04406)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x123816)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13a66d280)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x11a804)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11de34270)) (leaf 0x1be36c6585b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xeb5cf252)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1478de)) (leaf 0x1f23d4798d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x14227c4e89b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2b9))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11161b268)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe05b924c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd619431823) (leaf 0x145e84286)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xc4581300)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12d653278)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xfadee25c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x160eba296)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 16 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 13 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 5 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(inc h 21 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xbe15c27847)) (.fork (leaf 0x19a2b44688b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1338b6)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12589a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x142854)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbcd722e2)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x125643484)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x12c828)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x159eac292)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba36c668cb)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1368bc)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1288a0)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x14be9051e)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xcbd9031e)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1346614c0)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1005f93f0)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x168eca29a)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 3 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 44 4 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 7 7 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x13623445883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x10960b264)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x124818)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x141852)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xb7d68236)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x121e3c272)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xeedd63aa)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x155ea4290)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3ac568ab)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x113e2043e)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe2dbe37a)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x148e8a512)) (leaf 0x1da3ac5686d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0xc7d8830e)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13165b27a)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x12f82e)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x14c8e8)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 32 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 47 3 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 14 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023fc4087f)) (.fork (leaf 0x15e27c4788b) (leaf 0x15787e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x10e615428)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xdd5b324a)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x14267d4f8)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xc0d7a2f2)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12964b276)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x12d8aa)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x15d6b3564)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de3ac738e3)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1378be)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xe7dc8250)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1468dc)) (leaf 0x1ee3cc698b3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x122814)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1376674cc)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1035ff260)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x14f86e)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 49 4 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [123, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(inc h 23 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13e25c0f817)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x103e003fe)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xd159b244)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13866927e)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xb155b2b4)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11b62f26e)) (leaf 0x1be3746d8cb))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1298a2)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14f69752c)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x14224446889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x10fe18268)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xdedb624c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1438d6)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x11e88c)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13c848)) (leaf 0x3bc3f8700df1ac3384f05e))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xf85e925a)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x15e6b5294)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 45 4 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 20 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x154878))) (.fork (.fork (leaf 0xc611421803) (leaf 0x109e0c416)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xd85a9248)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13de74282)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xb956b236)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12363f272)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xf05d9256)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1576a7290)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5a8b3)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xe3dc024e)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x149e8c288)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x120890)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13365f27c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xfedf63ea)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x106a0b) (leaf 0x1656c3298)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 2 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 18 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1422741081d)) (.fork (leaf 0x19224444809) (leaf 0x152874))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x107607262)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xd4da2246)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x13ae6e4da)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb5563234)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11f637270)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xecdd2254)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x15369f28e)) (leaf 0x1fa3d4798d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2744a893) (leaf 0x2bf))) (.fork (.fork (leaf 0xb212422809) (leaf 0x111e1c436)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe0dba372)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x1448d8)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x11f88e)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x13d8ca)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xfbdf025c)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x161ebc296)) (leaf 0x72064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 31 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x20238440861)) (.fork (leaf 0x19a2b44e88d) (leaf 0x185703604))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10ce12422)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xdbdb035e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x14167b284)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x11d80a)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x126e46274)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf45e1258)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x15aeae292)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11762744c)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe65c5388)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x14ce9228a)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xcd593242)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13f8ce)) (leaf 0x1ea3a4728a5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x101dfc260)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x1696cb594)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 19 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 48 6 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 8 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13a26c0e81b)) (.fork (leaf 0x18622c41803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x105e04262)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xd2d9e33a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x139e6c280)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb355f2bc)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xde14427847) (leaf 0x1388c0)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xeadce252)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14785e)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1a62cc49883) (leaf 0x2b7))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x110e1a432)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xdfdb836e)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xd619431843) (leaf 0x145683286)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xc3d802fe)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12ce52278)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x12e8ac)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14b866)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 16 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 5 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xea1942a845)) (.fork (leaf 0x13a2344580d) (leaf 0x15587a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10ae0e41a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x12581a)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13f677282)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xbc5712e0)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x125643274)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xf25dd256)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1596ab292)) (leaf 0x1fe3dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee39c6b8c7)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13683c)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x128820)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x14be9028a)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xcb58f240)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13466127c)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xffdf83ee)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14d86a)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 3 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 18 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 48 3 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x11e23445883) (leaf 0x153876))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x108e0a264)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xd65a5348)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13be704de)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x11b806)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12163b272)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xee5d53a8)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1488e0)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1622bc568ab)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x113e2026a)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xe2dbe24e)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x148e8a288)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xc758730c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x130e5a27a)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xfcdf23e2)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x14c868)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2023f44087d)) (.fork (leaf 0x15e27c4888f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x10e615266)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xdcdb2362)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x14267d284)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xc05792f0)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x128e4a276)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12d82a)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x15d6b3294)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3ac728e3)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xda1742884d) (leaf 0x13783e)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xe75c738c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14685c)) (leaf 0x1ee3d4798b3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xcf597242)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13766727e)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x102dfe3fa)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x16ced229c)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 49 4 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 23 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x4207c0e81b)) (.fork (leaf 0x12622c41803) (leaf 0x1508f0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1318b2)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xd1d9c336)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x140850)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xb255d2b8)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11c63126e)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xe9dcc252)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x15069928c)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3544e895)) (.fork (leaf 0x340580a012223846010) (leaf 0x2b3))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x110619430)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xdf5b736c)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xce19431843) (leaf 0x144e82286)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xc357f23c)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12be50278)) (leaf 0x2023846f8dd))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xf95eb25a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x15eeb6294)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 45 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 13 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 35 3 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0xba15426845)) (.fork (leaf 0x15a2744688b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x10a60d418)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd95ab248)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13e675282)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xba56d236)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13a8c4)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf15db256)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x149862)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da394668c5)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xd613425843) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xe45c124e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14585a)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xca58d240)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x133e6027c)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xff5f73ec)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x165ec4298)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 2 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 18 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 14 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xda19416825)) (.fork (leaf 0x19226444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x132834)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd5da4246)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x13b66f4dc)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb6565234)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x139842)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xeddd4254)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1546a128e)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3945a8a5)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xd214424809) (leaf 0x1358ba)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x12789e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xea19431825) (leaf 0x148689288)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xc6d8623e)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12fe5827a)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xfc5f13e0)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x1626bd296)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 50 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023c440871)) (.fork (leaf 0x19a2744680d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10d613424)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xdc5b1360)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x141e7c284)) (leaf 0x1da3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xbf57723a)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13b8c6)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf55e3258)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14a864)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ee3cc6b8d3)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11862926c)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe6dc638a)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14d69328a)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xce595242)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x136e6627e)) (leaf 0x1da39462865))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1025fd3f8)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x104a07) (leaf 0x14e8ec)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 15 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 38 4 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 23 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x18624c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x106605262)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x123896)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x13a66d4d8)) (leaf 0x1ee39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xb4561234)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11e635270)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x12a824)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x15269d28e)) (leaf 0x1f23d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x13a2644a893) (leaf 0x2bb))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11161b434)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xe05b9370)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x146685286)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xc4d82302)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12de54278)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x1616bb296)) (leaf 0x6704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 46 3 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xa213c2684b)) (.fork (leaf 0x15a2744888d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xca15422843) (leaf 0x10c611266)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xdb5af24a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1428d4)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xbd5732e4)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xae15429843) (leaf 0x125e44274)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12c8a8)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x159eac556)) (leaf 0x2023e47b8f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac668cb)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x116e2626c)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe5dc4250)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x14c69128a)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x121812)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x134e6227c)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x130830)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x168eca592)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 3 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 48 4 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 15 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1622b41882d)) (.fork (leaf 0x19623445883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x10960b414)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x124898)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1418d2)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xb8569236)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12263d272)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x12b826)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x1566a5290)) (leaf 0x1ea3cc5a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec578ab)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11462126a)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xe35bf24e)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14968b288)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xc8589310)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13e8cc)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xfe5f525e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x164ec2298)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 51 5 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e27c4780f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x134838)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xdd5b3364)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x142e7e284)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xc157b2f4)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x129e4c276)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xf75e725a)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x15deb4294)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee3cc738e3)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11a62d26e)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xe7dc838e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14ee9628c)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x122894)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x137e6827e)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x1035ff3fc)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14f8ee)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 4 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 49 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 45 3 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(prev h 23 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c6af4e038faa165c4328d5f0dca1e22700cd490cc619c46b14dff84ce35726fec5070dce13ca6fdc57110b215aa6fcc60f1bef1c8c37e4d498fa2197c6a486629beb1f2c04381b307c21ba43bf4df3853e0a946b04df1988a31526d6cdad154537be6d68aa09bdb36b454f4deb9b5a2a726f4cdad153536166c289b89bcf36144db4de59b0a26d26f1cd85136537866c289b09b07360c4d54ddf9b0626a26eecd83134d376e6c189a49bb3360c4d14d819b0226326ebcd81131537566c089889ba736044c34dd19b0226126e7cda512f937366c789269b97363c4924dc99b1e248a6e3cd8f124137166cd89049b2b365447a4dc39b2a23ca6cbcd9711cd362e6cb88e49b3f235c6cf8d8b119137066cf88c49b7f1f040274dbd8476184c3e94dbb8f8a021c19e80f09b730adc6ae4db78a0a15ba6dac4d909b61f826d9c0f50f8936c655a8ab71b5f092c3e74dad952e35ac54c4dab931e14044c84c758f8a03c463a80f69b531bac3768d5e98ff09fc63f82869b4f23f447f8cff88be1f226c3c0890f9536064c08d691305360e4cf8509134136464c78819132136364dd89bd1b13055429387c69b0b26b46b889ae9b27123405c87cc9b4725b44b58813128133f64aa80e712ad36966d2896712aa255c6cc8da51b3a363c4b38cfd122e249c49c8da51b1e366c4b38cfd12d225344a78941126a24946d189149b3324ac407892c99fb255c4aa890d1006243a6d2cda519fa363c4948d9d123636644858d9511f6364c6c28d891b1a36446c18d8118a631444454d819b0222626c1cd83114d36466c888b09b1b363445f4d899b12233a6c2cd8511bd364e6c988ec99fb363c6ce8d9b1b2a365c49e893f125624b4493891712322434487890711ea239c67e8d8b1b0e231c46488c3116e33fc45a4cfd91ae234446980eb19f936966c78d9d1b3625444a989411b4224e449389191b47241447e87ff11fd36864a0892b101624b26cfcd9f1166359445a4d9f9b0e22da67ec4bf0f89363e48e8d6f123d36766cd8d991211366e6cd8d9d1b1e362c6c388d911b6234c46388c9118622dc67e88b49b3b365c4744d9b9b2a23da6cccd991b2e364c4754d999b2a23e26cbc8e11ada238a6cac8ef1ace23c26c9cd851b1e23726c2cd891b0a23326c4cd8d1b1222f26c6cd911b1a22ba6c8cd911b26314462788889b27360444b4d919b0622926c7cd851b16232a6c2cd891b0a22ea6c4cd8d1b1222b26c6cd8d1b1e313c62688869b1f360444a4d8d9b06228a6c5cd851b0e22e26c2cd891b0a22aa6c4cd891b16313462588849b1736044494d899b0622826c3cd851152361c6c48c49188e22026c4cd81111d361e6c1889c9b0b36146c38c4b1892220a6c3cd811121361644f8d838f82226a6c0c7bd111935fe004883d001535f6004883b001535ee0048839001535e60048837001535de0048833001535d60048825001535ce00287f1000d35c600287ef000d35be00287ed000d35b600287eb000d35ae00087e9000535a600087e70005359e00087e50005359600087e30005358e3e187bf0fb935863e087bd0fb5357e3df87c30fb135763de87c10fad356e3dc800a9ab31ed40054d578f62002a6aac7af0015354e364800a9aa31b1c0054d4f8c56001a6a6c629000d352e31380069a9318940034d478c46001a6a2c621000d350e30f80069a8318740034d3f8c36001a69ec5fd000534ee2fd80029a7317e40014d378bee000a69ac5f3001534ce28d80069a6314640034d2f8a2e001a696c515000d34ae28980069a5314440034d278a1e001a692c50d000d348e28580069a4313c40014d1f88ea001a68ec473000d346e23880069a3311bc0034d1788da001a68ac46b000d344e23480069a23119c0034d0f88ca001a686c44b0005342e22480029a1311140034d078886001a682c441000d340e21080029a03107c0014cff883a000a67ec41b000533ee0038419000933e60038417000933de0038415000933d60038413000933ce0038411000933c6001840f000133be001840d000133b6001840b000133ae0018409000133a600184070001339e004840500153396200800899c70ff40044ce187f6002266fc3e7001133761f2800899b70f3c0044cd9879a002266bc2590009335612b800499a709540024cd184a60012667c251000933361278004999709340024cc9844e0002663c225000133161118000998708840004cc1843a002265fc21b001132f610c80089977050c0024cb98282001265bc13f000932d609e8004996704ec0024cb182720012657c137000932b609a8004995704cc0024ca982620012653c1170001329608a80009947044c0004ca18222000264fc09d0009327604d8004993702640024c99812e001264bc095000932560498004992702440024c91811e0012647c08d000932360458004991701b40004c8980d60002643c0690001321603280049907018c0024c8180c2001263fc05f000931f602e800498f7016c0024c7980b2001263bc057000931d602a800498e7014c0024c71804e0002637c025000131b60028023000d31ae0028021000d31a6002801f000d319e002801d000d3196002801b000d318e0028019000d318600080170005317e00080150005317600080130005316e000801100053166000800f0005315e000800d0005) (q (ReplayFast.packedGroup 6 0x3a7a7b3c16d0f8d3d9613882771ab93d8e2e8845d09513d86349886d0d313d7e4f7857b13e13d761d583b90ee23952716ce2d0fa53d6e1a68d5c9eb335fc1f784029eaf03dc3e24f558ae636da7a9cdfb1a4615dc6b14f518cea19ec3f04f4f8f9e0a4414a823d190635827a6c7711e971d14437873c9e373c6c46a4d959b2a257a724ce4918313d267248c169e8f36544b04da79b4e2402784cf0912213d163e58087042a3c327a1cbfd0ee62ffa7a0cb07054e2c2279fcd6f08b619fc23b4f3d8d623a6434a86331abd3cee34a8d391d693ce663a8d609e6f09fc66782809e6b16240d08d631e6735cc6b04f3194fa363c53d4f2f949e28b451a4f2d8cee1f82795c6ad0d4e098413f4f298bd21712793c3c90f9d3c9614387f305053c8e3e88e110fa20ab418e82ce9e431e543c787e09b3f1f4c3cd879f0fa208dc1af4dcf87be3c3267ec3c702960e826d0c52b0a62357a6c7c5ed0f9a083c3e54d9d8f9a07d47424d9b852e1f3a6d2c53f0a82357a6e5cd650845373629d85351abd36063e485b510ae16c26c1c64b0c8e357a6c2c2ef05d61f7a6c8c69710e21a4a78ecf1d1b2236146c18dd7133a36046e68dcb1b4a366c6ce8d8f12fa25ac4bf892b1b4233f4496896d093e23fa67ec905123233f4496892b12da25ac486890f01ca12c43e24cfd924e2454492893b129a33f44b14dcb9b9624d46e78da3129137366e78da31b9a25344b28da512fd36466c689c69e3b276c4ec8f1d139236444e54f1d9bae26646ef8de71b2f36344e24dd79bae365c6ca89651e3a37344a74d9792f636544af895512ae25e44b6881512d5365678e894b1292368478fcdc912613c766e48dcb126d37266e48f1d1e3e36546cb8f1b1b3d3c7e6d389029e3b3c244894f1b9e361f14469843f11a13c6e4688ea711a53c665448d7515153c5e5618d7315893c56568863b15a53c465c58e6117193c4e7898f110fa62fd43b38bf69e271f1c5fa83bb17ed3c465fa83b917ed39267248c151d9a304a724c7d31c921f526e2cc351afa30da787cc3d1afe30fa6e6cdcb127637347848d9d122d372e6e58f0f1b4e3712787cf09122936364dd8d8d0f9a150c4de4f0d83661f2a785c7c90f3213fc2d64f09921a361c4874f0792d625b427384e11ac53c166b78d609e07090c13882289e031f543248ec89dff10bc2aa4efd8a0a15b277ccd6b04ca3be277dc7590e7d3be611682289def16cc3e44ef597b60e0c5ee4ef388f6109c2114ef18a12361c0d94d118f8a3444777c47908f6357a776c7c90f3616ba775c7d30dfe21a43804ee98b561f22773c1a30fbd348e2b38d230ad53b963e581b9036602046b081c3037a1f7a771c0811ac13b865a88b531cea19f43e84edf8faa08b411587d30fa21e5c32887809ab3177c6ac8e369dbb1f543bf88730f0d36e615a8db89db706ec3e54ed98e7e21843a34ed78bd2131276ac7d50f5a1b743bf4ccd85ba33341714ed38f8e054c1d8816e9da31b5436b8d5e9d9f15443e34d899b1214bc3e64ecd8f4a1f22688c7c5098e3444765c4d11ac53b1e1438c7f0fa60d941af8cd51d8d3b263cb86cd0f113b1e65a8d609d8b0e941d787de9d870c8c35684aa9d831f340d2816107e6082c0f14ebf825a06ca75ec37706f2358275dc0a70152357275cc7d10cc621a43324d118f8a131c68884c49d6f37cc1404eb58cbe1f42759c6fb0fa53ac63ad87550eba1f4c11b827e9d5f138c27287e09d5b1c94390871f0e46358c26e84df0fc13aae5ed872717b93aa633c867f1ac53a9e02687ce9d4b197424e86929d4728fc0e58a409d4313a427587e09c4f19747134e9f8f9a14a42cd85c69d3b18b46af4e998cb63a6274dcc1b07c2307274cc62d0d293a5e23f869e9d2b121432e86949c93304c60a8e490f3a1f42749c56f108615b2748c6e10dbe357a747c2950f9d3a063608e809d1b27d45054e8b89a6135472e4e8981f21f12743c6670fa13a160f287cc9d070e1c3ef4e818be21eea73fc5070e2539f63d68e050e2d39ee6878d17099139e66028d79180d39de41181e49ceb2d441798b529ce72f6c5ee87310e66358a738c0fb0f8939be3e2880101e939b629287429cd72cac59f4e69973235dc5cd4e65983e3992733c7cf078e0a526bdcd7b185139966bd8c269ca339443e84e638e421c7c3f04e61867e1f3a72fc51f0a0e386272ec7ab0f521f8272dc4c91086132a72cc7ab0bde1eea694c7c70aa234a42a74e578e2a21fc38c4e558a5a1d12729c47908993946165882b0599393e2ba85790fc139365ed837b17b9392e3e3855d0ac21542724cc1307aa30526bdcc231af63092723c59d0b36357a722c6310d2d38f632c8e3c9c8712142524e418dba1d1a685cd0b1abd38fe29287489c7b195c6af4e3b9a3634ac6b14e398ace216c2b44e37894a21342514e358f8e153c42d854c9c670d8441583629c6328fc0e08a409c5f175470e4e2d8c221e5c37d4e2b83ce1f32700ce010fa138a60f187cc9c4f196c6af4e2585321f3a711cd7b07d138863e6821103d9387e0f687cc9c3b1ac424584a49c37098c12e8d5c9bff09b46ff4e199ad2165c27a84f29c2f1f542cb8e158f361e02709cd6909ea14ac2794e1185e20bb46b04e0f85de0f6c1704e0d8f2a1da43db4e0b8faa1e3c3d48e069c131e6c3cf82c69c0f1e1c3ea4e058dca) (ReplayFast.packedGroup 6 0x1b6c6af504f8d5a0cb43e84e0d8d5e35f42ee8e0ca09b2eec5e8504b97762f326d3cbad1702369a7ffcb5716d540065998b46a0072c345914f159e2a2bda803cae315ed3c5e5718afca00b401478b4f199e323c5a6f5ca4514b537a65228a609bcb28745184f31943a28da6e8cdd1141536366c689e6a017273c4f350159b1a2782809c9cf13c13c467889013202a2eba788cf111779404e8088da720262e0a808d00f20222db2807d00d201e2d62806d009201a2d22804d00920162cd2804cdb120122c926d8cdb11e622c3a6d8cf151b622be278acf15200a37946f48aac9e2b3c545725005a00a37ac8038a72a00b3c6c8028a5c9e373c6c8018a469e373c6c8008a329e373c6c7ff8a1e9e37374478d8a0c9ba337646e889f69bb336346ec89e29b1b37846c689d0a093316462b8d65008e386c01450479cc21b0a822cd67014e01cc0d3806e9e6b16040cc8f349ca719642298d670b32118c7294e498f6613ba6e2c3e307b13c4e1f180789b930fdc0284dd79bae3722784cdd712b63c2478989729bc3375c6f08dc512b939e673c8e48a0334064724504397ae2fa2820cbd917cd40fe5eb8be6a07b2ed45e4503b976a2f1a81ccb771b1540de5a78b64a06b2d3c5b1503396562d02818cb03163140be5828b18a05b2c1458d502b9ba62bba6d6ca671b5940a65348daca04f28ec5285025947a294a811ca131451408650a8a2a9e3b3c74501501f9e3a28026e4c95b1bc1375e6eb8dc91265375e49789469be330b46f84dd5985637c26efcc2d1861379e6158c30a03b40744f54d97a03a27a278ed01d1e3a27b26f1cde313a5407680e8d971bce377c6ea8dd7133540766f189d6a037378c4ea4df1985e37c26bdcc211af539266088e489e93303c7a44e7997e639e280ccbf11cf137065f78dc0a02f2fb46e04f11a02a2eaa6c5cb891b15370e5c38dc29cd32e147348f11172539a67348ba0a02b404c80a8b7f1e222e3a80ace691739404e5b4901196aa403e5a2900d9662402e590900996163cc657a8db19e2a2b826e9cab31ba5376e5588dda9bbb2abc6ee4f179556379278acde91e2a3c5c5548db115713c5e78b8ac69e2b3c5456a4dad94f236b26f7ca771bdd37b653a8dec9e3329c46f54de9a00e37a478c8a6f1e6229fa78ccf191519401e52c90059486400e517900194363ffe5048f1b93e637464ef8dd99b1a27326f0c9711e1136367898d8d1bc237644c9896f1ba136366c689be9e2725646e2c92f1285371e4618dc69e1f23046e34df19be23c3c6e28c3a9e1f3c3c6214df19be23c4c6e28c389e273c3c6204e799cf2300c7898bfa9cf339e46054dc19b8230047898bf89b8339e46044d8b9b163c445cb4d8b9cd22e926e1cdc31e222e526e1ce691745369e6d38f111721369e7348b9e9ba7374c6d38db11581369e78b8ace9ba73c5456e4ddb9bb6374c6d88abe9ba73c5c5664ddb9e2a2b6a6eecddd1bb636c455e4ddb9e2e2b2a6eecf1515b137966f28ddd1b622aea6eecf171591379678a8ad69b5b36b46f28f31150d379678c8a949bdf37bc6f28f311509379678c8a929bdb37b46f28f311505379678c8a909bd737ac6f28f311501379678c8a8e9bc7378c6f28dd5132e37726f1cd8d13853c267848de31bb6374c4ca4f099b1a27026e3cdc71e12369c6e18d8b1b823c6a7fec5030f913fee36d84f70b2e3eb2796cb5116a63b847964ff98f9a054c6ce4efd8ae63bf27fbcd7d0f6d3c0e6b58f029feb35a41a4811f02313bfe3e385771dfd367e3cc8d9e9de735947794ead9ace02140374ec99d921f52757c71f0e423abc7564ff39ad608b41a382289d03359c03982b100dd35fe6bf8e809fe3359c7294e599afe39627f7c74f0ed61d0a6fecd691bf93fb6253884709593fae34a88510d3933563e485b5109216ca667c7d3199e33541b04e6f9cde3a2273dce7b0f8938ce71987d29cbf1b9c72f4fe98b621f227f3c5af0f9135d66ba85f49fcb0b1c3e84fe39ad617fa6bccd790ef13f8637e87d29fbf35f41ff4fdd8b8e1f327edc6610fa13f666b582289faf198c3e84fd59ada111a7e9c35f0fa53f466b481189f9f0b143e84fcd85921f427e5c2cb0fa13f2616787d09aef35dc1a14fc7859a1f427e2cd710a393f0e6b3806e9f8335940144fbf9ae6096a7dec3650fa53eee1ae87d29f730d843e94fb782ea1f1a7dac16f0f8d3ece6b680669f6305c43e34faf82e61f1a7d6cd6909e53eae0db87ca9f5306d43e54fa79aea087a7d2c1b90f953e8e14987ce9f431bfc3e94f9f8e021f4a7cec5530f8d3e6e2a787c69f331c0c3e94f979afa1eda7cac29b0f9d3e4e14887ce9f231e0c3ea4f8f8f0e1f527c6cd7f0f753e2e3bf87d49f1316b43e44f878df21f4a7c2c7890fa93e0e3c287d49f031e043ea4f7f81e61f127bec0f10f893dee0f487cc9ef307ac3e64f7789921f127bacd6708993dce26687c49ee313143e24f6f898e1f127b6c5c90f9936666bf84029e3f0df41bf87de9e8f1f542cf85a50f0137566ea8f4712ea368c4b5896d12ee135c3e2895712b6251478f892b1b2624b26cac92b093624b27a3cf471b2a255c4aa8d991b2a25547a38f6d1e3e251c4978dc71e12369c6e18d8b1e36370446087f5118536664a089451b323c7a7b6c92b014a24b27b5c20b03dd3da63e685c710be172a74fc7cd0baa))) (q (ReplayFast.packedGroup 6 0x35c46b14dbd8fa21e6c6de4e878fa23a1c7ed50398f9a122c7b4514fa29e40e2787cf0f229e369a788cdc71e1e453c8a890d71e222f42734d14f1cd1406e6e3901a9e33435c78c4ddda1ae377278dcdc722a23c6c5304ddba1ae376a815d0d72055365e6e38d969bc7371c6f14d8da2a2371c6c6501d9b8e4072804d15121ae371c8048b46a00b454486b8dc720093c568a88dc721ae3c52806d15121ae371c8064db1a2a2371c86b8db1164540568a88dc7202940668a88dc71e36296a6e8cdc722a237426eccdc722a237626f0cdc722a237826ebcdc722a2375a811d01f2045408680f90209e873d0c80c4e799e8639e26e0cf431b81405e7a19016a07b3c3c81e503b9e1e40ea6e1d14f1b85362e8a78b791b1546ae7878bb0a3533c3c5d951a78906121c6af51a58d763e5a8d1c483090e36a28d0cd5d1b72091c16e519f8ba2461263ecf6718fa3eba8cec15902b63572794cf290f99466e3e68f791022387a8ccc47b0a76372a8cbc7d11abe460c3038eb4a32b11ec29d9090a32705840b18d5ca323164c3e687cb0412456c4088f78a30f109c21587c7075a461a797cf2f142e28828c7c74b0ea21f82767c6811f093bfe3e38eff085e15dc767518d8b7a16ec6b1518ba2c235dc3ef51898f8e07d48c3c1531ecd46162f485390b99460e32786511abd33468be8cd11ac13b3e42a8ecea3031f441568e111ca144863559120a2ff00bc68d517d85ea0bec3ef517b854a00d4142517984ca09ac6ae517787be1f2a8bac2d105a63c328b9c96d09ae25aa87ec7d1165e39d487e51718d9a41c47cf516fa0a2454c6af516d8f9a05748b5c2091ef145a68a88dc71bb23d7c74651678d56122434a51658da63e128b1c7cd03ea054c70f516185420a8c3ef515f9be608fc7ca515d8d4e1a528adc5930f9606a41048e1ea2b335ec7a48e652299455e3ad90caa2ab39847c94f1d8ea61d1a8a5c5cf0f91454e3e987970c163aca80fcdc7203e454c4ee8dab22963c728a9cd971e3936ae87989c89e1f2e9c3718ba89b8f263c6e3898f13223c3c6d587c89e1f048c3e34dc78fa63ff44c85151a2a2371c21a8f0ea2a31f1c787803d1b8d453e5be911516f545366198df0a297378c80e50e38f9a028410890e2a29302840a8912aa28f054c8a2c3c10741450e24a843d210d45067af89caa27f00fc0158fc0a0c7060c831513da1ea42546b0513b892a10f46e551398c0244de30a8fe29a8b351438d5135863e0c62899c6091d6544c605780ad0d2944be124833305cd44b624884951abd44ae0239129805a3f02893c4d1086242ec892c845094d448e26984d50fc136f63e88dbd2243117475a4e87908e3a1a88fc3c3074144763ad8e3ea2371d9488c4e358f8e1d8c27f8e34a2330ee43e9511789a617642564d2b9f1234ac7f450c18f92176c8605115865a1ae43e8511380623f02888c0852089443e2b985050ad135166a28712a21b1f340fa81531c55442e3cb87d0a21332e46b050d38f9a082486951078ae6358a882c6031fc5440e5e78bdea1ff0ed487f4e2387a2388a880c23704f943fe1e98fdea1fb2cdc784cb4b16b5368e3e48fe710a63fa26ebcdd71b463c2287dc7990f9143760fa90dd0f9143e65738afaa1ef1f1c0a390eea1eb1f4403a82f11ca143ce4f7818b13e143c65a882ff16a543be3e38d6120b600cc84b50ed977e2f3a875cde71ba934664f7858913e1343e6d782e6a1d31bac8744ea996a23aa45a94d159a2a343c7eb4d1f9a3e34647eb50e98c0e3f8a873c27504de3572872c1a5034e3572871c7cd03ea051c71550e193de16044f850c986ea432286fc1f903e61f7a86ec4ff0f8d3eb67d68d5ea1b71f141088f7ca1b32d345af50d7954a428c55350d58f9a0844869c15d1c514346024906499b333643ef50cf89ee357a684cf9b1a123e72866c74f0eb21f82865cda10e7d3e363ba8f8ca1930dcc3ef50c784161f12862c51f0a46357a861ca211469430627c8f88a17f114c7ba50bd8f9a38a440d8f7aa17710c426884aaa1731f4c3a986cb210542de1d68cfca16b1f4430887a31d6942ce2318f74a1630ef41d050af8d6e10cc856c45d0bb61292855c7cb07be04bc7a250a98f8a02dc1058f7c9d9b1e9c76687d0a14f3e2468c8ef6a14b133c22b84a8a1071f4c8389082a14736f411c87d0a1431a943598e62a13f0ec401c827ea13b357c8478dcaa1371d343a350998b9e14842e650978f8e3ed440b8fb6a12b1f4411a82ed1f913cde3e38f3720b63ed2849c16102c636e2848c4291b95423e29b85331abd42360a78d5c9ee3361c0438f70a11737ec2bc85751cb9422668e8d1f1ae9421e2168dca9eef0d241a38d5c9a370a0441482849a27344c68d8f76a10b116426784a8a1071f4c7cc8f9f0c1a420627e8d62a0ff3e7c6a58eb2a0fb1b3c3688d5ea0f718247f150798b9e14b42e650778fa2116c7f48d1f1fad41d61f08f8aa0e706340c88e10a0e31c8c3928d62a0df1e647c04f238fa21f4c11b8fd31f7a32d4791506d8f963e944028edaa0d73b347c050698a5a1d543a44f5b86963d6a833c22b1fb1419601680ab02923f02831c1211f5d41860189056a0bf08bc7ec505d82563f4282dc183030e358282cc0b7066e0c6282bc237076e09fa766cecd07aa1f4a82ac7d50f2e1b4c7c05053805e057c7e050518db2) (q (ReplayFast.packedGroup 6 0x4b663e2833718e94b5e18e823718fd4a0e3e4879b0bb6165c94152d596762f8c5a68bd316be49fc90552d39396402c3e389f913f643cc4ee9012a5a31f3405681f51cef1f3473b8e2aa59f1f443568fd6a1630e9c85852cd9ad643943e552cba552389c3494ea7887e3a9c3e252c9807a372a963c2b30c921f42962c60f1d0d4b0e19087de9da3460c76852c188b2133c25552bf869e0d4493c52bd9ae23b2a95dc18f0326384295cc6530d7e1a4a875c7d11cea2cbc78b8b1716522cec5a68b5f24fe482c5e98be31cf235ec8758e651e9237045ef8bcf177e496487e8b2716223d043e752b78ee238fa95ac7cd1d0a20347bc50cb8eaa432a812d025145a28e2959c7d30f323aca958c6390e7d429e3e48799214d345e2538d170949377662d8c611b72090c19982dca3531f144aa8d951bad3ce63e28db9066e333479c514fa29e46a26c5cd8b235140ee6c5903a9bdb37b46ee4d979b2e27f281ed01d13fd46a68d4903ca55f46a45e24dd39cd22d5c5b850119e1e435c8a88dc72021376e6ed90d71ba62bc2956cddb15d946ae6ed8aea9cd339a48d54dc396ea370a93cc0bb24f13cb673a87d11d52161c2c18f2ca557364c24087c4a553364c24d87c4a54f17843e452a59b2612643e2527599e649d2925c61524953b466788ed0a54733b46748639247544763b886dd22394a867b28d5d1eb6417a8b8d1710fa545be8b787d2a33f11f48cf5077a0ee1f22942c6b7250949be678926ea3ef3b348fb51b3876246ca8a1c5232285418e83187c6a2cb45943ea512b813e44aa86ec1f503f643747cd50e98c5e43a2829c26d20a537e66fc87d2a53f3b341eb51958c6a4652894c04522513bce21e8ef2a167195485951e18716478294ec34b055e08bc7815225a44a1f3294dc1a701760adc75650ff865243fa94cc347056a091c77c529799fe1ef403b500ba036402a7abc7c500fa3d5a897c2ad225d494e3058668a51b18c494692529db7142476d929584161f2a949c6390c6e357a948c7ad1f093a263e28e89101a3dfa947ce951b514a361da83b30fbd4a2e3cd8f82a5130d3c1a88d5ca50f164c7c0528588ba18443d18668a50713d47c45281885e358a93fcb731b8549f63ea86ed1c2d348e3b88d22a4eb49d43e9527b80923f0293cc0bd1ab949de219843504fd49d683884fd1fc149ce76e86dd0fa9465621e9194a4e310f48cc9091085609fa8ccc43d233149be67686430c323b42936d161050d49ae3d08f96a47348e43e95269884a372a933c339063134466af8d8f0416082421e8dcd1a463442932c0b101663572931d14f207544a604f8149225149866ec8dd11d1a43cc4ee525f87624584909525d8d561a62738c7c51eae1fe4738525b96b649668d58b6f1cd1495e08284d70f894956254883f0955441e2bb9106a4a718ec14391610f9d494682786ab0fa208dc7e7524f9a62358a926c96d12d604148b987c4a48f2c1c9238b08a49741f43028fe29da33b443058fe2a4932c2458382a90f9d491e15587ce9fff3ffc7875245a3b63a763198e9ca4873aac5e78bb9177d3b3676687c8a48314d43b886e10e8948fe3e2820b1ead48f60a681511ab948ee3b88dcd0e7948e627f87551d65334e6698d60a46f28d452451d9891e476291ac69d109e1a4a890c79b224148ce89087d0a4631f4c3cc8f98a45f36a431b8fe2a45b3a8c71887dea4571f4c3cc9170a453058c62b826d005e4872913c02f04fd48967bc88091c51488e36690710e353d8632986bf1ec148863e78d9b105a3a3a72dce5b0f89417e12182af20bd48662ed9218a2bb19248ae521f84560a2290ecd5d1d763f0290dc523084e372a90cc6b10866129a741c6490d561a52779c5231de53afe3e583df1d7d4836058920c9deb2f6c5ee8ef51d05485e51f918d148148563e381f51f69484e1418827050148461d58eb6a41f066c0cf87de9a7b34f428087c6a41b020c7e151e18712358439891e0a3ef1e6c8fb520ba3522f0a904c8271f95481e22c8d62a40b1f4411a91faa4073df44038f7e9ffb1f4c7fe8f86a403361c7ba51ff85c620b417051fd847a35828fdc7d11f921ff47e651f9846a358287dc12b1e19343e30c8d0ea3ef1f448fb823721f61f4a8fbc7d106563f228fac04b1ccd47be8f787d2a3e736bc12491f18e3a216438b4e6f808239ba8f4c7c7076247a28f7cfe110aa3e628f6cd6d05f235828f5c5930f9147a601c8f66a3cf00d475bc2611d6d47963cd8f88a3c7021c3e551e19ada358a8efd1bf0f9547763e982371d8d476e24591d98d621a528ebc32b213d41ee316907aa3ab0cac8dd51d38ee24746318911ca39f363c8e787caa2671f4c6af90512265473e0438f0c9a17342c3e44e2f886638ba8e6c14f1fa2384409287caa3971b343d6878a9f631f1c69e8fb09a17164c7854d3d82463ff43e951c7a38e31d46668d609a07340c69e8d0aa167124485951c983521f2a8e3c7c501fe01fc7ab51c58f9a0fcc056910ca3870e8c8585135855a02b41999134a38327bc4f88199034235828dfc33d010e0b72765c4cf1d9538263cc8e09237b08dc3e951bb846e0eac13f51b99ece32c47da51b78d621a5a8dac2af048e419a8d9c7c707561f4c27f87671f3546c63e384ff0eaa3e6a8d7c5e921313a060428e80a35b12042544da78fa23f3c4188fe49fb7) (ReplayFast.packedGroup 6 0x1dc46a2523fa54e343432d8d210f9a1f1410587cf0ca60cf404381530762098432487d1258e472485e8e1f1b7648fc1f783eb197e3a9c9c0803d0852484c1468e0f22c14e062448d0d0cb612943428dcd1b954dfe08f8e32a207370492c9102a6fb122435886330d2d4dee01e84a49e4f1f1c0a983b104c235cc9bbc1f126ee14246548d451be63c9c7ca537984c245843ef83bd1f294dde3e3820103e241b40de8cc11ac200dc7da5375877a36129b9c7c726de0cf4043815307624dcc13083bd05463e529b9d3731db61dc46a253738f8e32cc65b81bd1f5e07dc6c25371995e32ec836536f876233e467a91f3048641c439892650fa60d3408f82371f714db611b82869a9b343432d8d210f924c042c987cd0b2e19243e591c91a7e35343e787d1253a0eac11b82611ae61dc49498d4523a214242448ef324361f147538087067a082c76d8e891b76326c64192651ac205841a68cb31fa14c468008ffe9a4348ec3b892931a4235126a6c7d30e4647ba8c4c2e5100a0b9a888c7c7222246243e4811f260235949504d419a8235348f84df79bee1f4a6c9ca3f038a29029b4c5930f9a02b40a381f522b5353e0e48a171482288491b4f459b2a47245028d731e8a3a344f789f11ebe20843e389dd238249346e889551a9e4da46c9536b8f9a082c05b90bc9b271dc46a28d211b254da63e3819d03464da43ea819d03464daa9b4c7cb0f8e1f4c39191f11b5e185c3e487cf067a01f43ea93690b261f340fb93110faa4b1c7c25311a63e0b941ee917c9a9f156c2ac8d44a6d71f242c9936b0f99350e6a18d4f23e14dae3ea936b0cb63e129b5c7cb0faa33e467a936b23e241c43988f8526224db42c987c8a6db4b1c0a9820b075a47249b683ad016202cc7ad8e33023e4a843e7536d9c3e05943e48e3326020d2c1a68d6526d947ae0a9820b23920fcc05b91eb1c514db66ae807124194dae3ea8daf0c2e1f3c19e936b258e3e129b5c07d263e0b941ee917d03ee1f249b4c07d23921f542c987cd0416054c7bc83ef07d645f47c292c705c94d9e10580a122c5399e3e683f3261d3e363608f8c9e8b4b7c6f0901313ba1f547a28daf0f9e0cf40258e670ee24a8c6a28f851a42389a733c7cf078e09847c94f45a5be378480989dd0ee21f3c67c8cf523e241c43e987cb1a8a1424690855f1b260cf47a24d938e7a364c9494f458faa08548e4906d1e8a0f6c1ee8087009608548e483c704c20eac7338f9305b61f242c987cd02ba060465b8cc11be6458464d8c9707d603f490683a101663d6a96fcd950f8a25548b98dd89b2734347c24de19bc23656495892d1b2a364c3e24d4b944628d49274d3f9a7e352c8f851c9a3924b7c3e653659b063faa985c08726154d8e8d58afea6c318bc31a8d5ea6bf357404282dca6bb163c2c88d5e9bc337846eb917312ad450e3199142a6b749e4199931ca6b31c64435871aa6af428c11b9120990731ec6418282a51f12ac2549255007a4a9c7b352c386364b0a8b3d167251d3f6e17c86791fb54d4e04387caa3f347e470893531ac14d5612483df237d3da63e685d11ed14d4e75e8fbea6a3021c9a3534f9bda292452f534d8f8e00dc7da8c8118ee3dfa9a5c2af1ab94d266528f0ca68f0b7441882dea68b1f3410581f51c3e1f248e48e14a6774cec7c553418d564d02890d1210fa14d0e08f8fd29fcb3f9464c8fc8a6831174334533f8fa2117499e4ff5825a3fd2734d01d1cd2371c86b9151201e2dc26f6d01d1bd9404680e90109e33407478c4defa03a37ba814d01d205136b680e8dac9e2b407478a4db1a03a36c290ed0e724394cf63e8879b1d694cee4328f84a6731f446b08e1104623f1a99bc47f0d621a7a99acebf034a1f2a7edcfdb1ac14cce67f8f750b321f22998c5390bd215aa997c32b0fa14cb67ad83ab074132a66558ca91f5d4a0e3e4845d25054cae3e682091c514ca605a80451f814c9e3e29325810e48fa991c2b30c9a1f42990d2e120fe34cc6b14c8b825e0dc2644cc8919160b7298fc2e719260b7298ec31d055a0c6298dce271ad24a827d8c4f51f6138563ea86491c29436e3e2804b21b54c6682786b123754c5e3e3803923114c562e885cca627413c191832b0d2a4c4632487d0a31b46343e4530f8f9a45b440490d29f3b27bc2c689f0a49f292c50b8de49a1334249278f9ca61b1c4c43c8714a5df2f6c5ee873325dd38067e98d3d9a7a1f227dec7c908aa16647c45207a40e1f426e4cdc9018546be2c991ae995b1f2c1058fab195a3c3265accb51f79481e9038e00a58b1f4433792c4a617082c786530999363eaa983c07d1ce14c1631886a71fd5366e3e78f950ff2366a981c74d0eda1d22980c5970b32357a881cbbf22054bfe3e783cb00963e4a8aec63122b94bf686390bca5f71dc41c68744a5f33b347c752f787720eec3e987550f8d4b06960883f21094bd626e84e31ce5407653692a714d540f681e901d25e6279280ed01d13f94bce4f789f110422772978cb1f163a0acc32687d0a5df2f6c8f08bdca5db176c7c452eb8f921e647c45091890e4242974c7c90b261e6c22e8d3d0ba23e227c3cf8710f23aca973c03d1a020a0c1dd83b10e7d4b967668f8ea5c718c436587710ea61d22895c15722554b863e98fe110ce3e7a96fc5950f914b760c481850fbd4b6e3a3885d0e79)))) (q (q (ReplayFast.packedGroup 6 0x4b0e2b3843d1abe43a41439115063a4b0a732d11704fd45f635b9196a22f11743cd82871be600f4145911705be0bfc8be8fd71d0e35f435a8d370c161f847328e56a5874b0c17e8fd69913322416e93b3835e3f429d8c393071a4e7a6bdc31d1a91403e92a84ab086e3d9a761c03d1d85371e2cb8599232d38ee85883c526f638ea8a8d1952601435e3e681f104023de2787cf15200539a6395872f0fc148ce3059232a4c300c47e0828f050539963958fb89e933d247324e3ba5860a1a9bdc3c522c1365624587d50f921e6c6ca86b70ba2457422e859307260e341cb83950c9218c434f8d811f1239849bd85391fba073c0fa931d1c754dee3ea92e90f9217446ca845d0c6214e435b838d07321dc49bd875b0dba1d226cac7c908ba17443ea85930f360e4c1c683970d5619246c08f89271a3a0c39d8e14a71b4e342528e3b1a420c7413f537b9ece47a49bd4c899fb232246ae4d459a8a365493052f1a5e235146ca8e68a0234bc46ca8d45202140769788d951a8a407478790d722a2371c8078b6aa2d335146ca91689e234bc46a28d95203a3c42801d2f120053c6e6ca8d451e3540ce97890329cd74bc47354d8d9b2a3632804d2f11b2a351480e90089e2b36546a28f14a01b4bc46a28d95203a403280acd95202940666ca8d45203137466ca8d451ba137666ca8dd89baf36546eb4e8d9a8a3a32811cd452045407e6a2901f142628aa74dce9b1af5399674d8e64a75f4bc459353ad9a8a28429d5cd45141d4ea69788b28a74f34842a58f66a73f1b743d68f851d923b347e953a5a74a4e7c14353a58d6e10dc25250b58d6e42d27f4c287222a4e349bd82829b0336047f453a39d9612ba9d0cd4926e54e7e88a937a9c77352471d53598a0a34cc9ac539d8a0a1c949ac539ba58649b29ccc6ab09161a529cbc03120914e5603e8f7ea727445413f5391823e3f4266ac031016a41227f4cfe919aa3b34700532980624ca29c7c6ab1a9134b60928fd09a4b141469287191a5a3ba266ec48b0b9934966928d330e3133667dc8cd91fa633747dc538d8646427a9c5d2a71ced36c66a292f11b2a2bcc6d851599d3639e48ac5331887616249984ffd9a7a3f8443d8ffca7131d54296873ea70f4bdc7da53859c221f429c1c7d50c924152959c4f725654dde64f93769e9b1b747a6538181421f143ea87c90b26467a6f4cde91bd94dd63e380391d9d43ae3ea8799250d4016417827ca6ef398435f82de9d9f1f1c08f8f71876e3d9a9bcd3230c923f1a793c7530da61cfa9bfccb320d9440e1db827ca5171f54324928aa1ef418c87b4e9b9d361f2a8fad1f50f9d4aee3ea86dd1f1d41ce83992bb1b094c6684785e90b9945363ea8ecd20d621fc7c150fd89522104256537d83921f2a71dc5a71ec612946838e3aa6e73e2471d8fe8a6df047c82e4d45940a47245034e0f945a28e4797523f81a639c2817cc811ac137de1dd8df69e8b00dc152921299eb00dc75b4d3f9a7e1f526a1d20b17a53506690827ea44f0cac9134df7876e4082888c5391e9940863e987231f3142360ab908c9a9b37ac78c52119ac200d49084d21886a00f43e35045810a0ac482250ff83ee43fa686c7cd0416499485e4d3f9f0a1f2c69f8d0d258e192432d87d11a421f242c987cd0f9e35343e383b120424c5c01c8d3d222237da810cd4d1396378c81e87cb2392281450890211a1a196c69087c7076235043e493010f9e0984516859314ae1f342cb86531686192459787d1258e2c746068b091a862d4c69f8c1d19f233d47398bcb128212246f092d3141e289c7a290251472352c6d68f2f14ca297c6f78ded1bb64ab48178e6b206a48fc21e91731c1e343432d8d210f8e1f3c13087cd0ca619243e892c72392021c19e8d4501de4dbc17291bf05e20f749b98df31c493516686865b1a421f341058153239242f470f83ef07d607c41ca8d0d0cb634843e782610c921f448e48cf919ea1dc46a2850926160f6c8b08d9b23e641c43e982371b9a4a4c8ca92e72331383e4aa8af315fe2c545948b3b169a2d7c70784890fa239841998b6724fe362c81f937d15be2b9c57d8b11164e43f492c92af17a62f8c73c8d7b229a39947a48dc117be37349498bcf25921a5c5df9319176d383e70791f3048641c439887d31772440c5b383f326b60d349bf51038ca62d0c3248b2f258e2c74735903516522cec5a68b5f207640fc606927f24162f4c8ca8be315be39e45738d7b15f645345888e65164e3d2487e91029c1f1f343e88c0d2392383c040880505ce0bbc1758f2726f21f343e38153076247241f581f721fe3de46fb8d8f1a7a16842d18f711ece3b3c9bd5379a6f20f141068f589c1f1f343e38153076209845168b430fa22c748e48c1d1ae6383c172934705e20bac1ee91c126ee36544a087cd0f8e054c1d889cb14ae1f448e48a0519f233d47398bcb07d607dc8b690ff1ef227745db8df7035a285c81d8d3d0b42168c51f9005207e3d9c574803d094a1ac43438adf16ce43aa9bbd37726f148fe3e591c91a9a1f242c987cd1a1a196c69087c702a64c043e78d650ca619243e892c70f8a082c91f87c504160cf404387c702a60ec41308d7326de0b948df82f107ba4dcc6b08df3269a01040fb81f126ea0a7291fce1f247e054c8e48d3f19fe168c9068df71eb64a8408f8fd10a12) (q (ReplayFast.packedGroup 6 0x10ec7a94d819b021f5432486ab1b2a1f4c1ca91eb2556122c8639054a3d736043ea86491b2a1f4c74186390c6e1f249809054a2a327748a84d079a0e12a26c0c7d50c9236543e990551b021f343e587d523d61f1423f87cf1b021f343e587d523d61f141c68397072a0e64968917d1cee4a9c3e4845d273e13440f881f71b2a1f4c3cb86d307261dc48a2864921761aac252803d04fe0c749628d49257a4b0a6c0c48b0faa19246c087d50b261f227c4c6ab094936066ca87d307260e343e4845d0f4617446c08f890ba236543e987a308ba0e5c1c685390d564b8c9c65151a02a45428accdc122b142d622e90b4a2fb36543e9917d273a1f549639054a73b45f495587c9273a1f1405b8f689a2b4df46b0539d87264e7405e87cb1a2a439478187ce9a2b36548be87d51a2a3bb4955939d015a1f4c36987c90f4611741c683991a464a9c2ec85df1ef2183c8108df90e463ff439b874b09ee4e9c8cc91830f163a2c72e86b5251d3de68be87d51b2a1f4c3698f790f921e8c7034f799b2a45f43ea8d151dda3b2c3e4939d015a467c1cc83951a464a9c7bc87ad07c21f3c05e80bb016e02b43ea87c908ba36541c9838d072e0e6478183331aba403c1458d8f25560b7498f8c891b0e046c7b98ea71be63892807c7d30da64aac8078d3d1c5a3b0a807d2ab0d560c2480782869a471f4c36987c90f461174955838d072e4e7c76590210ea21d2c7458edc9ddb1f4c3e487a308ba0e641ca87710a0a3fa427e8d2b0e723bb42e88d231a5e210c2b74d15878e1f3a761c2871d860a0a9cec7c922fa4aac3e685d10a723f72716c7531c59454e8788d611b3b2d4417c8b52a2a33a348a08d44a40f35bc82d51ed96a22d4c87891ed1d5145f6188917d240e45443e680b7015a36743ea92ab0f921f3c6ca87c522a61dc41ca8399072e0e343e9939d0f2e117485d83331a2a1f2c6ca87d30f2e1b4c1cb877119e633dc6b887250a0a49d472b92230c1636bc1f09301263e46646f992e69a2b192468a4d238f9213f42828d230ada363c69790b11ef134563e291530fa61e5c22e86d3071a0e5c68a860f226e4e3c980831d24e134563e291530fa61e5c22e87cb0b32165c36991c9071a0e5c1cc83950ee23b2c9cf92a70b3e16847bc8d8f1a2a357c3058ed11fc236bc764870d05ba343c2b38d871e7e4d6268ac7c51d9610f493891991ee6445418e84251a2a358a8a9c59908ba1f4c3cb86d3071a0e5c39c915320423fa42d08ecb273d4e763e585990b2e11743e287cd0f2e1b4c8e487ad273a49bc69f8ecb1a224e7c9538f789a23363c3e28d5f1a2210f48b3517d8faa1f242cb859925253fa63e98cf319ee13f48b850218fa6183c8105207878e1f3a962d39d258a481a764c3e11d914d6621d8d62a2a31f542c987c89b3b0f043e750b1a54e3ba28a9c7d30da61ce48a98dcc99cb16042c48d62a2cf212c7b952699b4a49a46af50bb8d6e1f4c36587530c2242ec75990830b4242928e6ca3f149132f676584a89b2b0e546ca87d5197a4734355864922ce1f548e68649197a4aac7418ce50c6e18e498087c8a2cf431c67291671f01431e32487cd239242f43e4927d0b324a4c3e58feb218d47363ea8cbd239a19248584ce58e763e0265ec79b0f9142c636e91c91f0147368e687cea73f3fb46909392a39b36543e691cd072a42f43e5820b0f8a11fc8e683991b2a0e5474292a70f9a1f2422e87d50f364e7c69e8ee91f12059c09090bd07260e5c1c691450c921f2c10587c50dba42c40fb8cbd19ca36743b8939322a21eb49ac8fe8a2a30ccc96186b7232a45446e390e9055a36146d782e707c23e127f4cd3f1d954e4e87e939309514e7e6ca8395239a42f43e687cb04161f1423f8d95072a473485e87cd0faa1f243cd86490f96082c3e286dd1f021f243ea87cb0dba1e6c9cf83e11f094e7e9cf83331b2a1f348e68399072a3a143e487d50f9616642cb8393072e0e34858845d0f3607dc95390bd197a33947f486b7232a465c8a882ad22f93fa61998fe924c238ec88b828b070a0d9c66f82e705be4ecc6dc539f8faa0e4c1c6939ea39b1f5432487c90faa1e6c8e691c90dba3e028e6c7cf0f9636543e691cd023e4ec28e6c0bd072649e4732cdb91e054b0e88b83db1c754ec66ca87cd0faa1f241c98399072a0e5c1c690d727621b7422e879b016e1f1405e92ab1f0249f47c2859907c24b0c7bc92a703ee39946dc82ad1fa2049488b86b7239939966ca87cd07320e549618f7903ee4a9c3ea86dd0f921e6c7c283e11f020e4c1cb90b1071a0f1486b93b10666117405b87c525563c0c93c8fd1024a399435b91951b8e45f48a851cda32a465a88bc3331fd238ec6f9828b05f6020416f517d9b0a343c8744e6586663fa46f9828b263d4b0e3ea86dd0f921e6c7c287ab0f520f847c0859924fa36543e6839307320e541cb90b1071a45141e28cfd21ae4ec4199845d016e1f1405e80ad25561dc46c781cd258636e415683031fa214240d781251cca11743cd87710a7614946e68f6722fa445a732c567087a357c8be8e64a58736543e681cd1b1e1f541f08333072a0e6486b839707260e3467e83c521621f2422e879b016e1f1405e87711e06322493c8daf051608f47e88509035e04948ff92c307260e341cb83990a4a373463e90e91ac2473414382ff259d) (ReplayFast.packedGroup 6 0x1e5ca0f54219c8e41d26e7c7cb025e373aa0fd0511f0150760958ee4a837368c8004cb5996a3f4aa0ccecb24a9505e7238f80a82b0ad49f25409853e5022a09ce6b206950461d2940f85463c92a06c14b20b60602895d12b1ab9502e7a780fca81308f47ca4ec5a2c23b1414354078faa164c70a54058faa164ca01c79b27e94fb63e2925727d9322e1ef82491915469e2ea91a69fbb05741f983a0a34f469c7ee4e8f80863a3aa00c7d31d671d543698eb2a7ff06f48b052038f8a012c10a92029b6b1c7c3908db4a7fb173c9ae8fdc99fb0ec467e4ee3a0163d7c93853078f8a03fc98352038f8a0cf49014cd199a23b8a9fdc04327f30a9491053f786660c629facf8310fe3e029f9c5d109163f729f8ca491bdd4fbe371873ca7db041c6b053e196962ba49f053eb98ca318c63390eea7d32c549d44d2f9a5e1f1a9f3c6490fa94f961378fd8a21b028488653e38e8e1d0429d8da8a7c32bec7814df18d6e4cfa74dce9b1be14f7e2e88cdca7bb1d8472e53db945a3c6a9eccdef20514f5e6d7866b05cd483e17c920ea7ab2d6c6e153d38ebe1c7c7cc53d18146499a9e7c7cd02a64b429e6d2ad15fd41ee5ae8dc29f5b423c7d6507da0fa41ec6af51cda37235826eac2bb057e0b8a6f3cde71ba940e63e685930ba240e29d9d3b323994f2e2be857f0fc140ce6eb9012a49f2c549d65261a4c22cda8b5c7cd028e45aa907c2ff05ee483a66bccd7047a0b7a6a7c9ef033a27c29d9ca2d0f964ecc6a7924ea16342c44f752d5962a4b5480b4ddb93de33944f85229887615aa917cced19e248ba925cced19e2492a62ccc5b18b248a2814d0291bb536b66d68ddaa05740a48154ddf9b5a40aa74dce9b1bbd379e74d8de6a7534ea481953c9a7522cf29d6d3a91675365e6cb93aca07b40f49d64def94ca37ba9d5c9fb27554f1e1f087caa1833524860535b84be4d6a6e3c8651b8d347e68f87d09e533ca43e652958b264a529cac497235d49d667b9274a32347248c852698dc641aa78cd2a703f9412604f9048a16b42d43e84f8d8be23e327fecffd0fa54bee97b92faa1d3193c874539782a24e5a9e0d3c11e3139be3e281011cdd3dbe21d8f6e9cd339a45ee4db38082041c6d94d05a34e3414934532984d64ca280cd0191e314ca60a49328991332245ed52578f8a495c9ca53c59e1a32447d253a5a74a0a0a6f6ca2d1a954b569d492d49e373c6c6f6539f862a4e7a9e1c4850912357a7fdc5071ff53a367468f30a6831e8c9a053c1942e406274bc6310d7e3a5a9dfc6cb0fa53c267848dc2a77b4a9c84b52d3a5a64eaa9d7cb13275d3ca623e8f28a6eb1f1c0fa814d26e949865739260a343069c8d04d7b8f9235246e38d2b1af546963ab85df234946a68d48de121c625026a7ce8d1ae6353c8e053bb92da041c4b5539781664e5a907d20f1ac14dbe0a2936ea08f3e043cd87d49d873b0c3e24f0597b62f74739838b07123c127dbd0971f6e34f47595203a4061f12775c0372205345651f8a41038a3452840d0811dd5356e6a98d5b0976411a9d9ca2d1492493c9d992169bd73c646f593b9947e290490b81c9038a3cca9dbca3f148207240e28df2a76b4abc5e952cf9a4212929d8c1f103dd368e56f87cf15e63d046d153b39a323a3266fc7292245341e68384a4a22f1ccc8f053458f9a02849a24e3b8b0a35d27b8c7c703ea3dc2930cafb25cd459e96e90969a232d445a982f705fa1f7a7b8c7c700723dc2937c2ad1b0a0b9a9accda91e7f37347a54ed194c637ba9d1c0392745334e6428cd2a4e327e49d5538f8e8221ec39e5137829a3fd29afcdb926bd42c679a89f0a5cf2c449d752238faa1e6c2cc8f809a5f00e490a4ec3842a36ea8aed2a922b936d66da90709c5b404c7464f73853e3efa644d00317b9403e7468a22a33336bc38953a79d1a37927bcc2ad1a4738447714fdb96a22d4c8788fda9ddb2ba457d4fdb8cfe3f6a92cd25915ce2d6c57d8b4b1e072c449d78b369ed339743c5539d93de27c48e08d6f19c93b8e17382e3047a3b8a9c6ca5f1bd94b0e01b82a505054af60438caca58b4bdc3a250bb8faa4c0470a4dbf9d4e36fa7ecc2431fb13c763658f1ca737097c9cd539f861209fa8bec2870fee0a12801c38907163582829c045013e414a824c02f2091480e04392029e5317a479488631ed93c5678a8f412005368e80390029a3f1f2422d8d1f1b454e8e191827ea50f1f543cd92869a5318c43a4537d947e4df45204d818faa36042458d28a52b1f348e492951c5134a63e48d8125560e641ca8d290dba1f343e5820b1c2a47247144d299b0211fc3e250c18f92176c8608d7ba0ee358a6cac45d0f3635226c0c6ab1b0141563d48f849b0336043e390550bb61f2282ac7d520aa1f2432486dd1b2941563ea87c90b3236043e39283218e41543e750c7a5263a0a82ac7c90faa1f2c2c987cd23920e641ca90550faa0e641ca8397071a1b741e387c90b32164c8e4879b08ba36043e392830a4a1dc48638ef323064c046bd84331a5244e49d150558f8a3a1610580b71c5135ee3e68d7b015a0c8c74280df04fd35ee9608d7b1fda3d4c6b188431df9431e3ea8d810f8e4a0c949530ba6161f2a8f5ce4723093fb621784d11fd935ee6bd84a4a20b18548824d958f363e026bdcd7b24ed34a63e384330eb634a27a9cf551ac6))) (q (q (ReplayFast.packedGroup 6 0x3744a1e4fcd98b63f32685c593233d42466749090a297452c6855467a8ce1f4a9f2c653258e192474487d0a8631eb4a18544582a65112645c3cb19155026a0487cea8230984a0853f3a7e61f3267ec26119f94fee9fd87cea7a74f4c3e94df19be21f42643c7d51f1e21dc7c04ff384ba3fcaa28c53328a1418e83187c6a1a309d486851a58f2a4692917c65b245d3b8e77192d29f070c748305291a5221f52a42cc6718c64702a31cc6d18d247027f3c3df05bd39ee97b944ca1371dac84d4d139a2639ec7f354219c4e5082630ce1123113da67908f6899df097c3e74d758b6e35d285fd301217e114c25b90fc9c131b4ca2e50b9a14a42e263ccf9518f23e4a96cc7c5010e4b629fad3f50f91507e01b941ea7eb1f54344868f27ea38243ea94890f8e0c44344868f061a0c2431d92a919de359c67484530b321f2c31887cf18c2518c2e884a50faa18ec3188d2120ae5212a31c7cd017a48f4872927928c61f4c1db8237023e3bac6cf91a71f0538263ea94890f8e0c4434783090c7618c431c863725261f3c9808da91ad23e043cc8e090fa6321c83093e51ab94fd63e8933f0f3634e431c930127e9518e3ea94630da650d2a42c7d325db1b4c87553a19a0e4e829a4c7d30d9a1e648414c7f875631fa887d10f1d95329e6539348a9131f5436e868f0c7218dca4492ed06221f3ca428edf27ca1f2ca44868928f218e431b94490f8a1dc49548e9f015a02f492a84d509a649e487287ab0f524334a3d8fd11b1235527e8cfd10a1204ac72752ed8f164c043e44e4f8a4a393c7494fd19fa234f43e4930125d935560b08744a7cb08b49f254899dbe1f2c347868928f218e431b948528921f143b887cf06220c5c186863b255252241f0877b1aaa3fc431c8637255202b43e6852d27fa1f227f8d2551d3e135426980bd0176318493c90e51ad24a4c7f890b31b0e12d425982dd23fe1eaca4090cd1c721494778908b0e8a074c100820d1afa1e4c8e19486a9131a3c3e488651f15521e6c287d09dbf51e431c86370fa64bac3ea51a787c23f443d681251a453a7e3e68e9f0a5a391c8d352eb8f9213fc98085db25d5512695480b70f9a14b49fe87c898c33184a2454858c6e18e495494851dbe1a24a3c87d50d1e18eca4380ad016e1f14954925509a6135405d80bd0dc60c243d587a9219a522405d80bd0dc614943a28f5b0fa61e643e45489a8f63974a44925509a2133c371838f1eb61f4c8b8907109f647bc76590a31a8e49dc6bc8547094952262928744a90f1b8c31b86391f164c043e454858f9a14b49fe87c8a83f0a9468d4edf815a1a24a3c92a924aa02dc3e284d309aa1f54371868f0e6a1dbc3b58edf1d1651ec79087c89dbf18dc31c8f8b26021f228a8d1511c59512636e82432892419c77c8edf0fa2507c3e954839be651faa0bd4170fa9520616a82d721f71f2c10490faa8ff1f3c71287fb1f2951e6a3c87c8a8fb4fd43ea547b8bc63e5aa3cc4532526397c3ea54778f8e0ec401c832b1d6e09848dc91d704564232a3ad2a70baa3dea8accbdf181a45629e7c7cd07e64f3a85bcf5b216d3b5e3e2843d09263b5aa39c5930f323e3a95fc15d07e64afc88f51b18f8e176c8d85427868a0fcc1399426a12318d46d29090a8e3082c8728e28a8df0ec4909546d840e040c7d3544da89a1d027e5c2f11f9551ae3aa80390f8d4836039920c9e271f3c1e5804b1f464bfa7e4c7c7076234ba9c4c6d32711334e7f28cd31f913bfe3e385d50a423bfa78ccf191e2607faa1dc7972875429e3e485930f9213fc2e790a69a1733fc68554698f8a0cf47bf546789fe1e647cf519d9aba46740248180a6db0eac9b64ff3848a3fcaa32c7d1055e08ac7e351198ece4462a31c7990fa9518673083370d2d465e3e487d10f3642bc22e9283091212148cb545f995a3582a2ec7531db1516e9388f5f25a538b64ee87c713923d7c7164e7f8dc21dc473f4c8d8d963232775c2a51dd551668a18e5f1abd449e3589126a8af472470354558fa20ca41e982371f91514e3b886dd23a151462cd8dfca3cb47943e44f0b9e161f22a16c6490fa208d4a1653a59e4a4e9267ac3b118c6319467a520f85fa483a895cf6522555036093940ca0c7052c83151218fa21924890544f8fa60eb49a1d3430fa53c2e2c985cf1e153b1e7f28ec6a3971e6432991ca9f5b141c7d64fa3905e3e8aa26c87d0e7d475601d842d23a9512e11594499c363f62a23d2a703ea1292a22c53d191b1dc43a24c99993232341715365a5264d92a21cd5d1c363f368ce927aa4131f449048fcca36f18c48db4c9d8a123c32744cc6918c601fc70882e29927324c7448c9d192a3f32649cc8d19263f32a20c45d0d5612a2843cd5f225a421a831c3ad20c550fe1dc875b1f5d50f66f0901b13ca49c46f6543b8faa19247c054398eaa1cfa86dc7c5067202dc86d54378e162f2a80cca2d203139a67348bdaa86b1f547138f80a38347047af87c6997732ec6578fa8a8670c748dd5431a78e1f2c0438ccca4a33f349918fcd1f9e49441828694a85f4c8c1568feaa05f425c8dc902e9dab1f543298ed49d2f1ac43298e96a85b4b1c17691fa995732ac65b8fa8a5734ae43e24fe78f921e647f3542b8f9a082c87290bca8530ec48a35427875a451aa12c7d50f921924a0254238d6e10cc251541f8faa) (ReplayFast.packedGroup 6 0x46146978f670ba64cc469e8d132456358c6da8df91ffa1f44851832b28d61f3a6d2c7d50f9e36943e28d0b0f9145de31d8261271d36968af8249254a02dc19e8da522ee4d4c9a34da58fa21aac34c86490fa93a96392935d8a0a395a97cd2f926ba1f3c0f092a50d2652bc3e987d50d963a9432d8da520fe33f46e5535d8f9252bc3e986370c721f5429c8ffb295e1f4c36587c926ba1f543cc94349b6b1f148388db51edd41fe3e987c90f321f1c3aa907f0b9e34229fac243268d4be697c87c70f9e078467e80ad295e1f4c9fa87d50da6372a833c24320cd3ebe9e38f8ea5f302b4a5787d30d964fd43b89068a8d751ac97b92f8996f010c0c38180996732cc65b8fae9fe33fc43ea515fa2be3b52652d2f707621d128afc7c90b261f5297cd00525f13bde3e485931ded3a3e3e78df307963a3c8af519da0b6467297cd2f728d609fa7d0d3611c113e5e3a885d70d661e447cb4f999f32215c7d0534d89fe155a642cc8524254f6e50b93daa96708c48be54af8faa52bca5986e329161f22a59d4b30faa164c3e44f7986663de2a41c7cf04be520a972d3c725c952cea5781d903aa52cc3e280b301623d6c3ea934d25f218e465286390f8a1b8c6648cc70f961f3c3ea91bf2892397c3e44ca5a4ca35a46528e271be94d3629c94b30f8a1f2c04387c7016652bc05887d51eb61b8c0ee81d903aa073c3e7833d25f218e41db934d28420edc3e580870dc633246628cc723120b743b893c725ca1d1476e92bb0fa21bd4708937120bd508631b92651ad25084653505f82423eea97cc6e31b9552ce8cf87c8a7431f243e886490f364e82a52cd931e66485a904c7d11c224822a57d4af0c761f3c13087d50dba372e29c87710e7952be95294af0f8a02dc0508dcb236e52943e894b30faa1f242c986b11d3218c474a8da5296221d49638e611d9a07740ec81d5039e1b7495d92f90f964f1ca18808727ca32b4a4087cf20be01049328f7f19423d3c9f68c8125f648647d74dcba94a1f44a5987d50f92164c4158ecd295e1f1405880b303ba07640ea92a5039e1b7497c8dcb0f8a1f2c04387d528fa4b1c32e865b25761b746b48ca1286a4a4c951948d230e427475387cf067a469c64194689b97357482f87cea96752bc3e280b1016652943e887cf2966417c6ae54b587564512a59d4af0f8a02dc95281d903ba529405087d529661f4411b94b51b961f243ea85930dba51f47c593c7261632847ae8d9e9b9735a429687cf0f8a1f4432e92c71c4e4a4c2138dcb067a3a9c6498d17209e1f242ea852d0f9e164c83c91b125ee0edc7254d179ad219749498e27084e194c32d85d50f8a1f4425284a71a2e1a5c67f8d531a0a1f24928859320f234d46ad86c51c9213b40838e111a5a1f2aa5ac7d5296618c488e54b3a94a1f4411b87c70faa52bc3e280b7254a52cc93294b50d6218c474c8e951b4a4d0c97b83ad28994d0e31893430ea61b4c3b88748a96b1f3ca5787c503b20774a5287d12966499419e87c7023e1f541db92c3268652d43e4949b0f324b1c95d91a70f9552d62c987c8a9671f3ca52905f0fa152c631891d8a23f0eac88f4e7b846e0a1c9b68e7a995f4bdc1d58744a36308dc14391dd1be646c408e9391195e0d9a7aec6dd1eb952be3ea8d0b0f914dfe093937ea95b0cac01c9056a9570eac1e383a0a7271f441e883011f9d52a6143911529513a7e74f9392a9530a0c6908f25094d529e34b86990cba4a4a6b9c22f28293c6e1d58d81074137a68b48a171bca37847718ded0f9237a478d937d242e35cc8e054a58f921f5432494049a5b047469651ad88ba46b2a51c6391b9538d63e385cf1c693cd64f889ef147e29049be85bd1e69481e21884371ac6481c7db54a1876209847a24fcb8fa201d47e54da79ac2416c01992149dd708dc7754f278c623c9a8dec7d11d9a1e648de8da69fc3428c11b87d320e21b347f0549f860e413c7f55497a6fa525a829cdd71bc225548298940a93b17a46c78dbb0f953f661168fd8a84702146e750afa15e176c22e884d2845526e3ea86cd21d552663e384331c69525e90b87cb1ada364c6b04e598eee3962a4ac43b0aee37eaa49c0cf0192369aa48c0a9005e3f32748d48f1b423a4431c944ca91f1b7c31b87469d2336847488744a91b0eac3b88e6c991f323c64d8fa8a563196c32e8e271b424ac2a45c6531fe135e631b86392175351e29286dd0ee21d127efc1f91fbd39b61db92f71cda1f1a8b8c7cd02a24b42a43c7c7028e34ba6bec7d1063e46027e1c07100f63f0a7acc3411eb152069e394311d12517a859cd5d1eb64e429fec183024205da97cd2f9278e4c2a97fc7cf067a092497f507f8fa613fc3aa907ea2bf457c6b053bfa5ee51343a483ab277d342685384ff1a12519a7f8c7ad252221947c54e819d024a82727c5930f91355695485c31c3d32362928c8c9ec74bd4734535f87be4d7a9d0c7d109161aac2e8845d27423d8a7e8c21500960602a19c26928653a7e69084aca89341d471387d4a8f30cd46cc4edf9d9a50d26a2c45108c23dd28a8cde122a145a68b48d450f8d3f9e1248fe6a70b31a463192c70c924e148ff4d4184c235026cbcd9713de40f46f189cb1392207c4f8543da5560302762c2611d89421e74e90869f5b33ac7d653ed89ae4fb278dcdd11e3551c6a3887cc9ba3)) (q (ReplayFast.packedGroup 6 0x285c5125067855e419a894c7d51d4a1f3c8948dd712aa02844ab89c903ea272c7da87c9142e408c8d78a571bbe45246cb89dd009638843e787cb145a4394813833d04864edc7125149a03e452481251299392051c4ee8d97203e44a44e58d891bae255c2f485d519ba393c3ea512994ae377c8128a1714493ed67da901b207a407c8948fb5203640f480f826318ae2954a4889dd13ca516c51390251c1e40aa894cddf204a452650b8a249f6b098c62b8fb51bae25544ab914922521f3452a89dd1bbe14e47948ca49f6b1f1c4e48de3142e40f48118a25204a377c8158a551c1e524477f4ca59b2e286480f8a2520494e8636e92a299674a4c3a451e58f9211748f250b3906a42cc7ad4c859be609ec65a4f6f9ede1f3a834d44f225542ce11b92269e6749349dd8f331e0d48163e882ed2409423684690b29d871f140258ec2992332446b051c78f961f14043820b257a471a8bbc7cb0416478c7d54fad8c921f5285fd0bf1abd4c1e3e280a104164c1a93ac73b1af139be3e280a11cdd47363e38231076247327cdc03b00723e6a9a4c7d30f321b349a48d6310ce49d2757d2c70fa9401e954848b1c514ebe9d78af3200d4f4619193d09beb428c89054439aba00c4a2152a5a6021f529e9c7d30f2e4f4a8d4d03d1b2e378c80d89dd2352272292ed4af27ed52ae130815d29553e5e3ea940710fe4a2a7fad0e51fea3572892d125095546b626985d923593c4e73c8dc11e923a6a723c76b0e9a1d228c6ccfb23193f365a8867716a5325e57987cf1e8240c264fcc9f192e3f1a6ccc2171b313d9675d8d5d1eca00b47e650f78f8e3b8c6f089411bc63b343cc8fcb0fa642548e0927113ca27740a390f6a27714ec31c913aa6474c8c3248e472311457e991864905ca0bc43e84f938f9e090c7c953539bc225046eb935312a931de0a98e769f2709c47c94eff93ba3d7c6894d279c1e3b42698cd311a4e15b29d8c20327614f7e31d8cef1d053a563588e949a8b19746a254af8a7252bc9ef87d50b261f229efd3df0f9152bea5787d30b823bfc63b915f1e261f542f487c523c602843e585bf0b8217aca5787d31f2e1dc4366925d1cc207640ea92a51bea1a2c34190751f0232749a38daf1cae1bcc75790711f5a113c2544df58faa1f2ca5787d30ee214e46fa91770d9a07740ec81cf03aa372c83493bf0f8e321465993a10f913bfe9c187d098ef1f543e585c1295e1f4c3b8853918ee1b3492e81dd03b2073c0ea92a51ada3bfc6528fb50d9a1a2c9c78f809f6b3a0c83487d119664e843e44c77816e1f143ea8d0b0f9131ce6398c771f694e868af94af0fa64e8492e8e610faa164c7c094832646348a9d0c7990fa945468a88de4a36b3cec6af537fa6fe1f2a723c2ed0fa14dde3e5808126ee3eaa648c7cb010232447d5538f8f321f229c0c5390ee21d2275fd3c726154c6632e93189e273c4c75f87d51ad64e04a5787d30ee20f0429c825d271e18e4723836b236a4e82789cf1318de457c75f87d527020924a5787d324ba398463c8dc90fa931e612e86d3254a31e47c98c5b239e1f4432494171d05316e62d8c5f1b7d3c4e124925d1cc23c4c3ea8d0b0f913c4e78987c498df0f7c3e54c7198e231ba75fc1d903aa3afc3ea8d0b0f913afe3e291e31d7e49926e4c0b70f8a342c3e44dbf9b7e3724a1e4d298a6a34a2959d2b30fa537d629c92e2a37f28b451a502da05a2bcc57f4d09a5ee46e27b7c04b078e3e4a809cde120254d4e07f807f01f94b163b88539258936d63e9860d0e463e629d9d3b32719344e4f29270a66308c482d5237835628b451f92369f333e643e9518597b63aac1aa87d29cb31f446c291faa57b4af43e54ea59bae11fc4ab4fad8c6e3eb494951df84da489aa41c7990d9a3eba635c7cf18d631b4a4150a198da319c85051118dba444294ac153016e4a543e44cc7840208343ef4f879f0e1f4a992c7c5066e4c92a5ac261296947ae2bb8fd4a59728e4526510b8bce17c43f0545d8c625172a35c75328d5505e3ea863b0c6e18e47c99417239e442a648cc91193e0b8a637cc6f1f25497692e87d49daf27bc4f885850b161f82778c6cb0ee21c6a92ed25d016e1f1468587c8a4bb49747784c85876200dc6428ed29de31f1468587c8a5f30cc41759188a4bb52bc8af87cb010e4a9492e87d125f236bc77893c7268e0cf43e74ef18fa61b34a3987c898c30ab46304cc986660c448c454838666520a654c639286932ce6598ca920d947c60409384a39f03ac0769346a4bb192492e52f9a5f21f52986cf451a4539563aa8e54a14338441188f72a5f34be437194af0fa6428498691cf278e0db48f851cfa54a07540ec94af0fa64be48e790a10a12141c66487c50f963bc476b8e5b2596389c31b8699094247aa986c7090dc64c32664c6e326164f1c986d4730f9142863b892f922be52bc3e981d903aa42848f1930d06da0dbc985530da61a4f1c65392651992331c8ef87cea1431f1468587c8a39f02dc3e28d0b0f914be697c87c89b4b1bbc91752f9a95e1f4c3ea92f91f2e1b2c6d287710a72076495285930f323fec2e88d0b27be3ebc3e285e50bd6473c05b85091cae3abc85084a70d321a5c6808e26a5f34be429c94af0fa61f5497186cb1b4a1dc475281dd254a073c05087c50bd239643e4907f235e164c3cc8ca50072) (ReplayFast.packedGroup 6 0x3792805d169144537866f0900aa037378480d4dd79bae402a9edc3f321264fda6d3c1471b4d37466e893da990b09e46424ff5a47a3fd2694c6ed1a51447e1a2911ea2bf194c8af53238ca64c8a9e8c25f27a14a561f992949a8b12446a251f18ca647c2a39d4730fa946f63cd91bc9fb309747ec4e558da639527acc2131eb135568e48d54a923098ca484e6d875639b2a45d48b0fa94e163299384a5db4bb43ea533ba6761f52850c23d214151ee3ac86b328f533b66769090a31b33cc8c652d38d46391288ec6310d62389c7f552e9a0724ba44aa8dd7203640f43e2911d25a638845138dad0b26467a6d6ca571b5a383c768511da89a2b7c318911c9a4f40946934c7783ea31da974c6dd25d2513456f91db1eda3fe49c491a91e1602840ae821121c638ac95394989e173bfc9748ff92712513456f8f6d0142378c4e481f502a639dc3e551a9a352295c7108a271b5a383c7685389a5d24e544ab8dd7203640f4a268adf1eda28b49c48f0b02a6057477f8e2c9e174ba42e78593289a2b7c7b691db0f3213fc0508f0b214e3bdc67f943b0b26513456f81f51bd950eea1d90eb0fa24b1c19584ff0ec614842e78f9b0866038c71a934d236603fc080857b0aee4ce40bb8121264138b67168a271c1e352c9ec4ff9a89a2b7c9748f6d23b61d8c3cc84ff014220747fc92c70c92196c32e87d1218a0cac86e8f8f278e45242e781d103b6452c7cd80e301fe040495e9338a2931f2c974944d15be3db48ed87991ff2196c32e8a1714ae0284a2c89571bae406c81e9149144a36b47688e0f1dfe3b0c3e750dd8ec602848e4859326021f2c216820b21ba387a7fcc81d01423e0487591c90f96082c8b18e1f254e5262886ced11b59476e05092e9142e476ca268adf1eda44348e485931ff2435452b91a9139228949c48de32419443681187d3221a4e544ab8dd7203640f451290251bda37fc80d8eff091642642b191d09bff383c9ec8f6d02a607d401c83ab142e028451087cb1ed6501c0d281a70fa237fc1958237051228b451a8a49276e1f3a886d02314ae46a451290251b5a3b443e58e0f041644344e48de31dc63bfc9879053034e3d6ca5587ce9bdb285c811939512ae375c80d903d144a40944e48ee31c1e40a46f78ded1c5a122c84c856323a1476e50b92e90142513456f91db14ae3db41f99049239216642cb87cb145a082c8b189c91bc640f48a48a251b5a28e47688f2f1dc6375c75289572286471a824d2e9142e476ca268adf1eda20748248e150fa24d4c82287caa6a71f3c19e87d3253a098452b80a11eb64a849a9833d0fa64a74130823706560eac01c81f520d2047c144906b25ca38cc6678177054a4f9488453539392378c81e9149144a36b476887cb1c1e082c04390e51a5a3b8c77f804b078e4d4ca0551c79c4e3cf2824d0490f9d483677f8d279a4e36b27b6c5251ed9476ea268adf25d21f4c8ed920d0a423db4a0387d1046e0eac0ed8593238e32d497292bca38f478ca0387d1046e0cac9ca81d70b2602848e392e523f644f41688c74a38f522c9ca81db0142471c19e87cea41b14847b694070fa2076c0ef920d1eb641243e751db8a423db41f992c70c62476a7b6c75b0c621cfa974c7cb25d24b4c6eb89571eda513456f8ea51d2e465431886ed0dd636a274bd2d30d62082c6eb89570f8e02843188e9702a647148b1910d07364d147f581a5034e1f443e792c7289644aa74bd2d30d6218c47528dd712ae3a5ca308087262646543e381f51396517476c87d3077618f43e7937522424e5c822942f1aba35ac121930121764d1c87b8fae9b5336a4713930108a63dd42609336a5d33db452b89cb1bc640f47108a271b5a383c7684f6d8f96164c3e381f500720284a268adf1a161f3c98393971eda4ba47938153076209849c18f6b23721f448728df30656487a974c7c7272e4c1c4e58de3207a255c6eb92d3144e388410581f5007202843e983b725d2054c1308f6b1c1e46e450b90e5205237cc510822d1bde48dc91f8288a5d3513456f85391e993db6a268adf0f9e4c1c3e393970142077c0ed8f6d25d2076c2c980a10f32520c36691cb1f024b1c89452e98fa64dd47b892e91a7a192432d865d28a21f446af8e81274144a619e91c69e4f14e479352e98f8e07d401c944d15be0edc7b891b91be64ba48ed93570fa218ec19582889edb0fcc29c8f4c9bbf375c80d544da89a29546ef93890f9a40f46f1901b1396375c29089570bd211f42ea8f6ca89b51348948de3207a407c3e48a17144a40948158e0f1dc6375c4ab8d0b0fa9529607f807501c53e769be94851f3a52928d7c2331e4951368948de3207a295c9c48ddea2531f3c4e489cb225218ec130825f105e51344e589c9235e1f52a26ca571bbe513480f9025142e2892894c9cb2252406c81e901f1f6a3bfc51390251c1e40aaa26c039207a406c3ea8ea50a4a4c4ca268e8322321d543ad87d122021f4a9c4d01f204a285c51251afa35e1f2c130825f0c764e243e983b7105e00e43e48d890b26375c752895712aa4c4c83c8e8309861f448db91009b13406c77f9395240546be8d78a271c42383c81551afa07a406c6eb8ea512ae46bc3e45027a07a388680f8a2720493ed63e587c91f6a1f543e789cb272a480a9fec3b727f93ed6894901b207a407c52b8ddf204a))))) (q (q (q (ReplayFast.packedGroup 6 0xfcc3ea8ce30f8e1b74a13815328f20eac1998273279e335486b8e850f8a31fc73b92a703ee1f243b893d707e609cc63f833326394f5e3e886490d561e6c22e8dbd1a9238dc7eb8d2127ae1f4432493c726754f5e6bd8ef905fa4f5c3e886490d5636f422e8e37060a35029ebd3d708fe51046928eca9af71f243e8845d0f3610c42148d7a9df345841414c7f87e6338c3e3815319aa3a143e290d7279e1f5436e942728f20eac1998273017a02fc05d8f5b0ee2470c63f929d055a4a848468d691a5a047c28487c91df214240e681af036231f46918e1122893be68cd92a703ee361477c93c707b61c4c3ef8daf29164be277ccef91ada318c96b86b1232a429488b87ad1ca61c4c6878d5ea22f49bc6d78719222e41c47194ef99a461eb4389866d267531fe1f98ce30f8e054c1d58273017602f47ad83a10faa1f446c090a322421f228a2c7ad23320ba28f2c08107b6071c7d54cd58faa1b740d281a719aa02f49508ff90fa1335666a87c5034a472467187c7279e0fcc3ea8153075639dc95391e5253a4d6a8f2c7c90f8e054c3e8879b08ba192435591e51a56352469e8ecb08fe4a3aa0ad33b0cb6389c6e68dfc9beb070c1c28e2299ab1f240d381a519c61f1c0a987d507e602dc66a8f5b28e24a846fa941499c70eac1f98ce3228a31fc3e88273074236043ea86490d5636f43e4514599c60584849914524f2090c77c5145a12631fc3e891450d561f5432483ab19c63f7429e87711fb2464c94d8cff27b6363c10587c508fe4b047a98d490f361f229edd09319c60fcc13983ab1fba1f547ec9193253633fc6b393db06421b7463f87d11ff21dc48a286ab0c92054c29e908b1ef651d43e4879b1cbe35249498cbf264a11fc84292550d3e12ec7a94cbf992a32fc78c547987e60f7410683c528f1451619183ab19c63f7484593cf1392378c77f8f3104e61f541f98c7f0fa219240568a571ebe277459693db27ee1b743b883a1228a470c73b94531ff20ad41e28bcb03f207cc56f917f181a1f2450b8d111e825134a388db924ea3fc45108e0f12aa34b45168e3f168628d476890330eaa36b48d593a717722b9c73592ad206a493c5a68b5f2076437c6738ea31dea353481f8f1725ce2cdc5a58b5b1b86482c5e98be31e262f7c5e78bbf1ba6368c80050df83e607e41e2833304e6437c9cd937b0466346c90880cd05ea35da845cc7f0fa21f5432486dd250e1f22871c29f04660a0a671cc7f0fa2338c3ea86490dc61f2494387d099c70d2c671929b23260fcc63f87d1069a49e48718f5b211649ec3b891150faa192483b8d8f292a50946ca87c8a92b14947aa54259cee03843e894250a4a5252a12cd6308fe4b0283bcc7f0fa21f2422e87d507e60d2c1a6927919c64a6c8c98e29239231fc3e886490f921e6c84591151cee4a9c83b90e31a9234ac6b192a701c210bc71b527ba22a0fcc139927b284a39dc3e492a701ba4bca845c34b19c64a6c8c9834d24f21b8c63f87d107e6422c10494251ff238a2845c7d528a614941a58ce32536464c139834d24f23d6c8718c7f0fa2422c7538fc118b23484355847f215a1f22845cc7f0fa21b8c7fc87d518fe1f44371834b069a49e48718ce32536464c1f9827321161dc432483ab1e1638e499e8f5b1aca1b8c3e8802f04fe428c3e4933b21761c3c917533d88fe4cf493b90ad0f9145fe8bf828f18b14cf66de87c8a1170fcc32486a10d521f2499d8ff91e16422a671cc7f0fa21aac1a683f304e60d2c93c8ce327ee36e46b293db19fe438c3ea8c7f0fa2192437183ab0f924cf4a0390a31cee4a9c68f8dc704fe35040178e369a3f1f443e486e31c29338e67f90e30faa31fc3e883f306960d3493c86490dc6445467191c91046069c3e491930f36352468f8e2b19fe4a9c06c8e371a564a02715d2871c55338e88a8cff21c61f5463f87d104e619241a283ab0666338c100820d01b60c1423f925509a21f248cb85db0f364cf46de90ad1a9243042138d2106423b2c2cc9301050635c428284f91a6e45846f98ee907b634cc73e8c9899c70d2c1a6927918fe0fcc671839d1c51338ea1287d0a1c70d2c1a692790dc631fc3e883f3066609cc3e2932521c6082c8728f5b1b724a6c18c80cb192a1f24a03942b1ef632fc6718f199e324a5a63fc7c9253a0fcc63f834d26b531fe94e87d507e60ccc139931d26b60c7411b80bd017605840d28d2d265a1b74a298c7f26da522c708828b1991438e19987c5010e011c8544fdd84e60f1c7ee4f0b9b1e17a471451a988fe1ac434b53898f9e0a841988f949ff3472470a87c89edb1ab41918feaa3b708cc8be52f388ba4eae6908e369bc3378493893ab25e6404a6d6ca17271a28b49d34e21806a346a80ac7c512aa45cc80a4e3d9c7a3fc2633c33318ce08f463050918eb6351a883c6bd0d461a7a790cf211cba3e3a8f4c18703063de289ec7d1055a44f27e4cfc9196247a27a8cf51220d40b67988e0e9b1b08140df807d1f55349e80993a69b330d046cc4dd79bae49c49d592f32065408e8118d26a21b407c79890251c1e4432903d2070f8d52063d694809bbf377c6c653ad962e4eb29e4cb1727914ea658b93a8a55b4ab458051aba35640b26f7ca4b1bdd4e36525938c9b2f365c513503da07a2892798d03d144d407e81e901ea2d345a47984de5a2d2) (q (ReplayFast.packedGroup 6 0x315c83383c707d60fbc1cf8391235e1dc491087cb024e34b47868e3f010a1d546ae822d26fd48869088081278a3eac0df8ecf02fe4882833c7d50dba35e43e3877125b53efe3e387cf1f7e419a763c65b0cba4c6c6758ec69f7f1f5432e865b1b421f449f987cd18ae3efc13087cb2406411498d91d5087a1254a514fbf8faa1f4436e8fbf1ad24a8c71350cb8b32432a833d3f30f9a1f443ea86dd26761f2c82287cf04124f1c70e87c718ae419c1958eb31bea4394095905d1a5a4f14a3f86dd23a61f1aa3fd47f0c7609843b892daa8ff37cc8bd947f1ac14dfe9bf93711f7140be8ca911c9b9f47246e74e6787e64b6a717c7d50dba38ba8fcc24123f138be9f98e1d0f8e1f3c71787cb1af23fe4733877125b538be9f987cd18ae0c8c3ea87d11c5e35cca298fbf1c4231ac6b0811d0f96439482e4e2f8fa20ab487a4e1d8faa1b7470e93f30f9a05743e38d790ee24b6a70ed3f30f9a05643e88fbfa7e61f343e7906719ee1f2a759d0a3046e1f4c27f87991d653fc63ea86530dba3fc28bacf491d3551fe3e7823d046646bca3f835b22ea3efa646c755191945a68b4934e9b5736ac6f0501797d6405a938c1c327fd377e5f18dc09a2711fc8db4ec78aca421a935c6a90bba49aa88cc7550eb644647634dab9b56344a6ebcdd71b56377a820cf491bcd4bc6821920b1c9a2f2a633cbbf18cd40368068b5d25e1374e5ad8dd2a097412c5f052afa55e4102a48d2af17a9482e905904098cf482c5ea5037969a40da812cb4d16c1407e80f90249e8730347a14e79981a39e27a4cc0d1e9135463498d510d29481e21992069e433c843ea4df59c3637d2964c489259135ee4208d7a9c7b38f43ea4da79b4e1f1a9fec14727f94a2e94587c89f3b3e743e44c6d98da319aa5ac34529693f7e1f58fde98d731ac3e751e5a3ca1f2a6ccc3dd1b3136366c687caa2d3402c8b44d458b323512833c25d20cd315e62b94909d5b3ab43e7500b9bc2402a9a4c10d2691377e6ef9270a5eb08aca354e71876e39c2a59c31d29653d8e7b184df25e9477e11b91de9beb419c9f350b58fa2192485a4fb782564d2a7efc3a907a60cbc7ef50818fa61e8c810907121013cb68aa93b8a7ff4ffc6f9535f84924d7a9f9d3f30fa93f3675e8c8aa63b0ccc12f931c9dc33b847e68f2ca2ab25b4273896a9e5b4f2c7964fcb81020bc48ff53f38f9e1f2c2c9853927e652bc6858ec298d708f463551e9863e0ab48f4818703064b947e59154a70f4e1c7db53fd83ea00e49fe4dbb8fa20c7c15690f51b7545566338d60a5a71af4969518d9482463451f53118fa22cbc73a93109f471f3c7308fa322a93e2e01c832b046e52b44179102a51716ec27c8ee8a69306fc7d3508da1ca04ac8464cfb8faa13542698f209d1b3a346d64fe59a42129a9d7d3af166d46165ed918519120d4c7f2500f945a403a710c25f054a38828f7c7d30f46182c8f751f1a90647c2a06d40d1ac14f2697393c89d5b4f347564f9d945a3e743e5508f9a2a3532956cae72559403e807908ea75b4f1c7bc52ada55a4eb27ceca17218636b47ce934ea46b398419b923499ef41149f3505984d20c7482c4cf399e633dc67d93489f87295ca578a549cd31b8c29e839d0e79494e327879724a5446e88d83ad1db146fe50b8a21237d4bd697a8e7309ca39a2756cf41249d423e51a8daca6131f143e5807d261139c611b82889f67061c0218fb2a6134c247384ecf8f9637cc8f29160a8f34f2c2b44eb59a9a3e749e05115a22a0c7475a4f1795d23c5a9a5c2b126953a066f293a7249a42c2837d06f0fa93d661ee8f58a7333d043e74dbb9ac237cc7104fad9bc23bfc4e54e21864638829a8c24907be0cf49a853ada75a2bcc57d53e7a9223572671cce30fa24f9ca0287c89f031f140438c7499c7338c3ea81db03ae074440e83eb07de52bc7c08fad0f8a36ec7be833d010e010473893991d020eac671881d03a2076c7d687c5010e075ca578dbb00824e643e4834d1ce23a9c24594791ad23a9c3ea87c71d9e047c6908d9f28fa197432d8e27211e528a740d2a11d02359c1588ead1f8652043e48cff091617449458f8b18da37d470e8e2f1a421f1c1d6902e9beb09841d582371d3e042490982a31bea45827c5c48b0faa358411e9323229a3e2c84a86e7209e491413093b1094937d66c283db1be9484e1d5936d2426413c96753b19a42438a9ccc7d50b261f227d6c7d51a161f22871c3ab21c5338ea5787c919c647240d28823034e1f547cb87d12542342c7bec7c5008e36ea671cce30fa23e047be8fad0e764e627bec7c919c6501c3e84ce389163e043e487d5295e338c3e2833d010e082c7be8c751ce23a9c9d880870b2652bc36e94531daa18c429c8e0b0f8e4e0472381530eae3dac95381f50b9a45dc2f58e950d6233b49e38faf1d4250542d484a8a763338c3e2833d041652bc0438f7d1d4e39c463a87c90faa164c13083ab046e1b7476a853928f21f1c0a993b11ed607dc8bb93c707ba0f6c83a8faf22c23be432e92c9282a4db469085a9209e511a964c639259145de19e9176a8f31f542c98ed50dba021c19e8e5f28f218e490d5479a89245de8bb8cad268e326c8fe4ce38f92342c3ea51af853e46ba7c0cf8104e60ccc67194af07e64c727c0c7c919c61f443ea86490dba164c3cd8f8099c7) (ReplayFast.packedGroup 6 0x4b663e2820b016e4b6267cd2991fe93a069dd9018a1c3250487093a6a2b32f8c8ac5059855a0fcc82c4db1a2e636c2870d0e11bca3a0467c8f06a9232f04a4853838eaa38fa998c7550a4a1d1287ec4cf21f944663e8831d061e0c4c88c4fada0363eb28fcd1f91ac14f3e3ea93f30f9a1f2c9e787d30da64cc49c187cf260e456c3e793830faa4f3c3e986d30f324fcc3e687cb041238740fa814726d2466c8688c871f1e43949e380811bb9456e3248d790d563faa9c1d3310faa4f3c3e986d327e61f343e58e1d03ea051c32493831af23fe49b4915b22d61f3c8ae9131209e00e46c88261072244cc79b4d919c3a1f549e787d326624e0c9b493f30f9a07d40a3915b00721b4c6bc86492262413c3e587cf041235546c88ed90eaa4bdca3591b91b4e521c665817b02fa3e8a998c7d5279e1f4c369879927e61f343e582091c3a07d43e887cf266202049a48fc725724e149e383dd07b6515c8b583eb073e4b8c01c925ea5731f549e787d30da61e643e593f30f9a08243e792b9266202043e88e1d03ea051c8378f852392456c9e38f0d01523edc7e54fc78faa4f3c3e986d30f321f2c9f987cd04121f3c9988fc70fa201d46348c6305e2411470e81f518ae0caca3293e721ca04ac8b593c523ca4f1c1ee8f85258e4824670929f07ea37141fc5331a7e61f343e587d1208a1f3c9e78e1d03ea1f5499892e328ee00e419583b104c23acc13f52e38ee21f543e986d30f321d4c9718d290a76389ca1a8599260241f430487d50fa648c43cc87071f094cc69f987cd0f961f4482287cf0faa4f3c3e986d30f32315c19593310c7218dc9808ca91ad23574115946b24814cc63e787d50fa20cac9f987cd279e1f4c3698e1d26621f543e986d321964b6c71787552872519c2988cf10cb61c1470153319db24bdca359331290d330e6cb8e0ea5731f549e787d30da61e649f987cd0f96082470e81f5028e321c2cc859726d2456c6aa929301424ae27e3c7d100ea1f549e787d30da61e649f987cd0f96082470e81f5028e02b4968936923360c7c643906f1f1e4b1c9e3808105e23f1c17082e32146330c185923921ca00b483280e3270e05e464753cf8faa1b749e787d5240619243cd87cf27e61f343e582091c3a07d40a38d791c2a3fe47c2915b1aaa4f1c05080a722ba44c46c887c5209e00e49fe9103278a4ddc0958ebaa2070edc6f991031a3608cc70d905b023e05da75dc2431d75480e3ea86dd0f9e1f2c9f987cd24064c1c70e87d11f1608240fa81470faa41140408f651c3e02a46be92c7270a455c87a83dd07b60c9c19780c722cd35f63e587cf0fa238747c5920327e61f3498386311af93d963e592030fa21f3c70e8f8b27e61f3498390450c621f540d28d7d1eca197432d923aa4071f5436e93cf0f9e38743e88f8b0c624fcc3e687cb03ea051c3ea9203014202a405392a90f8a3d84a58865d0cb6455c9f5906324754fae9f592c725523e2c8778e11047a08d4a16932325f20f441e98e610676391496e904f212e03149bc54b18f9e4f3c9018e1d0fa252c47c551578cb61974318875b22ae36847638748a4071f3c70e87d11f1618c49f987cd0f9608240fa81470faa387c0d281a71eca480c32e865b2475480e9e787cf1c3a1f447c586310f96480c3588fea9ecb4a747b251e997c62efc5e79158a79f38743ea93690dba38549f987cd0f96082470e81f5028e466c3e790d121ca090c19987d50dba4f3c9b487d11f16514c3188ff127d647a4630812122f1384e6e68f4ca69306149a44d7d98c631a43e880751afa1ac47f55179a87e3b628acd20b22b14dd69ba91789c5f38bc3ea513d86ae44f2717c6d31c5d3f1e3e8807505e23f1a70ed3f30f8e38743718e130f9635e47fc930f0ee24b6a987c39b261d384e70e86e30f8e1f549f987cd0fa2384c3e786390c6e4c0462b8eb306561f2c10492031f3e1f2c31b87d10dc63abc418934b24d241d47e78d69194e33fc896920125253e7e7cf89c91bc6384c9f987cd0faa1f1c3e887cf0c62285c81e8c571c3a18e43e590451eee2f2c7ad8beb1fe22d0c73a8b2f25d22bcc7a090311cd640d431d832b1d6645ec516863726022b7c52b9185240a1f3c3e393f30f9a1f543e88e130c721f2c90182090c7618c41958eb322f618dc9808ff11c3a1b8c347868d0d220ccc89a947d20ea348c1f683f123ee049c17782eb20e64a340f981bd1f4e3ea4074810f1b0e396a902cb67240a397c71352058fa239d459786e320de49a45dc920524c6345481f92cb1e863b4474d936325aa3d22709c7d11c3a1b8c3e387d527e61f343e787cb208a315c709839b261e3d6c8e48f9e9c271f1c70e86e30ee24b6a7cfc7d309fe1e643aa8f9f1c265002865c7d5219638bea1c85310faa1e64a1c852b286938763e387d527e61f3470e8e2f0fa613fc3cc86d30eaa3e7ca0087cb04121f3c70991c90b32165c91291331a7636843b88cb2a2671f543e987990da61d5427f8f9f2802384c2cc8597252647243e5920327e61f34104872721464ceca4f93c70e0a3a4465983eb07de0e7c1c885311b4244cc8b78d6b282245ec79287d119ee4284150941c9c271f54a3e8e071a76197438287091b42384c6594e2f9c3a1f1c3ea93f30f9a38bc36e8fbf0c9238546bc933b23921f2c9e38209244a1f3c9019305293e))) (q (ReplayFast.packedGroup 6 0x3ebe7d78ddd24e548d67f886491c2a35e43e58dbd1fae3e148e48e83246a021c10593c7255631d466b4ddd9bba4392939c6dd0f8a49cc7d7943119213dce3e287d10f96082c04392d9067202dc3cd845d1b7a3f5c7c29047278e472466bd309257a358411e82f919ae3dca93ec7d10faa19243e886ab0fa249f42ed8eef09f21f543b885251f7a397c36e845d1c6e4cfc2138d5f1a721cf27dec7d50f363ef2777d27d0fa21aac3ea8e5f0bb614943e8879b0dba117471b842f084e460c67c8d49267e3f5c65e8d631dde19d433d8d391df63fbc7a887e12216422293ec7c70fa21f543cd86dd0ee2117459687cd12821f2c23f8ff10d56192489092a31af23fe45a18d491b7a33e493e922321764d949ef909b0f9e2bcc39e8747246634dc56f8f410a7a4bdc3e98bb925864eac8df90f91e062d2c8ed936b060e09fc69080311ab244949af935ca6d71f3c7a08a571282272c6f0901b205a3b4456f8af326c6493c81293d5221a325c735903b0f961f1c9b58dd123414d767658cdf26b937466e8941aa3b73f6c8a984d102424a3a8bacf43242245d2a0fd41f276e476c68a51bf9396378452b91bf269d4eae52093b71e8e4eac1414d57969650de812927f24b6319c9788f431d363d24908901717ba50dc8764dd1945a272c52b8dd0a343319c9788f431bce46847a44cbd9a9232f2891d20b18ce41067a19211208133e63ea86dd0f563e1287dd0e521f5468690890171c9a3d565e590ec9dfb3bf44218f549e2341345ef4dd19a9a285c6f24dd99bb2375c8078dd114ae4fcc4ee4ff79a9e470478f90a09f2b1f3c1df82a31f29463e3cc87e1231e177c7fb4fed8bb63fb2930cadf24c147ae21791ea9b57406c6d58faca03b40745e08f109cf32f9473c501797ca405a6e0cbe51b813f165f18e78a4232f8c80b503797822f3a826cbbf20993d0e5f58f42a7d34fa481b4e6b9cd640da81ad3e920694ea69d49034a5cf4b9c59c53bda77a1f1a78acf150f9d348e69187ca992332443e24f579eae1f1279ecf3d24214bf624592fca5234a443ea5055a0aa1f5289bc1a5226d49ae3ac926a996f04bc1e58cb6a7974f2c7e254a3884a10e4a5152338fa21e8c3239232a2d3285c4a089cb1bc228843e391690f913b9e4f789f11a9e3b9a9a6c5db26993c3e8b989411e1d50a68c994b4a967097ca595289a51250a2994d2bd1ac13e0e1358f82a9674edca598d149e5b3cb46a651eb887647aaa11d2f71e894a6694c87cb0412508a856c427215931ee3ea86490da649f4911912118f6431a7a8c5750af23d42855c65124454cd63e5820b010e4cd41ef833721564ca48d05423a84633e26ebcdd71f59517622e825f0faa1b4c3cb86490d56517423f91651af2488c34f8ed90d7a1b0497b874b0ea2448c2ec87e11aae4d0475c925321460c74964512388fe1aac22e94411f12448c6908d5726823ae4851939f26394b2685d8dcd04fe10f49644c7b8c164f0aa14c261285137ae9a887caa6b7097c94c83ab068a0f041f983a102c24d6aa11d0e528453a269db8d15277208c426894a8a69b15dc217934c9e1f2bcc7874e438bb610cc3588e42a8db06fca364ef59dea32241ee8e88a283255c8a089dd13961f1c4a08deb22aa3cd27becf7d0f8938f63ea86dd1c7932066408c7a9bd7272c4ab894113ba45047408deaa28f0eb41a291469a332d0c73a90d8a8bb1b4ca2e4de592821f144aa91731bc94c465a1931099231f2c19b820b25b24af46484de99bd234646e84d99878a36628f5c4d1054e47aa6bdc7d11af64b4e22e8f889d03255c3e294851d0145a64a09168a3fb4af498491fd268d4ef68928d211ce63c1422b8187277a12a29ccd399249d47c63ea879923e251f28d2c6b10faa11fc74c8631234a1b748ca92d3236e3a5488e93010d8237347058dfd2606448c3f08d3d224a17642f3928f1a42169c71d8fb0a13711fc89386b10faa4e847a68631234a1b7429a909b1c4e1a7c99d91070d821ea472e8e8b0bb2179c87e90bf2272358c9e58d749f231f54324879b0dba3e428b4d169249a3a32805ca2d128237844aa92df20164da271ec7d51e9a14d429d8e3c9ff714d47fd4d23867a4af46914e079a7e381a841c6bd0d82449c67986b10fa61e646da90831d9643f46a291250bb2177c2148e6325c2433c7cc52fd8f9a4aac23f92fca19f182486750fd88ae43f2698cd310e353cd66a68f35278145a67468f5f1e6a272c8b44f09968639d478450b1a55611fc761524d92da25ac92684e121614da651a93b29c87114c72150e19a42449266fcecb0e5a337a6d9c22d06963c6a66fccdf1d9531ee63d9096a013255c6f25113828e097c02480bd2225399605e92791eb63992806d00d20122cb473a8dd298bb431c5974f7d81663df29afd35f18ba33e29afc33325324d7a948c6452521407e81e901e9e7b0eac1308233053e0a1a770c2a51dc133ae6758ce909123cf2977c2a525de133ca544f579eae36cc6b0541ba836374a7abc7c5020a3d5a6dbd3c71bb936c68e08db0a6ab4b1c3229354a0ab1e3482a4d2793ba349a70ec9411c3945064ee89410f8e272c80991409b6325046d84ee1806e39c26d8c7c512aa36c280ac94120295226a44931c9d533aa47708db6a2834e9c8a090e09c3b1f144aa917322a1349e3e389c91ebe349a8adc6d32661) (q (ReplayFast.packedGroup 6 0x45f48518df6a5e3490c6338bcb25e239348ba5249979641347269158a7534ea481a90f92492491c916934ea5334a645e5530b84be49da805cff10ee2402c29287cd24fa1f2c64687d31f1a1d1497b82370e7a4a8c3e7930b2016323493e87d31f1a14943b8873d25461d143a7875925ee08dc74f87d4a6171f141058f7d0faa512619e87cb010e082c31b8f8d1cbe4c049498edf2892359c9a3824321ca35749858ca1194e3f4a74fc47f0c6e18ec2ed8e5f1c4e4c0494984531d3e13542698e8a9f1b1b743ea4e8b9d163e347b453318ee21b2c998500b9fe227744a089cb20261f1c52b901b1f5a40b4768910d145a1f2c93e87cd168639d480587c512ae021c3ea86dd0f9e2bcc64b8f4126a20cf49cb8ccd0f8a1f5436e87cf067a021c15692d928463772666cb671d7e1f4c5dc8237076e4aac597941324c639fc6668eaf2676285c8b491411d5a3bb47818d56999b0cf43e593511e821f5436e8087041639d45a189dd1282404c80d8fad205a3b443b88a2d268e3f2c6668daf04864704872900f193a348c7568713277650dc9e093e09cff1f4c3ea93a10dba1dc49e3933b0cb6197471393011c2648ec6e685071bfa39fc972863b0e3634f46d78fbb1e8a457c80152ab8f8a0cf43ea87cb010e082c3248ff91ba24cec95593c718ea47f275fc7d50dba1f3c19e93a10ee21e647fd94351c4e47242cc930126763afc94993e3278e14249a38daf1b4a395a6eed33b278e3774a4054238dba196c32e868f2475402e93e8e75168627744a089cb20261f1c52b901b1f5a40b4768910d145a1f2c23f87cf1e821f5436e909b15e6325c56f9363206a402c9a88bcb284649f43e587cf20164d445e5833d010e295c4a0901b1f5a44348168ed10faa325c7a08b431cea426c56f8af326c640d49d089dd1396404c3e38a2d0f9a0c741568cef016e499c1f692a50fa62ee411b83b725ae415c8be8d2105420a9c7a38b2f2732346481d903f046e082c77a8c891e0a07c464f810309a210ec7ea85891f4d40fe81f8f431d363d249088d431e123c0c87c93b3142e430aa11cb671ba22cbc9cc8d1924fe362c921925b16963c0c87c93b3142e430a952c7d527421b743b887991ff650d471391c90b324a94701948f28465202805ca571282406c7d6910d205a3b443ea86dd192e1f3c7a08b4324fa39d484d8adf15e64d8c81a93a108fe45cc4e587c70ee227745168955201643e49e48d191aa249f43ea909b15be295c4a0901b1f5a40b47688af326c61f3c7a087c722e6272c80590f9279234648868c97168639d481a93a10f961f3418e8cef22463e0c9af9057179634847a38b2f275e3c0c6d18b4b1e1240046c58dd32485448e3e6912307da0fc43e587cf24fa31b41998cef055a1f5484d8adf14ae250480d8fad205a3b4436e8af326c63d043e391731396402c87c93c91a3225548868c97168639d481a93a10ee2277451687d3176e1e647fd903b286a389c8e485992602380c949948f24964f1c97b939d261a3d149e08da325ce3c2491a8bcb049244bc09492f91f2a0bbc6638ee4a24749f43ea909b15be295c4a0901b1f5a40b476886dd15e64d8c3e78f410f8e45cc4e5900b21f24f2468c910d192e2d0c73a9035274211fc3b8912324fa1f5484d8adf14ae250480d8fad205a3b4436e8af326c61f3c7a087c722e6272c80590f9279234648868c97168639d481a93a108fe1dc418e8cef28ba415c690904108ba1e6c355864921764b4c6bc84ab0d3e33e482a91050bbe135476584bb09721414a3c50418f9a1f2c3e387cf24fa4c7405e8a571282406c7d6910d205a3b4464b8f41168639d484d8adf15e64d8c81a91731396402c87c93c91a3251749af8bcb165e4ebc7818da316963c248008d8b1ba64102891cb6724fe362c8918dd1165e3c0c5a5925b2342490c5dc8bcb0f323feca1a8e270b324c04701948f0e221bdc917512396ce1f549d086dd0fa6448c3cc8ffb24b650d45a5859918ba3c0a6a8cb671ba249fc5978d8b1e062d2c92d92431796482c72692af1e863a6c7a4921118ce52445dc93110f323fec6d194351c4e4f042cc93011c0633e4949948f0f5235443a88ed6a4171f4c5db8eab2416319c8ba4f478faa1b7423f845d0f361aac70a8649217635e482a92d3095633e488285df1e8e168426a8ecb19be14149e54dd18faa35e4741545d8f9649f463687d521362b7c36e8af30f8e45cc52b89cb201643e49d08f411cea2d0c3e98bb728ba1e647fd903b165e50d47138f030b324c045a58f092526492c89194971ba1490e9da90431e863a6c7a492112486405a9d7c7c522e625544e587c713ba28b44a08f35142e3792855d0ab0fa93c5e78b93aea83311fca0c532b8f9a1f2c10486dd1ff21e6c0a386ab08ba4cac803916b288e4a9c690863f2882341c9b98d1d1ac6165c2cc90c7273e4bdc1db8fe8a2471f4c5db8eab224541068d093b51772410c7559040a46b1f4c5db8eab1b63350c90591749b3b1b743ea50f1a1e236746d89000a4fb49f429287710fa21f5436e8d790e7949f63ea87c70fa21f3c35587d10f361b7493e87c508ba1f3491a87cd24fa1f149cb87d10f361b743b8845d016e0ce494887cb010e4c9476190a91d4e3dcc32792c70ca24d5491d8dcd1f5e1df42cb93011a7e340c68084ab09ce13846b185051a61) (ReplayFast.packedGroup 6 0x40326d9c7c50faa1f2481c902d0fa21aac324879b1b660fcca3e8feb0b32165c9494db38f8a1f443ea87c908fe1b746e88b4315e625044e587cb12aa28b43e2917313ba37a46eb8a172186406c7988e0f1bca37bc5968ead0f9e3d043e387c90fa21f5481c86dd280e295c79a8eed1e062d2c81293cd204e40a464b93e908ba1e6c32486ab1a924484851902d02a611fc1308db316862bcc4a089cb0f96255451687c522e627746f48dd7142e430c80d8f311c1e37946f78b2d1d5a1f3c7a087c70f921f443ea90390dba501c52b8f351dda3c0c5a59025279a409c8148c9727d211743cd86490d5635248168153076211fc1308eab216a4e9456f8cf5276e0a7c878939d1b164034a13901122a63f6c2688d07251e44949538cb11a423b4a6d9c7d3177236cc78d903b069a49e473b92a71a0e421465e8d7b242e39cc6ed8d7115be33d4806915321e2445680894278f9e509c8164cf5a05a09841d88cf52586428c88a5427a55e52447e290371d362f2c7a494271e23377c5db8f109dfb3bf4a0c4ec18416021c05b8ec11e7136ce6d9902ca18325044aa8de51d693f7681683ab07e61f243e8845d1fba0d341a592790d56430486950ad8d5642b2a3dc79528f543068e490c0a7170d341a5938a9bfb1f5432e865b1b9a1b7482b8e27260237f49728e00a11b0abc158908d269540664ab8a170f92250480c5037a06e410c73c8dc11d35342e81c87d4a2a352446f34d7f8f5635fa6f3d0431bcd33ee2cb8cfaa0af1f5436e87991ff63512915d0011ba647a26a2c7d5260250d2825d463273a3de49e38e06a63311fc3ea85d10b264c64a4d538ba1ca34329d2c6490d5611746de90b5050e4e94184938a9a571f243cd845d0b32194423c8d2b19794dbe81683f3029609a405e80bb265a3d6c6c0822d21ca4dbc6ae4d97a05a08dc7ad8f1aa3d34ed43e98bb71d5647a26f3d0371cf2379c6e0cf491b822f7c6cb904aa7f31f3c02093f8a1c31344870534d9cbe1f4c36687550ee214949a68d451965365e7558bb89b5736ac6cb534d89fe1d54292934d245540b681687c8a4c349845a5507b968639d43e78f41206943c65a193d521e241ea816cff12059401611b83b7200a415a80fca17203d4e364a08fad145a1f2c861934f271a364c7999150a05b40b42e887710a72122c3e587d51a1640e42c986dd22224e8439e87c51f2e337496287cf0c76021c10587d1295e3df4a4e833d1bd63afc3e9823728921f1c73f9347047a090c14690e529524af47ab4f7d84163df2856c4892159360e23f86ab2882360c25e869a9b6b1f4c3cc86cb08fe1d4c6da8cf30c621ac484190b923523b2c89292a718d618fc90352718f9637cc09392711f4940b67f8902c9d0347aca54530b863a4c2a80cd0191d023cb2816c7d5205a1ac431887cb0f9a402c3e790b11d86426c8164ec38f8a3b0c05b8e951d32384aa33c31d19de3b847bc50b98d62449c85c502da05a519c93e87d51d661b743e787cb0f9a402c104877126624e842928e9f25b632bc3e28f7d2891519e3ea86dd0fa61d543cc94671c5e1f5436e87d30eaa519c2cb859925623a44382933a9c5f38bc7c78ca90e1214ac70c52efa5de322274fcd4725ee1b743b88d4727424b6c3ac874f1d3d40b656f900b0f9649f452b89412036272c6f0902d1da23e0c5b387cf1e8242c43ea86dd1ba22cbc8a7927f1a32493c5799362a29f295c4a0901b139637848868adf205a3b448d5927d1cea2d0c80587cb0f9e42c47c187d50dba374459794131e822d9c3e390f30f9a453c7f98eaf05620abc99d93c725be0abc3e58087272e43ec9a552dfa5be403c57992590faa1b74104924324164bc45e58bb90796092489b8ff520de510c63882d91b9d3fce52b89412036272c6f0910d15be40b476891ab24fa39d45a1900b0f961f3c8588f830faa1b746e88b2f28262d9c8a78f410f9a1f1c0a390f304122bcc7f9925b16963c0c87c900f25be4d4419e808717963afc91a8bb9046e0edc6d88e7f17b62f747e58cbb20061ccc8f08df31ada00dc7758fb309c2413c9de4ff38faa4e8436e900b0f9a051c3e5820924fa490c90592f1179644dc5dc83cb025e0f7c7f98cb70f323fec7e594351d7a373c850808523393e0e52b89412036272c6f0902d1da21f1c56f87cb0f9a402c516927d063a33bc6ce82ad142e430c3e78f4121620ccc57993631f06511c04390db20aa2cbc9278d191e123c0c87c934f283e1f4c97192a49f07295c4a0901b139637848868adf205a3b448d587cf1e822d0c93e8e750f9a1f2c80582090f8e1f545799363206a0ccc88990b1055a3674677831d1f064cd404380b7009603f45e590db09ae4154597924f1a32362c91a83b720ae4b5c69091250d0e37727c1ca571282406c4e58de1221a2b7c8168ed123561f3c7a08b4324fa39d43e687cb20161f1c5799363206a0ccc8588a171b3a33bc18e90f3145a1f144aa8de522e6376487c93c91a32362c7c19055165e3c0c5a58dd32002368c6a68d9326fa507c7479190a88f367467790f315be25043e2895522e641546ec8b2f21f24ab47818d191e1146465e59234a0ab1f5418e814708ba1e6c3558e150c9235e482a919119f21a7c95394470d7a4294a208d071a42134c82b87d321021d2c8c74f83a486482c7c19298a92f364c9db9497261a)))) (q (q (ReplayFast.packedGroup 6 0x4cec94e8f5b1cca4f1c8728d2d28cd3c465b3927f1b163c4435891432432390c7138e9d1abe1a6c89c84b90976443a788cb2f1cea40b41d887d5272a295c2ed847f20721f3c1308f4115e62d0c56f94a121f23a247818d4d1696368c92d931129223c446f38bdb17ba4d341bd8bca9dfb176c23f87d10d5619243cd845d1f1235242a28efc9bd31f143e487d5207240b43e381531bd241541f98b67142e28b44e58de5128225548b98dd72186406c7988e0f1bde409c8148c9721e637646d98af308fe1f2c36e93cd20f637445978ead1a3249fc6c58eab07624692755d02d0faa40e41f98b6715e62cbc7568d1924fe39d49f98a5704121f3c1e3826127f63d045a18adf21f23c0c5a5925b1d56507c6a68da3262252447e69037068a2f2aa0fc47f205a0984a0f4fcda922492481b8bb917963f340408dcf23e13aae81683f316ce0fac1f793f314ae1f3c1e3826127f61f4c5db91e91d56319c8ac839b17964134645824926224e246d18d4d1c623c7c68a50559282406c4aa87c522e6375c7988a171c1e409c51690c3139637946f79029192e1f243e38de921e6376457993cd1b6641ec3ea90390f9640b40a983b120aa2cbc7568d1919fa1f143e48a17145a272c6f2894112aa45cc6eb90c320363cc47078def204e40a464b8de90f8e43cc6ec8db315e61f2c82a8b2f1d5a34643ea87cf279a41ec73a93f314ae40b41e3826127f640e40a983b108fe3d045a18c6d263a444c68a80bb257e353485b8bcb1dda2edc6da8f032076511c6d18b4b245533f65b3927f1b16469482a8b2f0faa1f3c8168cfd1cea4fcc52b83c704c24fec81c815308fe3d045798b4315be43e47818b4b24b6428488f8bcb276a379c9888da3283e3532850d02d0f9e09843e991e91d562f2c7888369262242848478da2a83f4edca0f93b928de413c87050558f9e1f5481682610dba40e423f8dd1263a41549b792e29b671f5481687c70dba40e423f87d126560fcc6e8532b8faa1f44324845d0f361aac7eb8d492242428c9f9932a9bd3250480d89550f8a45cc6eb8f31142e383c8138a2d2186272c6f28def2052325c3ea87c9207240b43e3815307621f2c23f87cf1e822bcc5a189dd1bd24f346d98e7520f646b41f98b67228e40b43ea87c9207246b41f987c50f8e054c1d891a51b661f3c7a08af3128225543e291731bae285c51690c320363cc470789cb1bca37bc3e589dd1bd24f343e387c92632295c79a8eed279234648139029192e41ec81687d5207246b41f98b6724fe362c7558e75168611fc3668dd1165e3c0c5a5925b255e0fac1f7826115be52846d19311292240dc7e28bcb1d360e541248f492712377c5ef904d176e40741ef94631a9e3fdc7738e112192071c711501da03a4edc6c9937d23f1451e3e98bb919c6498c52b8f351dda4f2468c927f1e462cbc7818b4b24b6492498891a51b4549266339249206d3c8e3ea902d24ea3a0a8d6c941203625543e291731bae3cc450b8e0f204e28b486189cb1bca37bc8148c970f9627746f48af3279a36cc83d8e750faa1f2481c902d0f8e054c1d887cf04c23d045a191ad165e3ab468c8f2316ce49fc6c591471b662bcc4a089cb12aa28b43e2917313ba37a46eb8a172186406c7988e0f1bca37bc8d68b2f1d5a34648139029192e4f3483d8f2316ce49fc6c587d50f8e1f3c3e490391cea40b40a983b104c23d045a18eab2632295c79a8eed1e062d2c92d8f11262246946d151478fa62ee48a38ce31796295c6a18f351dda3c0c5a5925b1bce4c448d28da2a6331f5498c865b29353c4695794911f8a379c74d8bcb1e92451c7884f23a35a36cc3ea87c9207240b43e3815307621f2c3e7826106660ab418e8c6d263a497405e80bb1e4636cc3e787c70f9240b418e826129663f0c77092e29f8752cc3e487d50f3236cc579894113961f2c4aa8a2d0f8a45cc4ee8de91bae285c861901b1e62383c6f28def235a2cbc7568d19204e40a464b93cd20f61f3c7a087c7263a3f0c79a8eed1e063c246c58b43169640e405e902d01764a245e58c6d0dba39d40a9904b1a2a3c548008dd31ff646548f490571c4e08dc7ad8e65259a459469693ac9e471f4c11b929d21fe3b849968f5b1cca43941de83c51e4634b486b83d11ac238448c08c95231552ce3e487d50f323aac6d98af31282272c3e58955145a1f148b989dd1bd2375c50b90c320363cc47078de51bde46b45978ead1a32409c8148c97279a41ec3e78f410f8e4c747e18f351dda3c0c7848d8b16862d2c81c80bd205a02ec9448c6d0dba39d456f94a12966412c8069114a35b1f543e486dd0f8a11fc6e88db30f9e3d04579894112aa1f148b98dd7142e28b4861901b1e62383c4e58de51bde27746f493cd0f8e1f243ea90390dba501c52b8f351dda4f2468c879b0c921aac816815308fe098498e80bd017646b46cb92890fa6525c78492e71b461844942912727a642d4a428f15242e4084703867327b942d63e58c6d280e295c3ea879b13961f1c516904b1a2a3c52a4bc941203625543e291731bae3cc450b8e0f204e28b486189cb1bca37bc8148c970f9627746f48af3279a36cc83d87cf1e821f1c3e4940714ae3cd477693c91a322edc81d87d3179631b418e82ad06661f543cd8649205a09845a192e323d23b2456f94972942368c82592e71696) (q (ReplayFast.packedGroup 6 0x37a43e587cd205a416497e8dd099d733ac83e52aba55611fc6e85233a46642c49f987c8a1631f343e590b10f9a1f243ea87cf24661f443248de904221f2c816833d00960f1c7c9939721ca09849fd9409281a479436e8f5923ea4cec99593c707d636f2858c7c70f921f443ea86490d5648cc3e790b11bd20844816833d009609848fa879b08ba176c7eb8d4924aa341c68e8d631ae237cc94192569b7b36348b05233a4661f3c81687d50f9636f467190390f9136f63e48b4315e61f3c7a089411f5a406c52b910d20622cb44ee8dab1c1e3b443ea87d108ba1aac6de90ad0c921e6ca3e8dc715be4d8c9278e6b263a2ee47af92330f9a397c89093011a7240943ea86490f3651f48e48de90f96021c2cc90ad1c064f1c65693570bb6082c81683ab0f9e09840a9929525863a0c6c192a91aaa4c240b590e31ac140964e49013201e43e47818b4b204a40ec8e48de90f96021c2cc8e03278e32b41058fab1a92176c516902d142e4a2c69394191e0e47b480c89571efa4f546d190011ba649247ff901116ce4df47604dbd8f9236f481c87d49b7b1f1c3e5902d24661f443e787d519c61aac32487c91b7a50ac6c0c7d50f3619243558de90f96082c04387cf067a40b413086dd1ff249d46e88d811f0a3fac95493f928124f1c984945ea4671f5491990390f9148ce3e987d10faa1f2422e923318f642b49754c7b8faa1f4c36687d10f92501c3e587c718f650ae6f487cf272e021c3ea902d016e0fcc94a942b1b6e3e4298ec7d10faa1b3491990ad217537a63e2847f0faa1f246f4931d269a1ac470692191c863a6426a84d30dba344c3188da10d8212e48438e470b2e3c829a6d02d269a0eac3ea87c9207251ec1f583ef263a2d9c3e287cb1bd23bf49418e7515e61f3c7a0894112aa45cc6eb901b1e62285c9f98a57204640c47078ed104120f1c13093fb0bb628b4861847f16862b7c744936327524d3c87c93c91a3249fc6c58fcd046e40b41d587d520721f2c10485db0f9e098432490ad0f3611747c4947d242649dc8e485990576380c9e38fcb24e13f365978f031696496c1cd8fcd2622368c6a68de513921f5481687cf04c21b7472f823707560f1c9fd87cb08fe0e6c95b8bb918ce3bcc7668d9f196a05a470891bb0506413c64291eb294e02047828e611fce3d52779c7d5205a1f3c13086dd1cbe40e41f583ef0f96082467492931de6389ca1a8e03293e47249e3906126da49c48468fca9eab3d548ac4ce98faa33a42cc9434a56f1dc429287d51cbe1e643aa92b6a69b1f543e487c5269a37a2a3dd31d0faa1f246f487c508fe1b74a3d8d210d6248647218e991a2618c46d086c10972421c7238cfa9a432bcc3e78f41128225543e291731bae406c7988a170f923bf49f98a57204640c45a187cb1bd24a0c73a902d078e1f54130903902ba1b7498e847f1a4237445979413223e2f2ca3d823707562d9c7078ed127f6176c51690c315be3a249b1934f249e43e468c8f0324fe2d2c6c5925b276a1dc46bf8f630a4a1f5472f86dd0f321d5495b4f63977243b48ac8f631d023c12690c7c90f8a34846f4531da05a1f3c13087d50f9240e43e287cb1bd23bf494183f3263a02f40ae83c701764cb49a652838f924fcc2ed847f0faa40e43e787d10d561924856879b08ba4a0c7f692c11a5641c46af8fdd1e753bf66f487c508fe1f543e49039205a397c77e83f3204e450c72191c6a04f250480d89550f8a45cc6eb8f31142e383c8138a2d218638746f79029192e1f543e48de9272a295c4ee90151f3a2bcc9e68e5f1dfa40b481c83f3236a41ec73a8b670bb61f2c23f87cf04c23d045a18adf21f24f2468c927f1b16430423f8f230f9143065978f031696496c86083ab24924c446d18eb51a9a2724a508e88a36b1f242ed847f0fa21aac32490ad0f36117469591b4a4931f5472f924917721b343cc87550a4a1dc495bd2b71966166465450c1a69a1f5277ecaf3128225543e291731bae285c51690c320363cc47078e1d1bde1f543e48de9272a295c4ee90151f3a4f348139029192e3d7c72f87cb08fe40e43e78f41168640b477e89c921823bb49e493e9288239d468c90af165e3c0c5a58f091b1652446f487d528a61f3c7a08af3128225543e291731bae285c51690c320363cc47078e1d1bde1f543e48de9272a295c4ee90151f3a4f343e590272052325c77e89c921823bb49e494411a322d0c9f490af165e3c0c7848d8b169639d47af85db08fe40e4816826115be368c8008dd31a420eac96b935b1d122f2c8089150a9232d9c92d8d21253a52449888da31e1e450c7219127242e389c6af8e9d1c0a44e2a48c7cf0faa40b4a488de717961b742928771285249246b38bb90eaa32ca690d34d0fa942be3e287d50f9237a4a2085db08fe40b435590ad08ba42bc7f68f892582348483894331e4541c63e4845d0fa61b3483891ef25d551063e287d50f9237a472f85db08fe1f4489086ab0c9242b43cd845d288234ac7028cbd09aa134c6af84f91a723ba42dc877119f2433471f4efd95e64f343e487d51cbe11fc36e87711dfa41ec78887d50f9240b43e787711dfa1b741d885db08fe1aac3cd845d1fda3e2496085491fc24c2c6e84f11965e3ab468c8f110faa1f3c36e8e5f263a52247798e270faa40e405d80bd205a054c3e7934d1d66) (ReplayFast.packedGroup 6 0x2049e38cc71f56328c0df83ef1d8950be3e39317007252b473881210c6237cc358942f21e9450e89d91431a81364e6c9937d23ce34528eed1bd00ea4772a3ece5f1c4e51f291ec6cb065648f497a9444a45315dc9144ca3a44a328c78650c3945a285c8614f8d8faa0cf4043820b01423e34a2987c703ea458c7a693a10a7a14d47138e1f267643949e393f4a2c7082c822929d22c540ce8198955014251c473b8277008e037c7e0512b8f8a02847be9470a8071f543249402a2c702848b181a522553cc63e48ff11e621f54a298f6f177237a481687cf04c2478c97f8bcb24661f24685905916ce2bcc19e91f50f964edc9f98a57142e28b44a08f5913923784861934f203640f49658ed11e622d0c73a901f2052325c7a093cd206a1f4c8568b2f1d5a346493f8d4324c60f1c9fd8adf21f23c0c5a5925b249243b498891591b463c146a6915523d640227b7c7c91e621f5436692b69eb340b43e791e3078e37a43e58d0b1eb24fcc10a833d04c23dbc121940923ea012c9fd940d272e439463483eb03ee45b2634c7cb042a479463482a125ba3b3c0f8946c9e63250480d89cb1bc23cc4707902d0f9e09846f4833d23c60f1ca0493fb00961f2c10a87c7281a1f5436e814b23ea4edc0438a2d05423dbc1218daf25fe48cc73a8f4115e62d0c3e48a171a164fcc8618f59272e295c9f8934f21ca443464b93cd23ca40d46cc923315e61f3c8f193f31c2e2cbc7568d191bd240b4685905916ce49fc6c5833d04c23dbc12187cb272e43941e38f5928124fec0258215281a0bc497f8bcb23d242347149455196633aa6ccc7d31b3242341f594810ee24b7438985091fa1478e8f18d0b0f91478e3e491e30f961f3c6f493b30faa4e547be94aea3c71f3c3e58de90f8e4e5c3e494af8faa4ecc3e7902d19c61f4c3668de904160cf491994af23c6164ca4d947329064c6496393471f02090c8729480a7671f249d987d528a648cc3e78de90f964d445e591f3177240b43e6905916ce2bcc7648b2f14ae25047d689dd1b56383c76893b31ebe32b44e49013201e3ab468c927f1a8639d45a18f4120364434818941324c61f4c11b83ab0bb628b41308adf21f23c0c5a5925b249243b498891591b462f6c5ee838b0e621ccc79993c112ae11fc76592ef2952318c8f58f04995b47cc3e993b3145a1f2c8168de924661f3482c8a5712823eb43ea8a17218632b49a7918d271a255c23f941f0d62390c74c9458a83f48cc3e7902d2942507a656c7cd23e640b46cc92331cea2d0c57987cf1e82295c4a08fad203644348188ec9165e504c6f4905916ce2ee493193b313ba36ac7078ed11d5a346493f92330f9e37a43e5935117962ee46a1902d07d60fbc3e987d51cbe41645b3833d04c239d47a08af316861b7429294530ee20e541cd8adf2942502487c8cad1e064cec5a5865b1c4e496c9e194a321da3c148ac51f38faa1b3495b93b3945a295c4a08fad13ba1f1c4e59013142e4ecc91987cf1bd21f2c9a88bcb23e62ee481687cd20b22d9c5798ec9165e295c4a08fad13ba36ac7078ed11d5a346493f8d430f8e36641f583ef272e1f4c94e90e51cea2d0c7a0901b221a40c4a099263046e054c1d88a2d067a09843ea86dd0ee20e541cd93f92812285c656933b258e197432d8d231b9a37f424494a31e0a4564876925b16963c0c87c8eed15be46948a053b3a1864eca656c7cb1bd21f3c9cb9233205a1f4c94e90e5046e0ec49a8820b010e0cf43ea93c729024d1c6568c9d1f5620c49a58daf1ac2513c08f8719038e363464d82b91c660e0c8c54d998f9a1f2c6f487cf272e48cc81687d3253a439411b81530762082c19e82611b324e2c87f8d0d25fa435c95a83a12386047c6968d851d9e4a9c66c8325050e35dc73886b102163f928f9cde90f9a1f3c3e393970f96021c19e92330faa47cc8e490e529064fd28f9c9dd12821f3481687c7246639d45a18af30f9e3d0452b8fad203644348188ec9165e504c6f487cb26a22f2c6d58e0f1da241645b391f313ba25044e590130f8e28b452b8fad2766285c86151f39d5a346493f8d8b23d238a41f783eb19d632ce81687cf1bd20cf491982610faa196c32e92c707d60fbc36687cb26a2021c3b88ffb072a37349fc8cb31a46520437883db23e63bc48af8d9b27fe3b6a675d233046e1f543cc86cd1bd21f3c9cb902d07621f2c9a8820b010e416419e826128fa4cec2cc8597278e4d1c6568c9d1f5636bc11e8ceb29424c346b082b12696071c6c68f5b023e1dc48b0871926da1c9c15c83669c531f3c919902d253a1f543cc86cd1bd21f349cb81530f964d441058087067a09846cc92fd0ee2435c714938b21fe34347fd8ce9238636149c88d2d2526142476791d9258e47fc8c493c72331476681687cf1bd248cc13090590d2a4764827936ca3d337a4816923320b22d9c3e78e751e822bcc5a18ead1a3249fc8f4925b25c64982764cec90f9142b681687cf1bd248cc85687d50f36192482c947d0b3238149554ec98faa40b46f492330f9a192482c8ec90fa64d5c6c04ec98f9a40b43e78de924661f5482c86cd2555385e3ea86cd205a0ec43e78de9067a48cc13087cd0c921f2c105808720b2385c70a8ec9244647246ea9347195a3eac6d7823d1ba20fbc1f58ceb29424c346b082bd038e36349364dd1a466))) (q (q (ReplayFast.packedGroup 6 0x1b7478e90911c7a3d3429e92e30f9e1f4418f86311c821f1c1f881f5223643d4636937523723584090943f032a065c6c280d71ca146e63e8831f237244f47b34f1d9e3a4dd493a8cef0faa1b743b883f322b61f3c12f8f8b1af24fbc7338e6d0a7a4e8c3e34f8ba2b649d43e7825f064633bc3ea86dd0ee20fc41f683f30fa23e2c11b87c7281e149472f8d471cce3ac465791af1b76508c9d092930d2218dc99d930119d24f1c76f91bd1cb2524c06a9333040206f47d38d8719554e8e9d183591ee1456e93a937519de1f5436e877107e61f4c3cc915b0f8e07d401c90bb24ea1f3c12f8cef07e61f543b887d322b61f1c7fd87990dba41141998ff128464e846a2948f22ca323497b93c7261942ee3e8864926764e846bc90bb291e39a430592f71fc63d9a9bad27519de0c3c9ba4f1da4ea0c3c6775375a4ea33bc3ea86dd0ee20fc41f683f3015a4dd48488e3d22223d343e3853d0a7614d40fa87cf06663c743cd8e0921563cfc8c1935926c247247018d6b21d2181c88d919b278e36bc68782dd010a06bc9c890e71aba00b489f91b9242a3de49078e869e3b1f541f990910f8e07d47a6853d0dba1dc43e8831f18da18c478e8e410fa64bdc6b990f51c663d2c6b04e338fa604847198cb9287d4dd63b8927519de1f541f9832326ea00d43e7825f1c420a949d087d30502415c97b948ea6eb49d41918cef0faa1b743b883f107da0fcc3e7825f06663fc4a11933b278e4dd46bc94071ff23904733873d25ee1f1c29e93a303ea00e4697919b050246e466d820119a14dd693a8cef0faa1b741f9942326764f1c9d08ff10ee21f448228f79191a1f4c11b93751cbe351c73391190c6e3b346a24c8d99de49d41f987d527421dc464690570f8e523c0fa8039247a34229bad0450f8e4dd4a564f3f8faa0fcc8558f3f0c9e411a704c7d50fa61d4c70486d30c2218d431790ab20a13d2e3e38033063e07d4056911b1e9614f46408c7d18e6038c08f8073243933be3e587d519de1f443248d9d19de50143e84d9da4ea3674968853d015a31dc3ea8f4d1b1d33be3e78cef24e9363e3e58d9d007249d419187d50f9e363c8b8853924ba4b1c97687d3200a1f448d19286a2e349d46ce92d122e205346dc93f6a4bb1f3c93a825f064649729fbd275015a1f3c12f832327ed363e3e792751b3a00e419187d51b1e164c2f487c527a24b1c97687d3200a500c3e84d8f9b1e1f3c93a825f1b3a0c8c0569171217a439415a93f6a347164c8d193149b3b36743e394530fa9367693a87cf0f9633bc3e887d50f362cb46ce93cf0f8e27246f18eff13ba330c51687710a4a3d7c0568adf0646097c974864927ee3fc493594071af23fe439e8cf9056a424c5a1938314ae4efc861912b20663c2c3e98bb91da236b48d78d932452285c71094b523564ab475493a71e0a2f2ca0990d91a9a40ec78b8b4b27aa350c8ac90ed1ba6368c8004cef99de44d2a07c3b3281d414682892b31abd49d63ea92750b26467ca0187d0a33f49d43e787d50dba467c8888dcb254618dc84f92750faa1b748cf8dcb0c764b1495191110f9e1dc49ca8e551d661f149138ff12891427e3e38f8b20ae1f4a8cfc7cb24ea1f3c3b887d50dba164c8cf87cf04c20cac3e587d50dba49d429c94531d66427c83f87cf19c649d28cfc7c703ea054c8cf87c5260e39c497194a0a4eb1f5493a87d30da61e643b88ffb256e33a43e3929303ea00e491d87d524ea1f4c9e786d3256e1f1c01c81f51ff61e6467492930ee24b8c1d88153262e3b4c7e48d3d23ae19247808df91c2a1f147b68feb0f9e3cac75b90a31ade3ff47c38ce50e121ce474951d78faa49d43e993cf0da64adc3e383b1262e34f401c81f51da6054c3e5877125c61e643e887cf04c252848eb946f1ade4c1c04091f121463f848e48f870876162439c8dfb1d26363c2848c9d244a479483683dd07d633048b0523ba54648ec9f1873d0f9e389c97b853d26763d9c7f190a30c164cbca354fe39ffa1c1c7f154a184c200e4a5091d71d66473293acff10faa49d43e280a10f9e46ec0fa9397294a1b743b88e1f1f163e343e54e1f8fa2500c6bc87cb23921cf4105853d1c3d52968dd87cf24ea1f143ea86dd0ee239c470a87d09ce3054c130803903ea02841958f8b1ce252948e88fc91be546ee3ea87c723763df436e87711af24b6a7bed1bb24ea1f1c29287cf0f8a3fc43ea87d1046e1b743b892a3256e32bc96d87cb1efa51228ddc7c724ea1f143e7833d0faa09841d591bb0c92514c36e9403235e4cec3e591c9278e39bc9839328a3771f3c13092750f8e1f1419e80a10faa1f4419594532376034499387ca9c2b38548e493670f9549d63ea86dd0faa49d43248d790d563faa93ac7cf0faa1f4493a8f8b285e1bb4817542fa85e1f543e787d124ea3e2c3188ed90c823fac32e865b1c2549d63ea86dd0f8e1f44195942f0faa49d431d86390c6e4c046a3947d1d62035c8de52758ee24b6aa17c7d5285e192493a86ab1fd550be1d587cf04c21f44195942f0fa208dc19583ab0f9e1f548a1929d0c6218dc39d93010f960eac8ef832b04c21f5482290b326364adca3e914d23b94a763e585250f9e1f4494e8fdf046e0cac1d582610faa41148c994530dba397c73d941123be350485982a12542439489d8d2d1c4e3cf499d80752726) (ReplayFast.packedGroup 2 0x47247018d6b21d2181c8cd93c71b5e343c100931f1be21f1c88d833318da3d2c93782c3058235841c0905ea6eb49d467783f31e3a1f3c19992e30faa42443e381f51e9a14f49ba86dd0ee21f4418f8631223639046328f4b006631f4639826f048608bc84b835719a63892720d27519de0fcc1f687d50ee2)) (q (ReplayFast.packedGroup 1 0x1f2c93a8cef061e49d467787d507e63c747a690910f8e4b8c0fa85350a7614f48888e3d0dba1dc41f883ed0f9e0ccc9ba90ab1e7e460c7098fa126c2) (ReplayFast.packedGroup 0 0x7c91e6240e43ea4f319e62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008004000004080002000000000040000008020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008004000004080002000000000040000008020000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008004000004080002000000000040000008020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 87, 114, 157, 175, 182, 206, 219, 231, 235, 250] 0x400088008004000004080002000000000040000008020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j9.mp hpred)
