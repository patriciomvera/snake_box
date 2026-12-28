import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c63897)) (.fork (leaf 0x1021842f859) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb8569236)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x124898)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e27c4b817) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10960b414)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f636c6585b)) (.fork (leaf 0xf21a433829) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x105139) (leaf 0xc8589310)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x12222408809)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12f82e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3ac728ad)) (.fork (leaf 0xee1cc2b837) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe2dbe37a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1ee35c5b897)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x113e2026a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235464859)) (.fork (leaf 0xde1a433827) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc157b2f4)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x6604c)) (.fork (leaf 0x19a2444688b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12d8aa)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa611421803) (leaf 0xdd5b3364)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee1cc33863)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10e615266)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21b43584d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x122894)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1035ff260)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e638c59873)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14785e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe7dc8250)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63cc758e3)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13783e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe619c31843) (leaf 0x125643274))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbd5732e4)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x85)) (.fork (leaf 0x15226444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12c828)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021c437851) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x10813f) (leaf 0xdb5af24a)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xee19c2b847)) (.fork (leaf 0x1722844c889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1338b6)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac2582b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x121812)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a224446889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1005f93f0)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de3ac678af)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1288a0)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63cc5d8b3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13683c)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 12 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc4d82302)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2b44680d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfadee25c)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ea1d439835) (leaf 0x146685286))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe05b924c)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3345688d)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x110e1a432)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x140850))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x123896)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2744a815) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x105e04406)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021fc3783f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xeb5cf252)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb4561234)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1388c0)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 21 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae34c63897)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xba56d236)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c5d87b)) (.fork (leaf 0x18628c41803) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf0dda256)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x108a0f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd95ab248)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x20230440841)) (.fork (leaf 0x1b22644b889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x10a60d418)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xca58d240)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xba1340e80d)) (.fork (leaf 0x14224447889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xff5f725e)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da3945686d)) (.fork (leaf 0x106a0b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe3dc037e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x17e2dc578a7)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x114e2226a)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f637c6e8db)) (.fork (leaf 0xee1bc33847) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc357f23c)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x73066)) (.fork (leaf 0x15a2744888d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf8dea25a)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145683286))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdf5b724c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x2023f44087d)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10fe18268)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1da1b43584d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd1d9c336)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744c895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x131832)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x104a07) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xe95cb252)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xb255d2b8)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11b62f26e)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe61ac31823) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbf57723a)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x4f01e)) (.fork (leaf 0x13623445883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf4de2258)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xdc5b1360)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x13e2744d893) (leaf 0x2bf))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10d613266)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xce595242)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xbe15c0f817)) (.fork (leaf 0x340580a012223846010) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1025fd260)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe6dc6250)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63ac6d8cb)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11762744c)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f637c6d85b)) (.fork (leaf 0xe21a433849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc6d8623e)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x11620c05803)) (.fork (leaf 0x19e2bc4888f) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfbdf03de)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1dc39867) (leaf 0x148689288))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12781e)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3544e895)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x111e1c436)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1bc35867) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd5da4246)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10760740c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2022043f879) (leaf 0x149862))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xed5d3254)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xb6565234)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11f637270)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 14 0 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021842e851) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb956b236)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14624c41803) (leaf 0x14a864))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12b8a6)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x141852))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd85a9248)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xf61cc1d833)) (.fork (leaf 0x1422644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x109e0c416)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21a433849) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10a139) (leaf 0x120890)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x15222414809)) (.fork (leaf 0x19e2bc4780f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfedf625e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0xee19c2b837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe35bf37c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da394568a5)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11462126a)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23646a859)) (.fork (leaf 0xde19c31847) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11e88c)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x6a054)) (.fork (leaf 0x19a2744688b) (leaf 0x14c868))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf7de825a)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12689c)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023c440871)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x134838)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1b43584d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd159b244)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf616c1d81b)) (.fork (leaf 0x1aa2744a893) (leaf 0x153876))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x103e00260)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x129822)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb155b2b4)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11a62d26e)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1c61cc33863) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11d80a)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x87)) (.fork (leaf 0x1922a444809) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf3de0258)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021c434851) (leaf 0x1428d4))) (.fork (.fork (leaf 0x10b13f) (leaf 0xdbdb035e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b22e44c889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x10ce12266)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcd593242)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x13a2540e815)) (.fork (leaf 0x1a228448889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1308b0)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de33c5786f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14685c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe65c5250)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be35c678c7)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x116e2626c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(prev h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 23 1 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be36c6985b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11f88e)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4888f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfb5ef3dc)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63ac658ab)) (.fork (leaf 0xf21dc39857) (leaf 0x144858))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe0dba24c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be33c4f88f)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11161b434)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21bc35867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd4da2246)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e27c4c897) (leaf 0x15587a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x106e06262)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12a8a4)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xb5563234)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11e635270)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xd619c31843) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xbc5712e0)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x110a1f)) (.fork (leaf 0x15224444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf1ddc256)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021c43786d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x12581a)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xbe15c27847)) (.fork (leaf 0x1722644a889) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10ae0e41a)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61bc35863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xda1341680d)) (.fork (leaf 0x14224446889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xffdf825e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1021e43a859) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe45c1380)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de3ac578ab)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11562326a)) (leaf 0x3a03c0700d119832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 28 7 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f63746d89b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc3d802fe)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2744680d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12e82c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63bc7586b)) (.fork (leaf 0xfa1d439835) (leaf 0x145e84286))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdfdb824c)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x17a2b44e88d)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x110619430)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b42682d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd2d9e33a)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x154878))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x105603262)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xea5cd252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb355f2bc)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11c63126e)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23646a859)) (.fork (leaf 0xee1a433863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc05792f0)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x5b036)) (.fork (leaf 0x13a2444688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf5de4258)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1d239464869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xdcdb2362)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c2c857)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10de14266)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcf597242)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13625449883) (leaf 0x152874))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x102dfe260)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f63dc79873)) (.fork (leaf 0xf61cc3585b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe75c7250)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6a8d3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11862926c)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f636c6989b)) (.fork (leaf 0x1d21c434867) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xc758730c)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x14620c11803)) (.fork (leaf 0x19e27c4788b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xfcdf225c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xee1cc33857) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe25bd24e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x17e2dc4f897)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1358ba)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e6394718a3)) (.fork (leaf 0xde1ac3382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd65a5348)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x108e0a264)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x2022043f841) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee5d5254)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x11b806)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x139842)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c63857)) (.fork (leaf 0x1021842f821) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb8d6a236)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x18622c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12b826)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d2394718c5)) (.fork (leaf 0xde19c2782f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13225c4a889) (leaf 0x15787e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x109e0c264)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1d21e434867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x108139) (leaf 0x120810)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1322240c809)) (.fork (leaf 0x15e27c4780f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfe5f525e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1dc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe35bf24e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x14227c4e89b)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x113e2043e)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646a899)) (.fork (leaf 0xee1bc33863) (leaf 0x12964b276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11e80c)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x6704e)) (.fork (leaf 0x15a2744688b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf75e725a)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3b47586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12681c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf61cc35863)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10e615428)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21b43582d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xd0d9a244)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2744a893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1035ff3fc)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1478de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe7dc838e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb0d5a2b2)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1378be)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe619c31823) (leaf 0x125643484))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbdd742e6)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x7)) (.fork (leaf 0x19226444809) (leaf 0x14b866))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x12c8a8)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021c437831) (leaf 0x142854))) (.fork (.fork (leaf 0x10a13f) (leaf 0xdbdb024a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22844c889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x10c611266)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x121892)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xba1540e815)) (.fork (leaf 0x16228448889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x130830)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de3ac5786f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe5dc4250)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3946a8c5)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1368bc)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(inc h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 26 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11f80e)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2444788b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfb5ef25c)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f63ac7186b)) (.fork (leaf 0xf21dc39867) (leaf 0x146685508))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe05b9370)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17e2bc4f88f)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11161b268)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023846c8d1)) (.fork (leaf 0x10716d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd45a1246)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2d44a815) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x106605262)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12a824)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xb4d62234)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11de34270)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe61ac33863) (leaf 0x13a844))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbbd702de)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x10ea1b)) (.fork (leaf 0x13224444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf15db256)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10c16f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd9dac248)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xba15426845)) (.fork (leaf 0x1422644a889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x10ae0e264)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61b43582b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xcad8e240)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x13a2340e80d)) (.fork (leaf 0x1a224447889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xff5f73ec)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021e43a869) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe45c124e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1622bc568ab)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x114e22442)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1be3746d85b)) (.fork (leaf 0xee1bc33827) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc357f2fc)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x79072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf95eb25a)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63bc758e3)) (.fork (leaf 0xf21d439835) (leaf 0x145683504))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdf5b736c)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023fc4087f)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x110619268)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21b42682d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd259d338)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2744c895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1318b2)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x10114b) (leaf 0xe9dcc252)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xb2d5e2ba)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11be3026e)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646a899)) (.fork (leaf 0xde1a433863) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbfd782ee)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x5602c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf55e3258)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1f23a472869)) (.fork (leaf 0xea1cc31853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xdcdb224a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf61cc2d853)) (.fork (leaf 0x13e2744d88b) (leaf 0x63e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10d613424)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xced96242)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x13e25c0f817)) (.fork (leaf 0x12e25449883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1025fd3f8)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63d479873)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe6dc638a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b235c6a8d3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x117e2826c)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(finish h)⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21a433829) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc758723e)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x12620c09803)) (.fork (leaf 0x15e27c4788b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfc5f13e0)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfe1dc39857) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12789e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3545a895)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13583a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15687c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1328b4)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x2022043f861) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xeddd4254)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xb6d66234)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11fe38270)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 31 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c4b857)) (.fork (leaf 0x10218428821) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb9d6c236)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x18624c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf05d9256)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd8daa248)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722644b889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x10a60d264)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d21a433829) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc9d8c240)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x19222424809)) (.fork (leaf 0x12223c46889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfedf63ea)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da3946686d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14585a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe3dc024e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3945a8a5)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x114621440)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b23544c859)) (.fork (leaf 0xde19c31827) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc2d7e23c)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x72064)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf85e925a)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63b4758ab)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdedb624c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023e440879)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1348b8)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1ac2682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd1d9c244)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x103e003fe)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x102a03) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1298a2)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xb1d5c2b6)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11ae2e26e)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c6a859)) (.fork (leaf 0xe61ac31843) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11d88a)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x4e01c)) (.fork (leaf 0x11e23445883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf45e1258)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e23a472869)) (.fork (leaf 0x1021c428831) (leaf 0x14167b284))) (.fork (.fork (leaf 0x10ca17) (leaf 0xdc5b124a)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xea1cc2a853)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2bd))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10ce12422)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba3546689d)) (.fork (leaf 0xd618c2582b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcdd94242)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb615429813) (leaf 0x101dfc260)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x2023c4688b1)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe65c5388)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1a233c668cb)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11762726c)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be36c6585b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc658523e)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e27c4888f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfbdf025c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63ac5586b)) (.fork (leaf 0xf21dc39837) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe0dba372)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de33c5788f)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x111e1c268)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d6394718c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd55a3246)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x107607262)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023e4748d9)) (.fork (leaf 0x2022043f87d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xecdd2254)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xb5d64234)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11ee36270)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 21 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 13 7 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd619c31823) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xbcd722e2)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x5)) (.fork (leaf 0x19224444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf25dd256)) (leaf 0x3783f0600bd1742d05603c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021c437869) (leaf 0x13f677282))) (.fork (.fork (leaf 0x10613f) (leaf 0x12589a)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xde19c27847)) (.fork (leaf 0x1b22644a889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x133836)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcbd9031e)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16224446889) (leaf 0x150870))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xffdf83ee)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x128820)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63ac5d8ab)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x115623444)) (leaf 0x10e1d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 18 7 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 12 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 28 7 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f63746d85b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc4581300)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2744680d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12e8ac)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de3ac6586b)) (.fork (leaf 0xea1cc2a835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdfdb836e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3344e88d)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x110e1a268)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1da1b42682d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x123816)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x105e04262)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021fc3785f) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xeadce252)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x11a804)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x138840)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xd219c31847) (leaf 0x128649276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xc0d7a2f2)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x5d03a)) (.fork (leaf 0x15a2444688b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12d82a)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d239454869)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdd5b324a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x20238440861)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10de14426)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13666527e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x122814)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16626c49883) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x102dfe3fa)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61cc3583b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe75c738c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac728e3)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x118e2a26c)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f636c6985b)) (.fork (leaf 0xf21a433849) (leaf 0x13065927a))) (.fork (.fork (leaf 0x102139) (leaf 0xc7d8830e)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x18620c21803)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfcdf23e2)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3ac728cd)) (.fork (leaf 0xee1cc33837) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe2dbe24e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be35c4f897)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x11361f26a)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e63ac71863)) (.fork (leaf 0x1de1bc35867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x124818)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10960b264)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63cc758db)) (.fork (leaf 0x12622c41803) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xee5d53a8)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xb7d68236)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1398c2)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x249a245c91f050a0952243c255123d11fe48d87030cba11c2239c4a1125511c648d852b118619e2234c2d5059e072a1d5c91f04c209421d3c3ab074e073a22ec91700fe098407344558f721edc0e844538baa245a227c40b089b12fc24e442b902210aa225c36906d6072a224c1bf0fea10ae40a81d0883f176448b441d821e04440e7440f89821272206c49d080f0d941b181ca8437247410d8973042d10163d78922837f24943f881bf0fe90d6e48b83df00f2038a1acc35b06b2072a201c32b0662073a200cd8b1b350a6e14d8c0887f70a6c60343c9853630121e2c29b18050ef614d8c0083cf079c58e43bb83ce2c6a1d7c1e716310ea60f38b16874b079c58a420184022c3a18dc20116190c661008b0a86270804584430f84022c1a114c22915e10be61148aee85e308a457642ef84522baa166c22915d10b2e0058ae085270a4c54442c985262a1a163c29315090b161498a82840b081453342498492295a15fc24914a909a61348a48852b09a452341f594720a540fa8a2a85770a5451342b5922a1d4a0abc91302ad0aa63a48926854f1a544db8692854b0d840e542a3924611ec150c2c106390a7e34c862f0cfd0a763098615126d01a603481ca85372ff40008bfe85331b7c37086e30dca07443e387c9126d0a5e03c8070805b248417e802d06090a2e48d867f135a19f2123ca5f14c2020e2b88083124902662c08099123908a657281d715cd08065818b0502ab18fc48e8155125107be579896d15e907b658f8b2102eb05d432c891a83cf2c440ed8b1283cb2b445678aa312ce2a92005ca8d00160a441498acb03ca29e45448a9b00160a4c1028acb03ca2b345588ab315462a9454b8a87052e29da0f2cab914de256c538400b853207b41498a8b052229f41458a6d0492297412381e703de080411481e5001636646cb89ec8017002c4fd41e583ca2822114c229142508061008a2083df07bc51841e783ce2902123c247149d07b61498291040a09241348a9f15422a3c5448a7914f629c45348a5714920a6c0fa81ed145228ac5128a1901de285a14dca39146a17aa14cc2930522081455a8ab715462a945468a9b151229ec14bca6714be25545304295852a28540e98a16852b07b450c429394fe07645404291840a0a2c535420585220a4c10281f503da28ec51e8a35145228ac5128a1901c2285a149c26914950a461248a5885170a2c134824714990a2e1248a5a84d3290c0018a44849329440ea8a52848f079c1028a3e83cf07bc0f38a2e83df08040f78a1e840308a41008a10845308a41238d971b2a27aa123c00b13f108a60f28a06840b079c0fa8a2c83cf07bc0f38a1c83df08040f78a0e840308041028d951b2627a2102c00b13ed08060f28a0483eb079c0f68a1a83cf07bc0f38a0c83df07bc0fa8d931b22279a0fac00b13e907be0f28a0283db079c50581ed03de363c6c689e283df002c4f841ed83ca27fa0f3c1e703da36446c789e483db002c4f941e79402079648989fc8017243c4f74009801226ac00541e3801226a400541e18012269c00541df8012269400541dd8012267c0054007801226240054005800a251c00341db800a251400341d9800a250c0034003800a25040034001800224fc00141d7800224f400141d5800224ec00141d3800224e400141d1922a244449941cf9226243c49841cd9222245449741cb921e244c49641c990e6002a0e3c767000d07163b2800683871d8c00341c18ec2001a0dfc75f000d06e63ae8006834b1d6c00341a38eb2001a0d0c757000d065e39a8002832b1ccc00141938e62000a0c8c72f000505be326800682cf192c00341638c92001a0b0c647000d057e322800682bb190c003415b8c82001a0a6c595000d05262c9800682831644003413f8b1e001a09dc58d000d04e62c58006826f162400341358b0e001a099c585000d04762c180068237156c001410b8aae001a084c555000d041e2a98006820b154400341038a9e001a080c54d000d03e62a5800681eb152400340f18a8e001a077c5190005038628b800281bf001c28a800481bb001c289800481b7001c288800481b3001c287800481af001c286800481ab001c285800481a7000c284800081a3000c2838000819f000c2828000819b000c28180008197000c28080008193000c27f8000818f002427e800a818b002427d800a8187002427c800a8183002427b800a817f13cc00440bd89e2002205dc4ed001102e62668008816f132c00440b5892e0022058c495001102be2478008815b101c00440ab88060022054c4010011029e1668004814b0b2c00240a385920012050c2c50009027e1548000813b0a8c000409b8542000204bc29d0011021614d800880eb0a64004406f82c20012036c15d000901ae0ad800480d304ec000406582720002031c13300010186058800480bf02bc002405d815a001202dc0ab00090166054800480af029c0024055814a0012029c0a100090146034800080630194002402f80c60012016c061000900ae02f800480530174002402780620002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1022327c1db0c9d1dbe0ea807081d703ac48b40e381c6245a072c0e5122d03a6074891685fb0bf4490476d83a600ca17dc2fb124110be21789288ed710dc4944435886a24a2219c433125105960ed816480cf000c03341998332246a311c1d70c45085610a891c842f085c48e42198432247218fc31f12451da6182892086070c0c49042ff85fe24823b3c88f124d19f633e891a8cff19fc48d46ff8f1e248233cc6791235158644889268a631e4449044f58f2a2482193c32712450c7618e89228963221c493449f893e24aa21fc251123d094e129891e887307542b042f18dfe247a004c00909e90b1e21c843f1269011649388c509621642021c04500862484298891a84d30bc41638ad915b62b4456781e504d20b1c56c8acf15a2182a134c917022e2ae455f8aa904d22a32163c2c70ece1da41638a8d04d22aac54882c50c42091c15f82950dba0aec511894b14491da61638aa515522a34134476795462aa454682688ecb09fc12b419b8336246a3b1cb530d422d5226cc00909b213d228dc1d30eda14fc28d47619036208c49b46dd8dba28da337c66f1ac51d7e3378d60858f0b1c5624247848e298a310c62114e51d76492874510b21fc23adc79312411d666a38d49090a24a23abc48108ee24d23a9c92507ae0f6c49087450ff10d5e638833318e501ee0ea835700f51d365d286e7174d1d2665a8817196d1bae5d286eb174d1d1e35781bb03a200140e7473f97c60a0c5f0473597662ed45d28ba71732261c5c8473398e21eec6394731903a24da180c30112411cbe16084368e57248418289490601197622a865d03a11ca627082568e4f248c16883f10bd51c96409880f126d1136226892a8ae715bc2b98723922e03ac4a480e68e3f1ddc382c5270f21196e32d866103990a0e38f891f0506247439246f5923e09942a346ed923e0994126448d8afe17d2218c49d12550d0e0b98546864715042a182cb8646248a148c431125108a60e9851a840b19a433181cc828f051c246891a840324843b588bf0f3107be3ed87d70399079e638834318e5002e0f786ed03ce08041248b010452002c5468205152e0b2c0f28aac80170b2c0f2829115622b240058ae28ddb07b459541ef967e2cf43768b2d03de2cba376c24915fa0c6c1dd82f983da2ca2124c2f90dda0b1c564824905222aca376cadf058e2b0c55c8add15a225a456742c784922abc546826983ea2a4a124c1f5040a2a620fac2c70dda1bd412482690dba07d237ac24714c91bb63108a748dbb28d42a18a328dab2fbc0038bf08da730a40028c2a8d9f30dc3c28c388d9733841fb8ce28d2f1a5c4938d41118e34fa34bc9210d2e249c69f88c91a811a5e48d8d3f08de3502337c9271abe12c46ae42c99af6078c6be42939b0600246c24291840a2a741498621052229e2102c2c90cde091c102466f8c4229da123ca5f048e245c0408a6083db2c7c0f6891f0cde2c82346cc1d12520b0c60d42138426247211dcba504762e9a310ca6f013229c230fcacf15a2188430f81d080f701ec038468592421dd442985250f21133e490852b10a6133a33dc1d103b2073a33bc7430ff119d629486808cbf047c0e7465d8e7e1e6232cc5690da1193643a864b918222e2324c59b0a46146a0d2c92712461d0c44881a5038a1eaa323c76b117e22e21a4c3490f76248221ecd25087a349a085c68f02ba042c0e84645924e22344e9888e8c8704dc0a485f68c831fbc492415d8d160574347463f86960d140e7458f923a052c2c7435d996a32dc28b882512490a961ae82a48c6f12c44934615894624aa2f5c9230806073c024848e8bcf0b0421645dd90ee21e40e645db8cf6246a2ecc92307ea012c18e417582ea197c48f44b191ce12c449545d78bf204cc2eac60503a1028605081ce8b87118423289348b6f175c48b45b5883a073c01e80ec8b5b054410944198ef21dfc0e644178832105c0e545ab8f8a1f2c0e845a1924a1d1442587d911c6164a2cac9250fea274c3fb41338bf204cc2fa45938fe224922c8c889124d163e11082188b1b084c10b806b0b17088c0e745899042209c0e845878d5224da2c2c91f050a05a412a45838cea067c4ba81988b030b044914571886e25c4218455f8ede07322aec6ed0dd224da2a7c47b0a9d156e34989b30d21155e1b3835f0b3e14622aac7710f210c8619089228aa72d645b74551974a089c5d3454f85820ca22a6c9b50bfd152e31589268a931fe44924547849a247a2a2cd4f03be354229ec91f04fa092a28cc7691089145e65a83ad196d126638184988a2b0d3c2504513869e128a288c6571171143e6478ca08a1b33b40ee8cee8a0735a4281450b88161272284c9970949141e36e891c8a0b11543cb41e183c235ca281c1e11ae10fde43883f7124514062cf85d289ff1dcc3c844fd8e3a1ca412544fb8bf626cc2fe44f98e8e249a27bc8710a82132a279c5990ac113c625784a2891312bc251415989120562277c69b0d2513b64f088b889d31a6c34f8936899f24843c889d70f1d07866b681e11add13364e886fe899717d44e185f6892b125448b44b78b4a174224cc91f0e1a093224bc68b13961a3224ac5d11386173a249c91b0cf2272c33b4491838e0742127c24f123d112622489248497092c48f448f92460c944c78320864b0c94491448d8c6e) (ReplayFast.packedGroup 6 0x246a12ec91f04ba09dc21f47878f0e1e342b0493f8e960e5a49ec92511de1d7249dc4c112390ace15482b3124924e6490846700820bf2499c21512de085a498c099012217d2096c12d025624d2278c92b098213c2497c8e30c6e1852496c5750c06180248cc52504511d2e04c80950be91ce639c874b0e6d24561f683ca9227233434f868e922309f412b490f89d61dfc0d0810a90ff149c114441590fe24ac20a8928921b21d421884bd1251242e1b088a691f324942b388ef11ef24943a2889091eb245c2b5860308a5239e49385610ece1d0431981d083831d9c0e0859091b31cec39b465d8cba2482041c083122d235e49584af0c2913c6278892a91a724ac260849c9193245c136807701c522d62098411039522c61f683ca8ae315c449448a7812601dc3d543e387c62164492487d85ca0b9c0e5487b90f621f40e648a58ea21cda42ac85510a20f84492485590aa2482449ccbf1982145c6548c9319312246492884b0b250cce1998920911f245c075895301c9223649484c502a210b2445cd071a350ebe67e8cd9075d1f3e65c8cc88f8f325c65547c5992e329a3ddcc7519111d1e15f8c608e7f312c63046d59896319a367c6d50d9d1b765d58bc08da72eac5e346b9874a2e5234bcb7f17291a365bf8b9a86b30d645b741ed83da2d2a33dcb33169519be0f68b448c432ccc5a243bd860a1cfc63b4305857e1b4c63142bf8c420afc18283bd182518863468c4c857f151415f87c717b1151627387c51785139e26487bb175913261d286dd172d0e961d2869717010e961ac862116e10d6618783a516b50c3e0f6830f168d0a5e0ea801306b20a5a0f6c2cd03da2cd2019c00f001a074c0258469006501c60ea807900e10d2e1a587bd0f7e0d1433d44018d4e06cc3a343ff921a1ae218dc90b0f9d04c61ff813084831324120423f89ce08fa0fac1f506350a560fa8abf052a151456b42cd83ea0b342008ac08a5b14b433746cb8d9619ba444cd211a65221e6908d309103340c68848739a06343a438ccd1079121866598cc490bf32c466248499966330a414ccb1198520266478ca2900331b464047fd98de32023fccc6f19051fde1d48c5685372f3414d47f5979e0a6a3f9cba3176d1fc65d08bb68fdf2e8c5dc47e996ee2e2a3efcb791719002e0058b668777002c5b2431b957e0b320fac31b03ea2a5218dca9115550a4e6ba829285f335d46bc424984922d3a15dc2491699002e124800b16a109a615d8b3684931f7c17c83bb063609a41248afe8fbf0aec59d47cb85762ce2149cd77052507866b581e08cdf356c337475f9ab21d7a296cd3d0a591b2e69d852c87f734dc1fd43c999be0f221e2ccdd0789143666d850d0d96339a286c50d19e51cfe62f86d38d1a31221d4cc1907510c6660b83188627305418946cf98220c12346c3bd0d9e1b4c607868d183d1b4e3698c2c8d9f1b3c61d429b97be0a6a177cbdd05dd0b165ed82c48dab2f5c15f43bd8f8e0ef436a8bd50e7e2f9236ac6d517e51f1e5df87c597521eee5c986dd96fa1a5e5b6862196ae0e965a1830f83da2cc2166cad5052907b62a281ed074a0c3c57b8ad3059907b60f68b228a8b2af4200ca91154d091e51282468593288c123429388020a4c1648d8085270a4c6c44401880215141648d7e8a8b0a4c6c3452d8a5a353434b8d448a5b15146aa43fb87f6352c34b8d4287f715146a943c987921b2c67543c98a1a33da1e2c3c50d9633a21e2c50d19e90ebe1d786cb19c90ebe2868cf087530ea41d7868d184d0ebe3698c3487531b3c621431986320ea43468c2487531b4c61943198d9e3102189c31306321a3461143198da630c2189c6cf187d0c1618283130d1a3082189c6d3185d0c163678c3c85370a6c182873f17d90c1636a8bfa85df0fec177873f17d50bbe36a8bf8858b0f24162873f17d10b1636a8bf6857f0f1415f873f17cd0afe36a8bf485770aec1d7826915f60c6215dc1ed164d0a5614a83a906260bbc57c429583da2c92123c2c50c42091c15f829505761b72155c52d0086245a050ccd719aa028466a83e119ad02864288924805b00044908305005a028415545879026203c2c3842a8b1b163448e440d925612f420647b9925613042064731996a32dc1ae87308f6f247c0b986f48ea70f4c3a947b387a6249447187528f63075403b80708f5f24a425e872e8ceb246c34e8674811f075404780708c93074c32444379252234c4688581086d1eb60ea809300e11eae0ea80708ba7075403c835100e113ce0ea84f2853f0a7c48d428d85060a321b3c92b06ce103a12ac91f04c20952227c44f1255129635381b315a22b3c308860b0e8e048c48b439f873a26441cf441f874225641cd4251922e174c4dc841e833f247c2a3897704a1067648d819d12d6067a250c92b094a266c25044cd899a247a059c1d901651ea6252892a893b127449544a7894e24aa216c42d12511b6e36d891c8db31b6448e46d78dae2472396c0070e591a06340891a86f30de4492473780021cda3cfc88b124d13ae3d4892283c7078c27540e781ce245a2e8c5d1122d173e2e789168f33174c48b459783b2165a3cbc7f712491e563f9892482af05540ab479380020aaa3c8c7f51249156600185588f1f1e64490477f8f5a248a09ec1d702790dee1bd892486fb0df4492440983ba))) (q (ReplayFast.packedGroup 6 0x1cf40e642b3873a26341cd41dd856613e4490408383ba24da040c081010529ae5068003039d29a600183b5039d053e0a7842c94cf20840e84957807a03a210cc91d0432255c10a4a65828609b4101433f867e24d2531c03d039d298662d892318f231ec3998c470e7d297e3c781050386074252ec0e300b203924f3c71713cd296e495840e83770d341f58a0083672d4c5aa81b30376073a52cc3f5012a0e5a2eac6030ba926f62fc89bd0bf901be101806f040d0a460aa829094af15042fc4a558226045449a40a7814e073a529c91b0c6a230433c4a5183ca0b345018ab89303249c39d804486f312bc1bc496b83b60742297c92513721e52155c59d05e1028615580a10a5e31fc6468c7913011b9615580a10a5e1b92438c2ab12d51f2e0508870875f14bc05083ae8a1b028428646cf85921f2a15fc9710d9d091e1648971048e0afc633431392e20c4a273c2c9048e139c5e3431992e20c623fbc9710fed0aee16482ba84d30b2413441ed848e0b240f6424985920922182c2c912e2091c1824747848e0b244b887468d730b2412386b889930b2412384c8877b091c1648971077a3222337c247059219ba2a2c2c9048e1512527c2470592139c5e043598592091c1ac430f8592091c18742cd8592091c16641e58592091c0f243a58592091c1d28b9a8fd3002c3f447df80161f7a365c2ab0d9514b6155852c87f70aac1fd48818a5e2202439c52f10e50f1605083c48793028466983c8949b14bc67f4a4b8a5e3402524c151027905de0bb81790395166e2cd86691231291e0bf8181039529162a88bb2948722ec45e89369483036429a85d6938b246c33a85290d3a271251fc3f710d621a449182c1072d28f63bd892294772544204893485870b0c4944a398146073a340c91b0d0227164e285da869731c41a58c7293e7213c4f94a3785061c8410b4a35974a08e45d342db85ae0b6c0e54a33923e09840cf44a3925613042514a31923e05b437a4a2f95a2182c5674a2d84fa094a515cd25141a349a514c91f04fe10fa513c24705920c3c3b18552944b21541eb884492a30cb419789348a6701fc040859281d3245c072895101d1147e299851f0451288e03e8223041528861ab8c65188a313a4f1c26109c2067a4cbc4471251260e1fb886b06390eee39e859080170b241dd898316821d64510800a93070aec0054759835e2cb2297ccf9082a33ea164caf3028e2bd2155c759124623446a442478a5e091c15582c88a5f246c4c1824713c6245c29782c8930724841648047048d25c64c189971241028666b8cd507c202844b8892087c30f8448b4a2184d2092250fc5af0af210e250ec173143711ec22f4a19924621ac4f6487f8b6214ec43f4a178ec62cba50ac9290582284e23d842c942324942b6836f904e19021b6c36f06da038a507cc5d18c9283644f889d03a1282e04c857f073528260e682051409281e1fb8869074128162d8853b0451280e5688117159d28061e983ca93ff249c319873b0b2127f616083eb074127ee2d785b1039927e648d81cd0cb618a44ba40ef81de03842fa48e78bf603d42fa4741924e24840e888e70e8207143c749f78c0e182449b49f58c0615d42ff42a9924a0aa44f9c56f0b2526e64dc854893e3070c0dc879493df074429b85d693db248c4688541040a243a463c6030aea17ea279c57909e52176463892689d7248c468854109d5216e0b8891a857b0af43c943e190b621741f0892090b7216c492460f80721db2043c57f099501ce04380728c1b183c306893693230a544c849eb8d3218ec34a42a78d3218ec153498199161b9664f8cad0dc90ce619c81ce8283247c13e8980826b04d40a085f693d31a640e849e78d361a3a14ac139023a17da0facba50dde2e9a0f2c1f503ca0a524f2c0430a56038a4f1c2c90086091a4f0cc7913af313c63246b396a61acc5aa49d59a4a227c693402b81ce00ac07141af96a606bc5aa49d1996a0ee465b499d898a0b041cb899d074510d64948291131e10d24e6cd091a31272e37881d0938f2d4c3578b54894b2dec5c1418784d22d245ae8b5f16a62d543108187094a0b240fa46258cb618924dbcba50de22e9a4d9ccb50b1232da0a6c137023a1e4209dc14d02761e424d8c125039d26ae2a4813f0b2526a64938875134f1d1445f8160934b0b8c16f81ca880b248c3bf89d50809267e5a986a716a9265e60584f9181925c666a83e319ad189631286228dcb21844498871199a21cc1e289708dbf1b7c37249918c861e42091cad1159e048c09481ce9313177432346e58dca24da4c2ccad197d01ce039876e821732fc66640f981b2035407c810a9307302c1598c0c930305ec125497f82be1a4a4bbc27f049525d633c81030cfd25c64438d0112d625be685896d9a3a34b24b5c6cb07f607843af82f90a060a4a2c2c91f04ca16124b4c6e30b2d194632886550399259e5c18b9892cb248c29c88d10efd0806490845503a21d0410047fb8ada1fea4b1c86f0afe15042fa49618ac610e20b0c59102c215824afc91f049625d421f495d923a18ec37086da92b717fc4df85f892b3248445f89558e8a041629881050f1d254e30185770bf5253e495894b895e127a4a3c9250e8a23bc2c94945924214ac46285309287245c42b852b1283245c2b787090ba11e3632b866b0dea) (q (ReplayFast.packedGroup 6 0x19b63368622961f051c2c84b0d923e097c48f834293e30f344f8496b876a20844b54b0b8a7e24662d3891894b30b042628a588c7f31c431f8c7295930b145d78bc485df247c2708546858b2354162429b91aa1fbc5cf829b17661fdc5e4880105de143c354882918d21f2c63e8887191a2b2443842bf91aa0afa584c8d505dd1fd646a87f495b7235414d430591aa0c123a3c8d50e8d0ef646a83bc92d725ac0e7485d90ba2b6c4904b07923e09f4125406d92520b043d7806d08592c16491886b121d2c0e48f82610a8d0d4e1a987dd12492c060e0816f03a1015e1d08057072d0f461e8834d07952bfe12f891095fb034c067854115792a7643c8a9c95f70d9404887b095f31d2465244a597660c843a684a495ef29b44cb81ce952f14e454b4a9f8efa2a7a35acb530d6a2d523dfcc710f7e31ca57ac551175d29ae4cb8a6a92c7258c39047ed895a078a3f5c7ed0fd612c2579c7ed0fd6164219cc86915e5079e6388c7303ce0ce2579c9fb039a1dd44224af185061a52577c5390d3a1a3a537ca6f12492bb600281d095d7265431a828a94d729b45354ae980fa03b2035c91d04fe085c03582128a7b24a429e847b15cf01b43b54a898af617d2537ca6f0891290649288111481284e13f82128a7b284c494422581122a2210fc225043e24d20bec91f02fa14f210cc66b0cae247c2a3825f1235052e48e822102960862572cc710b5631ca317c62f0dc21a643274ae39246120c027831c95c30a0c38c83aa95bf245c1308add922e043c5454a7387ca29ca56dc46f124e230448d4971922e25c44d688f495b323fc49548d597a609c45e8424991aa09244be8b48849309245b0497d96a62d544be8b4095af321c64283530fba249256ac25f02e61d92569c10703a12b36308861703a12b2e48b826114b910e61e583d9079e24d202cc5650871014e02c805d00a602ca564cc9d1a5a2b1e6568d1d197e2abc2d04ac5965e19ec48d8b5d16be06bc5a0862095870a0c2a0868e9583247c1264abf924a21443c8497792ee247a55ec2050d152aee2868aa7997632f43a48ca50f8929e648f82610a8d08a648d86990c6219fa023c2291232011a38ac7150c0e17fa53bc07f0405292e1a987d9124929063a1852e8c93033432449f187aa24d24c3c91f04c2151a4b8c971122d1f963f2859092e315ac30185b6810f21bc04346498cb619223f9cba5046a2e9a023c04712411fbe3f987ef174a2e9c5ce8b91130e2e3a49fc4df082e12723ccc79902721742266c4cd09c624aa250c63711c61282486c3eb072d220655c8a8d03c921ce260893e87930f244404313879221ca162c2c506250aee15d8b6091ab09245b14881949622021d4ca4b1a190c6618c897107523162386c31918a91aa618c8c52878b333c1e244858a2e24944d986ad0d521cc213ac929090a2354491427184e2246c13a870d122d0d1e2ee8aa681a303441a342c9923e098421f4187951a0b240c3487f882a2432155c91f0e3a0aaa32ac65510fd216e06b8a408e1724a4468892305821214216424f8e02247c385870910b6093a3c6c6650f191c7e38f892088bb245c1e9845c852f003414b459b8eee166a4dcc53b14ed146e293851a86c33494693843d14f1070e1b087ac837306e449281c3137227c246dc4e30c6e236c30a467b8d9e19ea10dc21b12392ade3c1878103992ad64958417093d2ace205892895631d144904aaf999a0f12556c41912452aae2a0868a8edb01343b64aa988da078a553c1cd040a18f435e8a9c95432484461852b0a612a7e29f890e94a7246c2918a52953b18b4311459b8a76166a54dc9510ed125fe49386330b221e7c450816712fd27b649189ed09d52a6649584e10c2927b63a889ec952f1a74348421b84fe086a54ac28312bd2a4e130820695230fc41e549458e8a25123e5c7cb10e50d066238c4e867b0cf41a08934951f0c3c1ac8553035e2d02029c05300aa081a545c91700fa1c8a526ccbb0a1b2934665850c912f225c69349339266247202ec05d00c2081a02cc05900be081a544c0210032247413f858c93d3245c22989ad0b6d265634e89e88e6f008400f8123122e28ba085ccad02160f121a0cc71068231ca1a3c5dd0e7a1cda19ecc7318e20cf41a387cf92461ccc490434998e22654639434186920d0449143af8f9e0eba543c38f19492a163ee834f1249157e3ba855e933324ac24f89990f512426491886b0eff15043bf44e389c6242448f4a8390d617d249dc5751275258635f857d12c11bae2d285630d7e1baa104c16d02e2072a02dc20300b60822540c91d171e1d3453fcb99175d294648b8aa514a125be1fd8a4b12dd27ce4f989248b1708842c543e992a20fa24c6c4af09511f8649386310b211cd634c863b0d251bce46588cf0e49128649584bf09411bae3f0857d08710b765d28ba70dd61bcc49b42c78302003416e803714fd04560898115058e1072190cbb50e6a2e3c5cc42cb92460b2c4c6832094ff072c3b64a7d8a7e29ee32a8523045107d60fa89b703a129e622189348a37195428d4a778caa19222d6c91d098a16b253ac0910edd29ce1ee893494e332fc6968ccd1a3a0f142d0ca4b1a15118603f85a087d311842e18a5507ba0fa4204498b93160df221ac151086929be2b581d094db111449444f980fe0204448439d8aca) (ReplayFast.packedGroup 6 0x217448f827517d205c40b6840710fe2c425f4c91b123e097c271854697cf25441924be5923e138c48d825f0cd6151a269cd2515ee349a137c4d307aa09ba5f1c4bd084a0ee445a4599924201042cc4b5d96ba2d92184c30905f92f864e381f497bf07c410a4b23854a2c8a5ecc4ab09510ee61b28bd88117022c1dc83989493050c5244515895e1452590c40116a91afe1b28b208acf159c35f472b98f22daa184c30905f50c5e18883170e552f165d78bc497bb18842a9405580aa01841594bdb808601042984a1f85360cac18046bf8d7e287a5ecc091072d2f166328bc5058a313a5ebc9cf11712f562a98b84966b2f2459a4bd38aa61a5a5e8c861175e154c51a81b292d732d465b89d112d526d62ba89b4979f3144632496b904e25aa5bcc56b104e16525a5cb4b04292d666548a9b98f22dac64c4a8191c62de20a6c603029a17fa538c92305720cac19249e196de00140fa429b96a62d540d981d90d4d0286597826904922d9c1668ac516ca2e2411c8bc916121aa463483210fde2b6c3fb88010a1e329448d829b014227441da8c650366313c1d28ac88dcb355c65286e490c32e1454046e58c2a341425786e519262dac64e89e1195a0b144308bc50f962a6c4438b8b14e221c2540cb8f15022e645ac4bcd978a0b1254dc01f00461fcc0d98baf0617154c5c28b98814f0e8402b80a6831724840c5814506160c0201fc921007e0cc4180406b812a01aa4f8c85d16210c0e1818920929b12d425586148fdb015c201476992420b443b4426f84de1fb23b4c9f10fda2a6a181c769129a0c0a5e3c4ab12a115162a282be92db221c2d0896d10e11ca612f872885df247c12f82ee978710545e0c647124d1a666928a0d1a4d19f634c86310cf926c608f89b0977f0d7c1eb83ca977709cc1f287ec977309843b24bb7924e1d1445f88ef0b211d1e3a383050f762a261ab8c448b6f248c2db854110de2a225dac4ab0f512eb639f87ba91630d7c1eb88b093db1af435f81cc8b3324841eb82fc84572e941158ba68763248c2a089c310de0ec42cc89ec876315dc2fb4119811604641d880b29427284c48e4bab8a5218141284ba98bca1a3a48ac35f07ae2452311c63d0c451b1e48d8657118208a2207c35f081d016636380589747246c34e85290bb52e065a08b80974305541094b9b8ef62e5e435884488a704042294a9d89d606842eb49e198ba248c4908c4706ae27824b2c0f912c915f6331863d153901662be80588e530a143944b818cde2e025cac42b0ad61652452c73d10ee22925c9c73d1149251e2b78946971b215c3a285308b6f16dc4914b8b93a2073c1daccb5076a32da5c0c553142e131a5bfc95303a127be46389ee96fb26ac22a4a69996a32dc4e88a6913652de63a2859296ef2904537436f8ad60dba5bac73d0b252dce29a81d08d4f1a9c35781d092731c7449c49b581ba036c2ea85ff136a231a5b7cba5046a2e9a4dfc5d510b614d44df85fe8b6f10645b7413d828604f207ac35f086103c607a85b701e2040c34740f581ea041c347494b92560d544a54b7183b207425b7c9230a8221bc09989ec827706fc09d81d08617100c185805696db1d1c3dd455790d6155a5b4ccb5076632da4b0c5a512c12b5e4038b38951f276c3204a8d8e7a27ca3dec7bd03a11d7e3e888671089140e3af8502944f276442787d10b3e21a442244c796d22a34547429b95ae131c14d40a195ae131c05048d596d22a3451346e5898e1b92438c4c710e11eee56b87ba848f2da454688d5048d139e5468b6909cd202656b88088a1f2b5c28741ed951a07b23a3ca8d16d21d1a35cca8d16d21ae2264ca8d16d21322337ca8d0cdd15165468b690a89293e5468b69149d0d665468b6906b10c3e546830e83cb2a340f2455396d2154a1d2cb69151a0e923f4cb690fd1002e5b4800b16ee2e320f0c4c703c1140e263850296d72b5c6454b6796d22dd25b2cb6916e52d8e56b8c8c928f215c4a3454d8a9a17ea019c03900652d8643784ea92731674437895313dd0ef649083d712710c165b48ad7151a0c143dd86e707792d6e2a88b8e941b2bdc0ec8a0c800f001c49a4b5997622dec34b4b5791c601fc4924b518a8204cc4874b4f846224d25a2c06116892d362a088d10d1d1b4e36982c4969705543454b4793260bea5a2c3f710d20e625a1c8c116212cfe4358a56967b0fcc00447df8e8a2c62373cc5b06923172263c9291aca131c6b3432196d22dd43ef4239973e0c82115c6e70456247211ac239046a073a59dc4bd12512ce649287d1109e1e42522c91d17222e745224b3787c6248259acb090d512cce2d08d1c8a23230c2884b31923e09fc21f4b2b8cae2c421a8c6dd057d01c6049835100e129f648f827f12bd1df60e584070f590e9e2d3877d14f90dfe1d3834f06fd2ab648f827f12bd1016556840494a32a3455c8a2f061d0b3654682cd14a12ca65c28b9915e92c9e4af891a8a2713042894a13812a284a592c6a918d11dde49288570ade19023b8c7710eee0732591c1cb1643024c1cb4b1f924e22fc2b04b1d8d821b0c0e6422f880608bc4a84b1b924a19044ee8794859b0b345174b19924a212c2a446558eea195258bc3eb07a12c5652a812d0bf12c4e040807f0f292c464ec88b8873b2494297839d0b29261e2708986829f24a445a82c1029d)))) (q (q (ReplayFast.packedGroup 6 0x2f8257ec8ff09c60d6c050892882c724a41ad84e311fe24140b180a086b724a401f84e316be2d9457e8905123e248c43389d9114a246c132892100822f8c0cf843f03aa0a0c57d8a27143215041ad8577052a2054541882d0b292bf6271892916be2bf2516c91f02d228b257ec91b120a247c1328547146205c457e4b67944a0392554c4ad07ca2aa25b2c90502c624a45af84e31236241448f82650a8e28c40b88afc92c727ec4b14b63944e2a925b0c8a512c6062c4fd4b5f807e245c5134b4f80820f5c0714b21895e01fc1034303923e24841eb8302957b0d4436a430d95a204b4567430385a20c0c18683cb17e91b162598bb48cdb247c12f866b0a8d189e43c86c50c4e18e43364abb897a1272043c5410e42021a042c91f16820214537c16904a51ca60b48728937731144dd4a618c6e224249ec7c71575223e07580e5111e020449e40678092019a524cb7b17061a3403a49f1995e32fa0dbcb53036e2d524ddc6d50e562dac3998c5d0e7d23ce5bd84c906a22d6c527422f90962c644dd8796845b08bc1168950811302242c645a381b6035453740598b460162478cba5174e08ec5a7476996422d4a2f6c16d1491166639085ed08df16bc4fd863d1579108e6928a6b1a4d0c265a986a716a9058e47f8929124e104c2118415090611dc240803f04ea248448f891b06120b44270895f0506166448b825f0a8e19ac0b88b11089611bc45d88bd0c2a235c31b84ab14821da413b827b123a15fc434859f0bf6175431d869302c61b5c47888f313ed16662cc878d13e10c2627189290826108c20a803f04ea248448f891b144e245c1328a6100821bd45f1843f0cd605c4588846f06120f7403b8723012e1d5c25584070c29261e29a868e857b0da415e414f8026003c0a747f5923e261a163c011001e0b1a18cc7f506312b6e56d83188fef1fd43fb42f995b61fda0f0c1e105f120265b18808962f2d8c64f4b0b96c6327215dc2bb16cd09261248b6696132f2c5844ad596be2d921f4c46507d12b0e1688b16953f2a7c49148b189c222c22abc8530aad24fe49f892a94132adc5044a81950224924a6c94d1255145628a892a939f273c48f49bf9756245a33ec67d12351f4e3e98b92928f2d8449149198eea2c2a289c51312551c3e2728ad48c93032432440d1819a034235ec27d1585159e138870e85d31e14174446d8fb6159a137c46d04dd15f635e857c90c3251c49247198eea246236ec9bf10c100ce0b88032857f1b7415f42f18e320bc2603c0770405023e03b808e8f7f2b4456787bf024530160a38c0297db18dc3ae892695ff05a457f4a4f949e0afa594cbaf0da526fe5f68b2889cf03644df42c589ce0b124e7c6bb139d300e49388bf0e8a1642600c84b17ff21a45b44bfd923e097c2434bfb8b4a169c0e64253923e097c1294bf98aa61a325fbc85107be16525fac36b06d21bb610486ec97e7247c13f895e92c325841a346dd8d72154436e4bf1923e13845564bef90d227ec5b4c9d9108915ee2bd84fa800f2da40038730933b0fac4ce4ac5958a2d925b5cc7b16d5174627085d08ecb08243b24bed91022eba5f5c66b16210ad616182b48c1f0b6c30747ed85821fb227bc09909ed13ae491886b09d5062e390818a97cb0e5c04c859f1505282e20f83a114160fdc2654be3923e104410486f497bf026451f4b35840a22e257ec4e311fe103257ac3f5077129c63c18781068d2986490804107ca11b418449cf8e020bc64e782f0921b076c0f348818e9a2e42229c453057d1efe0028acc8f7b08242a347ab95ea2472372c3a91a3917461f582d1177d096e12d825688a72f4c36e4427988e24844918c5d06ae2eb2212cc7118e61efc3de432188a6174218bc881059a1614551431596d60d2453042dd98ca1caa0c3c5650bb903d613d825680eb21842a88bae807f241401f891b04ea247c03a80f50cd605c40b68187124d062e31e8afc830f22fc0c388751621061e45f892b080e21fc5884165996a32dc1d983b7126903d648f80751236097c2a340a1925612f407a4085835a2d0203ac4e315b100fe48289291236247c5f5817102da00fc47f891d098a24ac2718407081a185421388b501262f7c3d5403f9252247c48d8beb02e223fc495816d09c6103445a841b084e1094203894d097a27640b4866b17ca097c13a8721007e2f8c07f895e807f028441c884312be00fc2a0813312622434582403f817a12f4490892308ee0b441f58769031600fc1cb8057010a01d40b281cf1262150c53840a1998e246c48f8beb02d21c8447f892b09c624a425e817102da101c30a84af1926103468a841b1a4a341445a8be5124e09d43358bed1176236c6ab88fd11f627645a08bbd188e2cbc134824916ce0c8469a8ab91102061c3108b6517121fbc56d87f701421ec4164831510d60c5c2a0893105ba2c1218ac211171e2e7459a8921008224ac25e8615095e324c256894d124631741ab830918d21ff463e83dd0a1e2d8c3ab86e5010a025c01f8331062a019a050ccc7188e2484597891b1a6a245c551884f0b3e28bc5cd8845098e248c62e8863170a0d5c0504bed95b22c44271840710fd2cd62528b3497932f2458442dd905a2642050c2dd01412fae48d891f04be23fc49584e30a8d2f965f288ff12552fa6271854697cb2f94271891b124e) (q (ReplayFast.packedGroup 6 0x33406480cb06712d6642a8b3c968724a4160853c967b245c01e811101c92c561d28bcc95fb32f4286498b810201ba3b0c26d14ed0a5e048829686ff1d8458d42b185620dfa3e0c993063d1b7e490874509ff248445f84fe85331b7c3e082988edb05dc3b6437b924a262c1bd44a5970629145cf84a4959b05d45a14abb8b3e2ffa151c5430a820a8a541c7210b3e1b762a08a82874b0b343678b4916ba2e141d286dd0589293e1e98a9090b321641e986d6800f001c65a471989921c62524cb91149d23e620a8c0287c324943ed88f887b70f6c1f046d3924a1ec43b789170102213c2ca41b383661d8c48d4553923e098451442c5859a1b3c5a48b5d0c42154c5248b7b09920b145ad86d2943b119c50e4ab18032006c00e8726953f291c5dc47718ee203440e647c38fe61efa36fc6df0f860a6253fc921118a14c22e7c91710ae14ac2e748f180ee03aa2edc52b0bb50cd647883350461298604087968b17249c2c58644926324c42e9498f922e09b45a74409962a1022268c32b14c10cfe2878828867715944f4423b89a2263a116c32b066208b2118cba5174e08ec5b7823106760cfa119c8150b2908b6119822c94c30ae4193438387061b5a506c7d111d2204c3ef49dd93aa2e54515497595a21864567495592aa24824a2c92110ae2514490458b92ea2832029c58b00a6073a2d8c50d16b232ea11bc7d10b6108ce11b8233039d276e20b845e939f102c362406d925212f403646818a5209440838680912f225c692471f80fa03aa382c71f0bb9014e03e80528a3f147c0e6455f925212f450a439187220e3c18e4383924227743ed81ef0abe1c121c0c38107060c7225dc4bb167927065c18a7f1799263e2328bba92c319ec3b18b5c829f24a425e814e832f0fac1e54195832e06545eb495d975e2c2211ac6ef15da08d232cc6e30cb110163548404929f16744e7490d859a24324a5c04107ae03923bbc9db0eed251e63e880891e70d443a688f2922b23cc35c891492331ccc62349158e9a0d42486c67b16b914c655885308f371d143cd48d7936e229651a876891030b6448a487192421d1442b8921117e22e429885250bb90ede20a8bc0800f32dc1db80069083079c0ec8ae48ff72f0c24e47d3923e138412f85468d5b248c62e835705b90b7e21586ad0e490af616f82bc89ef1504541441f869a0dcc1d0841f09ee0e6a0fac1f500062dba3ddc84f0b3e1d7a3c9c84f0a0d1c66369888105891ba62a081328daf26ac52f854889cf035c27343c599760f1235fc34f129d1a9648f827d17f91a8e3868c688cdb243457243b1923a18ec37083b08c7b101c53a45b1902a1fea2cbc91f02e61fd203ac91b09c601d44828b0c8b2318b42c845078b3e2e5a24fc63711c626621dec92105b20ef2149c63711c6127a0f0c1e1052513b626086be89130d3c2444075920a01d21d8c50713822572181cad1159a2b3a177c6a30d4a24da03ac91b05de2474271803f125201d4181891f117e09d412f87730a8e19ac45c84ed08361054226430384ea289c1d8891685df0bbc18180751252138c48d86f50cd622fc13a877309da22e420a833c85df0c0c03a8929007e138c177891a8853252c4d085a087e3268424f42ef922e247c3a288bf04ea2104177825f0852247c12f83f102d2151a1f8c91f04be22fc13a8b610b36248c4c782d107e2151a214c6850852248c5b0819e8853247c12f8275131e10a4335816d07e22c444d281d50bb910a648f825f0a8d0fc648f866b1622106c20a85dd0f26075410442ef91fe1d1445f82750b2e20e447f891f12be0a1413d80bd0506215c3a288bf04ea09bc12f82ef0cd62c4420d84150862127c4a786c5085218dc2c989ab0aca177438c8919153e150c16883f117cd165e342891f0e8a22fc12f82ef0cd62c4420d84150bba253c24f856514c10c0e03a803f09c60c0c48d8275076322fc60085b10b5e1bd42ee8bea86b718ec37486d68607245c5134075920a01d2056c0ad12690aae43b87d2826b1c0415540f383ca188203ac92106b601d41eb891b008209d401f84e3060604d448d835b00ea138c48f826512420f5c02089290dea257c20d8171076222d403b87b101e603b21d8c35b09c624a447f833c826b248c437891f04ca1bd44af819f0cd60a0c3bd89650a82251c0ae890f0e9e10ac14a8133026a15dc1d88597159a0392202cc6902c731f45854075922e01d42028163007e138c48d8905123a248c4378275123e19b412f8a2d0a82257c14184cb0aee1dec487441b923e0da41b587bc880b00fc03a891702c6021c491433d86be2aea042c44b089901d60b1835b007e24a4271891b15fa18f469a84110826106c6928d051a2a26846238921120a316c5978aa3059a19ec48b827504d20924005891b123e2ef4556895f010a0bbc3948b8f017a09ec310866b02e2082456a844b17121fbc5ce82f9094a2f243548c690ff223fc14181d5080a236c1378c5b12461d246ab88d70c2a324c52084ab0a1e0cf463e8b0b109201d45bd857d083222944b08839105e168c54f463d923a24145f845a186aa122203aca4103ea324c5c78b83173201d45e68c4f18ca1cac64c8caf197e0c4c44388711a5a34742d083c5197620bc3e38b770f76267c229873e880b248c29c80f90d1618f4202407580ea2f445d78553000a) (ReplayFast.packedGroup 6 0x59e0b3815f0d211ef612f87bc8eb705dc58344738c2a268c23945ab84f6096a23cc47508f224d2290c2d90b5509463ea8696842f14843ad408d923a02345a28216802f213c1284011802e00444958411081900a601481ce8ffb037c06d86a68ff31fe43fe86e718d1188616686209563248c2a0872110d61dec496890e8f571eac5e641a1924613ac46881a1121116965a48b5c8677245c42785a5067501ae035891c9267167c55246498f061922207c4dd081d1e5638b84ee8a9324942a488510f291ee64998b4a88b705fc0c0845b0f71282e1d0839b14160fdc3a5891c9557245c08b80e688c302042304501922e17542804aa984ee0a0449a4a7f84c210fa52ac9250fa215220a7c9290906053a446c8d1074e17740c140cd819a1c8450488691119293e427875e8ab31a742ac4a1b973a2eca29ec7af0a7a00a40534895912a226449b45db9186176a509c929125612f427184888f1322fc3c4462f8c7618ba16ec92318b61ccc16e448d8e4212324d4c8e3135128365a98b550d561ac449b49cf91a22aaa25dc6b509750dee492834f095e0dea1a9c92b067a273c25e8925093a213c1a98b6893bb24742608a12931b12f44c6450b8a1624aa4e7c92b097a115a35fc6bf1255270e207892a8eeb1dd4502499b8ec6246a3c4cae310ba1e2449045c590ba119c5884225844a24722dec5c50b7a16523c4cb470f11219649584bf08ad0216042892a8fc31f8448d4683932a1a0a103c207041618dc602478b971a24823c4c85d15c60bf237bc8cb11762c422fdc60910ca17ea33cc85d05f911063c587890cf110ee46284b0822b045421d844114a908ae5aa8b53174a2e9c11586f70801042609985f902120742311c6510c4525ee57b8b1e92ef190c14a8640903f26ac2a4881f03a11ebe494847b08161eba4a1c91f09be2c32285c4bd0a15173e48b89430e1215bc4e185ce8edb149c53f465f90962fba18bc249057609a43678b41062e2cb2056c0370ed900c601880a50cbe02b225dc6b316e206ca133c905123d031e26b84ba818b031c0628757097502b605880ac83c7099c0f1496191a22bba26cc46705a6286a037c07f00dd0fe61fc84d89297248442585309217249c31a88c103811e563ca852f0102038a10ac0990afe085246cc91f04121bd21a5c3710695235628b8cba869b0d34500488d8afe03ba3bcc4dd05c22232155c77905550fc649583f10c290e8e16083f507451e6642b852b118a1e6a128c2510f322b4a469c4c5164522361aa8a4e90b324ac20584dd014113d649084f50f1d1f7e49482c111191f561668b5a898f2354263891a85cb0b04172477f8aa226dc48e47198b3e21a427d4681881624a20bec2710e02151a0a0c14102f90aee15d8b53049209a45978b2d12f62d52312c3d710b10e0e1c18924858b1c6416243a58d02246a07ac25901e9033e067862486b30d641d2476d80221db23a7c35916291c9e4ee89248e0b277c382441b9336106a378c4e1177d1b764688b2a89a3134449146c5939e24aa2dbc94b122d0ede20583b6826b04d448f427384e62aa22d1cb4f122d16862d0892a885310a44954489891224aa2c0c48912551426362892a867b0cf449544fd81ba168a24ac4af17d911663ef892488af24ac284849c80e70d940394451941a249211ac6f104690af620882bc80b31f5402c43c792c22b121e1c77f12450f0600e801903650dc6011801f03650b962628398834f05540d386908307195c325417d923e05f413e83708297010c071409f8c6e23945ab8a6480d31164481809f05c21e142758843013e0b844918541125213141e382e705ca052c0a082d912420f041e182c300d2114422b817f030605cc523842d1646246c0e181550e9e0204485891710a614ac4f484950c0626bc4ca8af080d30b0c435854116c2092c14180690db908be117892488b3027c1e383c3089e24a20a5c09f123e0f1c1e184591202234a04fc09f120a247a04fc09f12420b4449188d107820f1c1e1878511fe24ac52d84c1082a249c27e828304fe09f4275854110d60b0c2c089230a82198c33586650f1a245c2cf814a8b032c14421813289fb23441b8866b0cca092a1b8c8b9120a2304593414b92462d841258b07050616dc5f2409f920a052c1e083c707861e1447f8843107224ac52d84c1004e25dc27e8929116a0b8c49184eb0a821b7416180698e9620341cb4027813e009c034414b920a004c00683c7029623fc3dc414b882a052c16181d50f0a249c41f88bf11b20814588892911a216020a5c91f0386020404983c1078623fc49584c1124e20fc46d83a315320dc447b4029864e00a418e408982962ac448e80890e4d0abe0ee82af124a164c14949bb937624823f0c7030fc12d9630189e88fdb1fb449148ed8c620a2a3f6c7ed05820c9a474c8e911da24da5adcb8116b517f6301811d0bf926be1388703087d25ce04c84ca8c7324a43b589730865189631c862489eb26bc27a4b6184fe092a4a7c94f123d2b8e46088bf1236010449046019246120c02787c115c5045e2fa81170c012d7e48d87030ca627123f0c91b0ca608a22d5c78505a6141c49144918fc212442b0433381aa035c2d583328ccf05cc333891e96b72d0448d8b2d0ec62f72573cae7085929de13084af14ed01be257806e886b24a425f84348673))) (q (ReplayFast.packedGroup 6 0x1216652848487a30fac16883d0890b224c2428cac8dcf329442f8829195a145c6498ab0890b1fe43738a9086bb0d7440e84849763225c2338936890b0bbc242498398b6248c3518982975f2e6433d88d517a90c566288c6506292db648c8b6c974f2e9c3778ba49757008c01081e6973f035406b8424973b037406f8424972f006400d81e695db13245e7498382c62464558478f8f1e248244dcaed036518366928d27112e28ac44d860c92db2abc6ab896c8f3722fc425879a8f83248c1fb87c1130523561b887be88fb2a943108bd311a905ae23e840b02d50b6620a887508ad05ae0b582d88c1f183c45a4b6197f226ea39fc73f19312d265a48b6094cb2e44532891c899b13842664b17962a1d344ae4b1597aa2c5a572c6a314412ac66278ab094cb2f545324ad597aa2fe2558ca7f15a910161ab84048b23249c47787db03de17742c844a7925612f420584a68c03248c16083f50c010d2e34b8351188e24845d6834b06092a9e38e8a56829b06fc0a681d088a724745c8855108a52a061ac84e89443058c5108ab0938315444e04a65973226ee2a88ac88a1b2dec5c244b38966143238fc3151375043e48b810f0e3d1c8e3a48ca519510de603f837881d7245c39180eb147a010c29849a1862e2dec2524979989e2992027c543009d10ee21d89268dab314436a46af8fba1f6424e44b3954e1aba219c929085e268421944a9896612ac25447378d2e2f4c39b87688f9f18dc58a4487923e121c4bc843e8ccf05d4333891a8c7f215c54044679a4a226c69342d988ce0b62212cae5084a24841ab892283cf079c31f87ce9013251c373880897270b344d18b2e971b03f418e4b898ec603cc5e94b0996822c2225dc4bb17a52b560b18ab10dcf1b9c632497d815a072a12bc17304be095a478c92112a20c021f3c2830e3a092a194c04906510cb6491832d07ce0c9a32ec7d91496142a22ac91704c223c210bc92108aa085c32e42cd859a2d7456a897d0c41192e24e8927082a192a472c63711ca18525c3ca370f712e165fc8ac911022e062a88b4694730df40158a3896e309a43b082af165a2ae4551826d081d2dae55c8a2f0cdd2d865ae875903c92d6e5e987590d2d1a960b486a4809f013c345476d8eda248257ac4bd05822bd216fc81305de0b7a593c34f164d145649584bd0a292d3e5e48af6964f12fc5934b4b8c422f4a3c7c74510961e3a5a3cb8f17a52cde14184f6962f24745c88551173225720f2c1e516ba2b544be80f2961723bc2ee8c0296131d845a48ad513462cbc07947778eee2492486c91b165a1d8c48648618cf62f543b18b2e8eef1d14477877710c11f563f487d494371a3436787ef148a286a0f6c76103d92ac663f8b0a952331fc58b480998fe20223fccc7d162d1c3638687f894ff1c3463546a98d521fe2532c6a918d529265d88b0891032ec45e642bb85762e1a40fc2bb1711002e15d800a849309245c346cf84922e22346c2490015131e263868c8d2f131c34b467b898e2e12166c2cd0cf50abe16686ce83cb079433d409b8136027415747bd8b3e2ac23adc75b123d188e4f68622818b1ef448f40c1818203121acc81f12490b161ac82c4874b0e9448b45e78bce24a2275c59f09d5139617084e48437247404a821a89170b44548440f8916247a1fcc40f1255034e14483f8815b0b5405640cf81a6033a2aac555124103ee141809901f617fa239c4731255137626e88809213248c46889088fab1fbc3ea4a1b97922b6a3eac7d515b5244646886468ec30794367426782ee244212ac25504cd0f1e48e8b910aa2286a12ac90504a90c5e48e8b8f0e9a286a12ac25504d209245de82f9062e1d841e381e51572241c2a94255920a095218bc00b17121fba12ac2550d9e09240058b2d04ca2cbc5de82f90ec21fbc5c489a3120e28b212aca4903ca2ae44828317177a0be43b0827f04a929260f28ab9165a05a45a082bb120a2ef417c876104fe241c53f494f923e1c6c4a74761971e247400587f10fde1d345bd8b86849b247c12f824c896b12d45ec44c989921d8230dcad10c362b3a51ec9170e462cdc07348f380fe12bc532476191e629220a2c76104da05140e7841d14792a9e3e38aa68987238c493400989860022383c7070e592d16523824a877b07743a283bc8bcf12f42f348d58aa20d42357cc95124a1f1c46a46ad96a62d541e086af0d310c5635683150e552a160b086d694972a14525892a965716a4125462992560d7c54c4623839a18a43114b27895e12a6271840b09512a7e26f8a9e8e7f1cac5b586e70e7d2a461eb8a9087fb0ff4240800896470f0435a89e0963f16bc2bc84f6891b21a42464b1591ca0fc228cc86b0a310b6616c84dd08bd2bbe20584df13192ace0aa855f9566157a272c4e503752a5e57789c9152d1e9e13a85430f4e0a82377c6ef044e247240eccb5103a32da4c6c34f13192c0648d88c105152bde62e89230ff2200454486a895e327441da85ea95d307c43dc4ad385860ac2086c11100920432562c92b123e2bec3de801112510a8649183eb054128f601d80ec93c7278c48f448b82d2122a496c10f15d11e0e3348783140913ae390854110d624b215cc2c305720ac651e84ea8343248c3bd81a0803b007415849a396821d8c2d247d5894a2f2239dcb010c89155645f873b0aa9) (q (ReplayFast.packedGroup 6 0x249c45f88ff1252102c35f89250e8a197424f84668f772cbc33d8b7b09b51c7e43489528c7b138c49389211236245c295863d124a215c36f463d925223fc257834f07e1187e51a863c86d309c43818546843b2a8c55c836916b507a648e855117222dec1878697157a187a0e1c1c3012607a410e471b8b3a1c6c4da426384b2098a207c40f123d1ace5bd8b2d059a2e0c48d84c7061e2b2451a8b7b170a2b2431ec77f0d65187e5bd872b0e3e2eac0d984528aef3294622892118ba248c4148cb5196e274418288270cda2b24242452d99522e5c54d440f84be103a28aca6f123d0f9e23483e68a0f092434644a38a861a52227c9950d1d00be017819887cf012c24743b58aee13ea1d7c3a906a10d0e1a1843e84c7098c4a843a996822d2a1b5caa31702245a1b4caa316d6245a1b3c36301890d0e13d89508683082412943058a2e0c1449243158946144c52587931249005e00b8916860b2e9c3f98a68842b23fc49584e3120a23fc46b8923122e249c1828341010e24742cf83151252289c495891f097e102c3d4844f0a820dac1b48343148e234448d8ac107ce07ac27b8215092d0c5649182b1122e167c18a880d166e257a10ac15504290d6e3638b9503a10d0647f834111ae0c1449189170ef61eec42c892886830c14493890511fe235c1a0892312522344495891f122e0c5425e801104be2ab424485470cd605b40b88209080e0fc44af863d10fe18dc1418081109e219c3e8877b16221bdc56b8b3912ca22f447e8725100a0d6c5bb4341924e241447f88d7124624745568315922e246c1d3892b11a21dec0c18929082a12f428a8314860b235c48b8341109e0c1449188d10ef6062c3de85070cd207ba1a0c8ff124e0d0449188d1060a241447f892b122e1ef433587d28683246c1a0885912510d06495835f124621fc46086dc860b23fc495891d09821224182891b122e248c46b892713860e9c42788d10ef60c541a0840b12510d0648e83670a0d0c5648d8657122e213c0c1864b082a177443c87dd093e159419d839d0b2606fc0a48885132a2c02182c905161a245c49188ff120a24744e188d7109e1dec5748415124e2efc5a08aa3124e248c4e1877b11a2245c47f8905123a235c4278ae9082a060c5978621194a316c1578b7b04920fbc2528bbd17922e0c5c88b990aa22b2435187d50fe20d0449584c10912324c4c187e91a0a331c3e58bb3155e24a453e8bbb1572126c517879310d6167c30f88fb11fa1f5c3ed8315040a0ed437b864716a23424182871707521f143988b93075e14b44458d2e977f2484488866b04992ba61b38506938723fc482891d124e2ba448d892311a2270c20a88c10cae2c4442c892895d3248c495891d0982247c1af854111a218a449480110fa619ac104895f01261eb41418ae89777213c25187dd0a0d2ed65d58b9d053515160d9854497032ae4517825095fb25745c08a48919b1cc41ae88cd0d1d0ed66528c991952293457e89d1076a1f140d98b6c9697246c596876316952ece5bd89850f8232d465b89d11952209c3b48bb319310b7616e8c989767114c18a4a9791a2195c54b4a9583a215dc54a84ca96c318243038894936f15940a64305988e316c4918b4106091cde4ae8a49136e1da45e9461f923a15445c88b7b1546245c2298351133e1a5c39b80dd0c3d285e5bd86ad14562f4c3bf835091af23fc494892b124a12bc1a784e307e10d2e0c180c512350c16182899f0695136e26d88d716c2285c2634b6d98b6248c5b6830496a3248c5a84b939a2a22222fec9170a82167c43585fc96cb27841a84343923e097c1a148d79376136a2fec9170bfa2d9226dcb8f1732247456488d717090fbe1578b9280130fbc26d80088eb31d6447f892a96bb26cc4c242dd862a0b7255bc699105124660a7840c9093212452687cb1a12222468c8d2f12312a2e39084f694c721ac2cf89ee92df2e5c4b588288b632e5c2d848b19a4e20a242fc0e91516298a3acc4e3120a28ca0efc7d1180105960b281df0e61196e3ac82cc8a5b142c29683fb9a6a0fea28fcab70cb6147a1ddc92710ee0eea404cd05139914b6296896e819f033c0e8412789a6049c1b0451f93f6147a373c3d705b60f2a242c6a3189e1b9c63287cb0e56221c242885e8e670b6c4584341928e202439983408eb31d642d249198c7e24624b7c50303c125b66548b9f153507b60f2875903d920a641489850f9625b248cc91903c1217e31f8aaf10be078248cc3fb0a05217e4b785028fe3316c491880112321aa21d4c3a91a3d1fbe6578cc08fd332b442f47c1995a3302005c00b0fe11e6e3f487f08d1b1a343f746cb80161fba31fcd570d9514b66ab852c8a07355c281463d801a18f216fc80f05bd1836306892686f321ac3e040cd8ee61e6a065c3791249032631f89248187032406580cc8183030c0604ae5920a247a352c6a5123d131e33d84c6815b00340564a9195ca260a33dc2cd0cf5176e2ed891a83db07b45ae48b382c21d0244dc50f1091224e1ed83d70ed90b764908c4505b918363a1889d0961119e4598a848107225c233808306c1047e1b0811f08450a7644b8467053a183225dc4bb06a10b7662782dc903b349469389d5088e1efa35ac921124e0f84492874511de212c45f85dd0b222a12359c6b30d6a226a3fccb2d0c41) (ReplayFast.packedGroup 6 0x6e0eb8c93002e2a8c1578929030e18041f786cf16822cb4310891b0ec62f5411c868d06322bdc287892311820cf46638925093e21c425e86af122e213c65282c107ea317468a8a9100360b4c4c98d35009209d423b84810306096404581eb03d220a462380070a561e6433e87c91365096665b888b0a5d012648d8929067a331c49182c107ea12f468a85e715ce0c7c032804906d22e2c4e28ab68037005c491892904b209d423b848108f6005c62e8c93152232944928d15122e34d40c1826303b6006c00f84d303d220a4623800713661f243cc4263994a005c491892905820fd443884bd1a2a061c48b8af1105234946938445110617ac045852e84b3245c492884f002e24a40c3892305820fd443884bd15ce0c7426883290a860e742d38a7a83ef060c48d41eb9a4e108c44189aa82ef142449182c107ea11a4206804b0bb2123c24082630685052612f820917d104ee482891e812324943e880908233138c43840d3922e2494427891b0ade1c2431a82f113da1b44370813b0a52271425b8650802f005c493404f8cae1cd43904017922e21c449282e5120a247c27181770cae23440448a97118224a40c384bd0ef60e9c47f8011050a1f741b28017122e24944278657123e105443c85dd093e0e742b2833b029206fc2c9899503a2221439a8b0105060d0200bc6dd0816250c52386c513320da45f486c704b207e40f581f7042a0fd43d78ab308f601b416980d308be098c2e1854f0232150c024804f039e1a442c58283000a19c45958016850b142c3254177920a247c14288711252138c47f801106b60d940bb824a86b7004448f828507e2067c12581f714ea05da172c2e506b6241447f891b123e097c438892909c62fa4008816904122bd410a43a3881613121adc87109c60b94493891b124a21c44948905123e23fc207824d0fa2004410a816d02e20824203809181220e8c40b86d285cb21c427182e485e3249447787d715190b964948871097a246c04482e504be24142a3816d02e2101c47f843107e222d40ff8a7485cb245c48f86bb0e0216a41784225924a213c58d836f14cd018604a892306b60fd403082e4811321c42718089123a241448f827f125202542d68871097e01ac10d8187122e08941ad877b11fe2cc40f5862906290d6e4918a5915ea0fd420183e7080d022643884e3011109c621180d50e4d02264928917144e24744388905123e09c410c892704fe24a425f8925030e245c5568089123600143e8884f135e27141ad4271924e245c492891d120a247c556891b118209fc21f8271049605d415589c50d8e10ac24989171252249448e890510e2247c556892704fe10fc13886c71236092c0ba89c5097e23fc42787d116ee18dc31444938fa2213c3bd8595149e16e45fd854b09250a7e384884f053d222e44188b090e323fc495429f924a15bc14f8ba30891054e0a98b4090a7247c1048b0690932a445588c5d1222311a330c91b0e121982199c53506650ca6160808b08060ca40e7475b8a4625020f6c1ed07dd140616083eb11a513161698a1c8387245c6928d2713aa28ac44e850082a7067c48f84c502a609f40e1875a8a0314a428046618cc2294a402cb331366042a3f9c9d1149915a62ba85688f8b0d7439887130d25145e652851713091a5e5518917157228bc34b4187830e23fc495455984e2246c2a389af02ea0a0c33e84e716fd0cce30283330ab11d3e15782cd0d9e19ec11c8bc91562058c5da874e8aaf2e445518ab90cf6155a3d5c67b17311cae4c3842a8b37166c1a345698ad2180c4b4418791fe061a1d1c4bd01220e8a082c105116514961a8822b057d061e494818709c61f120c3c9d9122e14940c3463d8b9e2cba2bbc9ff068d158e06a80dd152914964908853124e249435a85250dbd155e5cc87aa84b72aa412d8934896f245c2b184b68a0f22d4432418789c6061a242c51713e10dbe1b7892488cf1bbc4e540c9924a1f640644187920a061a0f4c485173e324c4928ca5090a2ac44b74187923e18f40c388ff125210a448b8921124a215c493874504be106c1f88637117e21fc3b9883f1509061e48b863d124223fc49487c519262a8c1578b7b0a0e31145de82f90492249c3b98925128a2cbc16684a517921aa428788bf0e8a119c69a8cc7097a34143f98ab914a228bc2cf81df0f76131c5588187082a07a44ea81610c6e0fc42ab8d150aed07a648b89270c7a248442988ff12521f1448f8bbd15460abc5bd82490ee624944a28b2f059a12945e48c4519261fcc55c8a2f14a21eec5588c4f0b3e077c6528d050022141c17c86a90a1e25642338d35198e26cc4c28aaf03d2082433581d510e2345446888291666317434c884918ca14b20f4ccc7177a2a8c1578b7b0492245c49389210ee618f442988ff12521f144928945165e0b342528bc9188a324c3f98ab9145e29443dd8ab10b3e077c6528959136626145578c4f1a0a141c17c86a90a1e119c69a8253050634544148b331a4a349c5158699109222740ec8b97195232640f4872b14c6283a0c3c921117e24943a286850ee6214c24f86af150a061c47b47f3925223fc00884bd123e248449388bf122e18f442987c5124a1d14342877304be151c0b48209042a075457a83650bba1f4446d8a848f8b12bc1a783f088cf24843b9891710a6))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc2de839d0b7e1d0c315868281a7230449482c110e212f400b8187122e0b441af83eb10fe0e5c58880990f4e20e426540578b3e245a01fc871007e0d941b1891b03522414062403f922e21c44928929097a2cbc0d4887f086234141f8803f0e9a15f4178890508da07fc0e68a090b3608145de81d3188e1bdc45a805701321dba02bcaa3055e245c00b8a2f157207b4367823917921a343fb86a90e4214ec4fa851d145624a443884bd194a324c49281a9030e011c1ab8d15150603bc38a8c5d10da28fc0498b25171e23ec0b1831f0f561cc413c403f835224a448b8871002e249425e8047007e0fc431b8d0510fe213c6638aa3055e28bc55c81ed0d9e2cbc11c830f123632943908c93030e0d5c3468d1516f6015c04c85790aea28fc0d2885b16d20c6451587d7040a034c37b8aa3055e245c00b8a2f157207b43678b2f04721a3418c8cc7061e329468a8905167e24445de8607188e23ec47e82190e621aa442482b481a7317457b8905177a086442482e50f960b144438a9b0652275c0f08c470a0622fc3a2834302c2201202bcaa3165e245c00b8a2f15722dec0d4892910e2249425e8047058200fc1438d051236097c4278cc7055e07b43678239061e3294649818706ae34545418c5d00ae21c40d4887f106600fc49287db0fae081437b8017122e2a0c62e8b7b035234146638aa3055e28bc55c81ed0d9e2cbc11c830f123632943908c930d1a345442d84fb118e28ac30381a506322bdc4828bbd04322a4417287cb110e0ca40f08503068623ec085405796d20fdc5038057120a2ef45e482190faa2bdc54882e50f960c6c0698b41033d089649281d10e86089215ac33f05690c6e5bc892481a70abc0f686cf165e08e45e48a9112361da406982c4821723f4599873102150ad63e583a2850f241448f403f925221c425e804705820d7c1f583970132061c1688917002e1c8449281a9032e2a0c41f803f0a8620e4265403f8542123c179803e84f32c940b189850626221c19481e10a060d0c59983c51952241454d8bbd1789064e1a08163130a2abc1e48bcf153632a45268192827704ec0b481a90499064e37288890652064c0f04091922e167c438814f12520b042418187081a02441a941ad8e86208429741a989c621c20d2c30f098e2bf4452895c83372ccc1a141938a0620241ad413b920a247a069caed153502c65bd813b0d6502460268378808f02c4048892910e2011c257834f094d02c62718870812324944948871008e102c4918917012224a442c8046812321ac2cf884f01222da452584bd0861024643884df0121011e4388929097a011c2718488808f249c48b80b1124a15bc43888ef0326249448b80b1129e21c44828929124612f42a088d10e42061c12f8047122e02c44388929124623440cd892b01a6247a0cdc7d30cd61ef2023c86b0b3e11b4275877b109e0bc44228a19111a138c1a38205149605a443f8615008e17140fe819a8327246c33086570c6a230438484e30cea0eec1a389ed09e6196436887dd10fe1cea058c0b1125221c425e84e3091102c64938215125221c448b80171246021c25e8721030e24940588925122e005c493892910e2248c1af819310e2085448283a68327246c46081931236230432b892306be150446887210b3a1c6c3f08b5f0e060744266887f07e218dc43581a48327247c270887f0db902c6482886b0b3e02440d0877b15062c7c158884f108a2cfc42d89ef111a138c48480990586064c15a8a4b0c12181c47d88fd11b60fc44a6891b10fe14541cd8397040a1d5444a8787095a06a40d68279050e02a437b831b086624d405887cc874f247c270816904be151a1d1c887130a0ca455781e116660d0c28142c599521fbc5578b3317260ca40f0850306860d6c21187f31399091e16284c918a2091a199c52906650026240828100110dae157865b07dd0da6584876116910d6e69783fa868734b41fd434198a229fa194cd350c7d0c7e4a387e885cb143c3f442398cf608e216acbd50471052e0a5891683570a0c0d584a284c71d1c5b6413b8276136a12cc4130c1d05260a4891e843b141c49542198f76246a044c4d7011107e626f83a283ef08741b541e98cca08620bbcb5b04a104ee0f688608233241448f84e304be28b2069c4e1097a0d7c30a81f9033d033e5e487d50fe10246482891e802f23fc00b40898512030200bc871002e022449484bd0911022e25e834f05090226271887080931bac49287d1109e246c384856f11de1984460801b1482177427e89ed039a27e406740338eb6245a00dc92511de2dd200bc9270036005c494818712460b044388049082a102c48289d9123e022416a85d9006609d40fb4089882622d420380908093006c08c80171252061c43884bd124a245c09d884f0d5e241447f89d9093e13f452082190f5210c400884ad06ca05dc0a481d712362654580863116ee27141b48a4700ca1c2c0c18877110a2fec29787ff06a5006e493892910e2005c4918af5030e0b0400d84150822102c20988b508d2176448289d904ea247c0a481f6803724a4438801712462bd408c8aa3055e061c30083ef0d9e2d0425e8089124a245c09d890511fe23ec47e89d90d5e127c0088bbd04321ea46828149095a246c59687630c422f5411c8bc902ee006c286866101a5) (q (ReplayFast.packedGroup 6 0x24a425f818712460b441f58b1101a609d4141858f0fd9042e49488710066247425f85811926249468289271236230448b859f02161b74435841506a5042e48d8917002e167c4278971198e2a8c1578a2f157207b43678033148a1a345c88b7b12ce24742a8895d06322cb434b8b290e1a0c3c3b18927010a329468a8187124631741ab86a315220c7c3e582c5120a2a6c5de8453179d02160428926810f00cc5c8891d122e005c5178ab91546275c5e78c470c7a1492042c91710e2005c042815309c6042c492856f010e21bc2a081350996213c403880b0b29042e47f810b006621c449484e3123a12fc2d0413585061c744af40ef81b6158a043c1530216021c0858871122e005c0428153026a138407741359236195c38488c104521984468891f026a24e436086c3163a10642ee81950e7103be48b88710066247400b808501de24a20cdc2af03da1b3c5228b91061e1eac58a822b12b9054e482892910e2042c49188ff122e02140a98ae5124a1f44477884f055213f42b781bf03360af4270895f050624a44388033123a138448b8b39002e21a40c3835f14b62b5c4ce84cb0126150c10482588337246c460865715d5054e4388ae5021613844918187158504ee48b8709137d042e48b8a27124a23fc50940ef923618d432b8709118219fc34f88fb0d8e21a42cf84bf05b22c4446786890d0e256c2eb89f711d6242a042c90510e2138c48b80170066247447f8871124e24a408580850a822344077808510e200cc48e88ff125212fc08585a1010e249a077c91f04be1a9425f85a1124a167c42787d112be0934141866b09ce057420d892f16ed021e48d865711822494019891d002e24a448b884f0fa21dec36e85fd111a10542b2833b094206fc30280ee810b21c4019891d11fe24a425f810b0b4224943a48c931a0a2a8c1578917002e28bc55c81ed0d9e29143468b9116f6259c2a8895d06322ef4564870d124e34540c3892318ba0d5c548889b02761a941288351179e2a6c4f88313123e097c25f85a1124a1d246498d050b3e213c3e8895f049a0a0c0b6817109ce106c0428727125e10544438b770652269c0f084270a061f1c043413b9546245c00b8a2f157207b40198b9116f6259c48e8551177a2b2443888ff125212fc08585a1192631740c3892306ae246c5968763061e114c5e78a9b15460abc48b8017145e2ae40f686cf006629143468b9116f6259c48e855112ba0c645de8ac90e1a21c447f8929097e042c2d089250e92324c548889b1a0a27c4189891b0ec6249c4608b2d1a2a167c42789710276221c19481e10a060d0c59983c50f8e098c0088152827721a448b859f1236349469381c3113a26b42ac410b91fe245c5138a13124903be48d88c1009d021e1e2819a80b3248c4688541153a0f0a027c91b132a23b40e84047835a2492019c8ff006624a4438828715de249c492804f122e213c0198871008e2acc49481a90816061c14384c512361c842cf82d30142127c32e8b690cae0fdc43688630546042c345404f806606a4023892910e2102c048404d920a247a019c033035224a443884bd091100ce4938057006500fe56a8afc8067245c4928033144e21c41af8033007e245c00b872109ce15fc2fd88c1124a195c0d48929109e1f4438f8719018623f430383f1009a18dc47d8a4116ee22544ca863b0c62193c145855d0276232c027403f80ae00fa026c92500b217741f8863716ee189c0e6839d0e7a204c5218160807f005c019848d0a86011c0d48017122e24940198a27010e1f440c382d1124a21c449482c106be0fac150832500ea0bcc0cb4033808e06a402b803f1182249448b86570e42213c06980ef0fba2da44368863006615e42f786490bba2c441028917124a011c0d48057007e213c00b87210cae034c43880ef0fba2da401985e313d215bc5bd8aa3055e28bc55c81ed0d9e15e42f786490bba23045888275120a2ef43ea8b9b094a2f2457b818712520b041bc8c5d06ca00446638763194a324c1ab8d15116a013401280c5168227ac24c8b2d074a1acc4d984c90349081624f810a834b0cfc0c9410b922e23ec49280470352015c42789710cae24a443884bd0e42024438589eb02aa1a5434e899509d21d0c1ac4033808e06a43908057007e195c492891701a6213c07787dd16d200cc32b80470352015c00b8721124a245c20a8091093e042c29d85e506761772085c925109e19242ff89eb0bba18144db403382160bc4019410b95460abc48b8017145e2ae40f686cf16f6129402381a90e42015c01f8657124a034c427887101de1f745b4886d17360d9449482c1002234146638971118232946498d15030e1bdc5888275120a0de45de854317921f5438a85ff15ee181447d8a2b0e620cfc3e5888706520784281834316662abc4c288490d660312019c46d0066188a077c925122e011c0d48057007e21c400b8929097a0b04390865701a6213c460887f07e21bdc5888637119e03bc04c8a3f16d2042c29d85e103de27a431587e4821723ec4608649137a07bc4fb862b0382191444c85d681df245c47d865711822c4446782750dee249400b884f12e21c840c380ef11f6195c4608b11119e1bdc41984fb099627dc29d81ef0c56070432288990ba903be5b48863140e0de42a186490e2a17fc49b88250f22) (ReplayFast.packedGroup 6 0x2362818087920e0782042c6d50e7d01d65068823061101b662d82dc807322d419e403383c2293428189cd06b500264948871006624740048b270072241448f4039922e061c0048871124a24a42058033123a23fc26f844d0fba00e442785210b3e12fc3d48b9b16d2248c1fb801106ca11ec3d782c101a6291c22f806d016e0c9c196846508062aa40464039925221c4019891d0012102c47f83f8801321c4271892910e20024019891d11fe12fc2444017890201d2004c87109c6021401989170012199432b891b002e2494331866903de167c4278b9b12462da449482c110e224741fb84ed11fe0044062401790e200243328657123619ac3e9400990e2138c48b88710066247400b8929097e02a447f859f0072246c384800908ae0d3c493841511ca230431a86c71622242c14586870d1217542ff8bdf0bad002608c8aa3055e245c00b8a2f157207b43678033148a1a3401c891b0ec62cb41878b1506322bdc0c3892306ae31740048cc711fe02a40428ca5124a324c2e78c47164a058c1728087120a2ef2043cc93030e0d5c55182af122e005c5178ab903da1b3c0198a4512361d8c596830f162a24942e78c47164a058c2cf8709109e23d40428ca51a2a29944eb8a9b19521f0455783c9124e3414162403991fe21c4019891d007224941a784f080eb0a0406340399252021408c8923058202a400489170b3e23fc4388033123a12fc0c3884f00ea115c1a7851306ea0dcc1bb89270826281c1598b6901261f9c10e846903a600e42c888bf0cf101d64938917109e02a42b789290b3e21c4019891d11fe004425f88ef00ea233c043887106ca24140624087893a021c20a890b118218d409d88fb13d225c43b38b6103a1021e08c8aa3055e245c00b8a2f157207b43678033148a1a340548b2f03360c6457b80750012248c62e88ff120a24a44388033123a2a8c00b8ab9122e28bc597819b026a324c04282c1030e0d5c5728011194a2ef44af855704fa1a8c5108b4105ca021c1fb84ed0189021e48b8d15002e02146828c93006628bc2ab8cc70f9622845518ab90336213c2cf8ca5172224745b480870a761a242c88b550fc60afc65b8192810f245c00b859f10b600cc517855711de324c2b78085194a24a4438891d097e2e4455c8d151546282c09982c5044a2a6c4cf86b9010d01d648b8135109e02a42b781191246167c47f892900ea23044a089e90ce62c4420a835301222ea203ac017122e21c4019891d026a02a400488ef1926213c2b789290232248c1608ae50b3e23fc0088187165e02e4525836505522da4104807506f205f42a18321029a05744828852817302e44828bbc8173245c4388033123a005c47f8929097e34140048cc7010a329408c8aa3055e28bc55c81ed0d9e291434680a903360c6457b818712460d5c62e849d082a2c4445f8c47164a058c17287cb026a213c2b78ae50b3e2e4468a8557120a275c4af8a9b04fa0b145a080f101b626cc05c41418fbe101a08cc8ff028223fc08c8a131925046643888d11252245c00b80090b3e00cc48e88ff010a21ac1a983b7188e2a8c1578a2f157207b43678a45082a24145de8bc9124e2c44460891b165e155c4bc868d0fee1aa445d88fd11f634146638ca5172234540a988710066046448e4153968202e41ae87310e2e2d320a0ca13124900260048ae481730cfc3a787cb130a2abc599888906520784281834306b61ab44e682bf0117293402bc6d50e7e32a2004c91710e200cc48e88ff125202141af83f10c6e0cf42098927002202a425f8187001221c449488ff122e00cc48e8017067a1054493818711a2015c49488ff11a20cf420a8927011621c449488ff122e00cc48e808506be0fc425f8187026a02e41e88ad3083d02e600b8871125223fc48b8033123a0cf409a80a90ade23442a0835f07e218dc20a89270b3e01a4482877b10d605043a58b51107e267455f81968117246c4608b1080af24941e8877b0116246c09a859f120a21ac0a08b508013248c02b82c105a20fac00489fd0a022b0c0cb80b9124a0f3442a83d50ade034c554824f11ea0c8411286c702e2096a069c92308ee0cbc19340c1955e2ccc444832903c2140c1a1835b0d3216c44e640a981a623fc0a980a90182241448f40c1810a21c41af8541006624744948aff026a085402b82c107d621ac43940a9922e21c4019891d002e034c47f815311a215040428929097e160464989251a0a2a8c1578a2f157207b43678a450d1a2e445bd89670aa2257418c8927194a34540c38cc7023224142cf884f0ef621ac10a8251177a2e6c18a88fb06a60d5c1608b2906a21f6c52584ad082a0edc3868849111a1bdc62382e50daa1f2c54d82c501b60354301813311ea13ec14187170ace0264129821301821c441598a37072e069c1ff80a9043e06f435b415396f6249c0ca8929010a248c160887100662474008815307d613b448280c482a7097c0c3892306ae00cc5c88aa3122e005c5178ab903da259c15786cf148a24742a8895d0d1a0c6457b8c5d010a24a443884bf0b02324c4928d05194a3454663890503da259c5de8a2d15920944548835105ca2f3c0c987cb1536054c65a4195920a247a0a9ccb70217209c16240d3924e246c460887111fe042c1af887f0dba0214438892706be21fc4608033123a))) (q (ReplayFast.packedGroup 6 0x2f2416a80f30cde2cb418186730382183411c868e821328ac2ba81330bfe21b414e40cd998e226c4f880908067249c46086350afa249447780330fa21c842368a2710d215fc1dd8bef13f628241a388550086038408b826101c9020e0888066806700cc10c8552806724ac493892900922bd44608635124a23bc0198b8f077608643ac89290afa1d345de8ac90ec62d042368a09068e148c55283ef0616004446c87f8806708642a982190cae249449388ef0c6a23040198c4707c20eec1a385270ee900ce12c8759124e3454495804912522bd40418c5d194a002c1ab8c93124a2ef46638b4104aa275c4008a9b1952341400888d9165a09a44d1881f062e2f2454882e50fde1f2c55782c51666036c06a888913660ca40194083843209643ac80490e9a24945de892b12522bd40418ac9019a154c5c740cd925612f43bd88d1045e1d8c5a08b0300221abc1048b2d03360652041c5531a2a24ac49484bd00922bd43ac82590ef623441178089152e329449288fb0cae324c5de800b198e2d0449388fd1a0a0334623825504c22c0c1d58509002226643578209050609ec25681ff165a0a9c0cd89b3103e0c5c5e4870d15620cfc4c287cb155e2ccc444832903c2140c1a1843d14561a640418a730dc600ac34d861d0e0d033631a892511de234432b884b0e8a0f8421d89890a36149c29f883d019a059c5be40498eb2195c49289230ef62344084821900910426390818b056206844358541043e0f0c0848b05052a190c4fd87d7032220b43cb40498aa6086402441cd994a324c6638a9113ae0b9413c80918f960242024c92b125212f449281cd0eb2096432b87d11246219c3bd88d1045e002c493818310ee0a144cc801106ca236402487210a8215fc2cc826103fe289455541cd8eb20964491877b11a224a41178b8f0e9a07b45de87591682096432b8205103e0c5c5e48929124623443bd827d188e0734288427d801609543f8892b125212f46528d1504b21d6449188d1152e1dec62d8c93124a331c54889d705ca09e455783c9124e34140c188ef16661abc444832903c2140c1a18d2714561a64441803d022227cc4d5826104f908be20a8183124d07b649584bd0cae081449188d10ef61d8c5de8b4115920c2c142801106ca031459681ed0c410736492884b118624ac25e87591246234454b877b0cae249c477857d0c6a1d141f08877050a0044357843b135608bc0e68365038e149c46c867d03a1081649188d1040909f642a80e484f332946498925130a1f04296896a80cf00f4198806684c724943e8829e84b71c8439a872a832b0c2c0ca862084b324ac26f89290a1600441b28a4704c2151a129c92311a20ea40f6424f95361cfc5d585448473105421b41c399262ac44eb8c93124a26143e0896d136506b64908773124a212c493876d0d69069607980b8814b045c0724029814a00a2049c1a5133e0c2a005c927035a002c0498219001623fc495834f09e1024e47f890512360864494892b0022130449089250e8a212c4778265145222fc3b98ac1146204d446c8171081a101c0498415147e1ad411c853b12ed034e43586e8801706b448d8265124e248448e8773117e23ec47e800b01a624943bb845111de212c3a2878f04521f4452a8bdb053223dc0e1880f111e18cc31d82ef0c9e225438983b10d9a1cb430c40579562015a10bc92b095e0fc2069c8ff142502a649088bf0ee623bc11c4057930a2abc599888906520784281834306b61ab402b89cc8017248449388bf0eb2002c31980a911fe0864127892881532494477884b0e8a1b7c49289210ee61ad45db84b10cd203844558166801732946228759168224743a68b8f001624145de82f9124e15f447e88fb11fe248445f8773035a2cbc48d821904a6249464988ef10961d1436f89550dae26cc419883d03de1a140708aa507de034c31089a117921aa419f821702e634546828ac5124a25544d989210e8a324c10c8c450151085e48281ad1236099410c8546815306944de8721053a25dc21282170151094e47f892b043224a425e848880af29345e98056847324844258745020906b649087730caa1ad40d688ff1256086449484bf091106b63ac823911fe24ac32b88fd11f624843b98927118a18d448e863b0c5e15f444f8929035a23fc4948219049d06b649283e111de212c3c7876d03de1dc447c84590586072444a81ad04ea12f43b5424f925612f4244423991fe248449386350432093c11c825311fe093c10c8929125612fc2c04253976e249211cc9210ee6105443c892910ca08e2127c921124e1dcc47f891d0afa08e4494892b043212f424440c193ae21244c280c084732484462892511de212c3a28382846f0a0c5a2422b925211ec397422991de212c3a2823681171324045421f8e420a9a10cc4e311fe24aa10acb630c41084e57d8148840b0fbc0f6c7bd1549070e4908a5f045d06b638984ee83532c245a0891b165a1d8c079830a834f27c439187ee82ef19bc0bb41a5957207945d7417795722f4c46a817683370b340cac793154905f632a81cc80af0d4402b406d80da2a6c0a9cbab173a02dc25d413b95922c8c05c411985761b2a078c81f0d95034e1b5881e818f0da440f40b995aa26ec5a38880816f2eac5cb8b6e8153317413c4091910e2abc59983290686) (q (ReplayFast.packedGroup 6 0x15542b4814a807323fc01c4101820204120bec41510ea0cf2054c921124a23fc493877711de1f4411488f71252020422685a3082a02a20a8c927117e17742bb4135924a249c45f874514220412084c9050212000409a866b0fe904d6084800106be04d20a6c9230a822c1209ac1351246248447f810911a201c43db87fb097a24a209ac135123a01c4518800112461dec3ac87210212234441c884316a20fb457d86e6826b1d6449188d100e200045f9878d026a1dec435884316a104363e289c90f8a0d7431d868f0a7226ca084c8ff125501c6084891b000224a4038810d029a17440a881ad1235054625e800106be06ec17189270afa18d447f82d907e200e44c081d502f9053647f892a821b042400089210ba22b62038c91b021224a448e810d11fe01c2034c069037501c6000892b06be249c52d87cf0c6a23e449281bb00e20b8c10e410d8212000449085d111fe24aa085c5f70856184c39241098002248c084835f0ef624a425e88d11236195c47f8284821323fc4954101924a15b440a864081e32494490884b0fb222441df89ab00d61412069c54101a620c44c840e18c162a9a000c8ff000102560e180d704f1024e1998aa4811b098459e4087853a0ed4515406b810217240a5406190961462025c4d316b207aa000c905000100ce02582c68037246c5968b8880030864495892900020d3c10b400b8d3a261a000c92b0eb22ef449280010066002c5138aa507de006c48e8219125200440fe401b9682246c5968763042a2992005c92b04b20004019891d177a002c3ac8b410982006c000891d043224a4495801103f9006e48d8b2d00361d8c1348ab90b4a299449489dd00d6188410d8151154a01842cf877b11a221ac271822f06a500ce49280330e92324c5de8093165a09a400087591682246c3b185a51436207c5228259042a2e441858b170e1a038462e8a911136002c4918357124e23bc32b88c104c62a9448e892b125212fc68a8cc71a0a02343e58c4713ae2a6c4f880cd155e3494693881d166629b44448329010e140c1ad89cd149a1f1c21382bf157209fc04a83f5021a1632070c2590126246c46886570a8200cc000892b123a24a425f82190ef608bc24e87a9072607cc5c340939256000448e8219125200440fe408d924a1f4447788bf10960f8419c845911ee17744018af30c5a1dc2019c925124e23bc0008c9304b22ef40058cc70eb22d04652809312362cb43b188fb0c6a230413485a51a2a207c5228a1b17921c3410c88fd13b2341401983bb188e2ac417287cb014a248c62e83570119029668a88c10cae24ac48e84c1198e23442a086dd0c96279c43c8a4b13f62e6c4238bb1110e0ca4043850306862ccc5578985196a0d741c286bd1742156a049c001123a0864494892b002207f2046c9d7153632a416287ef01b6035455789b31666293444489cd06520d6c04640338c6a24941f086551615006e5c8891d035226ea000c925000200cc48d892700360994005804108da030c1a388ef0125006e4928265001601043e88a2708da029400d80f70432257a00dc9250ae6039442a801a814b15fc43487210afa2fbc4fd8a09068e215407080a4812315fc4348a270e421f442a082ab0121031e5fd8a4e812724943e8878101a21cf44018548800308643ac892700662cbc3a68bbd12562d040c8892303162ae458480f300022b2449484bd058200440498b8f03fa246a049c92508da1c842be88ef0616024c4cf89c7154a0bc4427856f0b3e28241a380e10b8e27d40a689bd044a292c50340018eb22d040c58ab9018e00cc48d8bbd125624a40008bc9062e00440fe40018016249401989270eb209642be8191124624a46828d1511fa23ec5a0818b15722c24078835718ba11b46528b2f1236324c5de892b198e2b6c57b8a9105ca0704080875904b2249c0c88c5d0016248c1ab88fb11fa345449280331a0a2ef45a0818b15722c240788adb038232946498af715220b940ca846d14e21c84477891b00822cbc66380010fae0bc406888770e7a2a944bf8265177a24ac2a481a302160c0c48a8b8f03f904065048101025204245528915171e00440fe4109924a11b41a3857d141203844fd87210b3614746238109039904a66498193021632da080cc93124a2b44567881d020204a44b5804883fb03140f6c365114d07066528c93124a2d54356835d0091042e3e58c93152224945e781931536042c65a41958066246c335824c831700cc48d818b125106460198927032224a40ca8033123619ac12641958eb21c845a6854110d62344005891b00820994495801111b20d9403983f110fe1ec40fe85c50132066454185f70802184422a4191925200cc48d818b92562bec008814882cf10340b886f48093331c4008a91009104ce2bf88690e42248c15888d1031615043a8809197de27ec42a80a480930b944c2809080672494019846d124e23bc31a88c10092030c1dd8346809309643ac89271a2a24a4492803308da29c446086350afa23bc5a08ab9018e2c24390800b00920d5c47d86570ec6324c5de892b198e329425e82c11a0a0eec4fd851f14120d1c09987210cae23445a689cf01a608bc4ca860d052104ce32a89b901c231746238aa513d6042412a89b310020cfc3e588870652021c281834316662abc4c28163164a) (ReplayFast.packedGroup 6 0x34c0e885d10341034e43580d2812b102c494407b80f615040278095001213843c6409591a20572047cb130c6e2d5c3d4407b89c200241af8929026a142a02cc00900b224144f1405980b20024270878c80b314d4027805912361a7400586951252055420584bd0e15016629a804f00f6016434a81550abd0166004859700b200b429a804f020e16cc2fc407b8012165c02c802d124601ec08386fd154d01ee0278b4c80b300d400484e100b20d7c4158929081626342858927124a130c3ec83bd0a66263c4908535009e249c45f89590e8a22bc07c868f02061bfa02cc04f123624a420585350d3a1a540aa800b097a1c2a027c00909c2032201ac00909c20164491886b0192249c01a802d00b2248c29b80d901ae002402785d680b3249c01680350c0a002427080c90a6a013c2fc85d109ca20ac41b89591249013e2dd859d0fea165c33389c4806b00d4493404780ee301c10584ab013e08f201ac009000200b427080471236013c1aa88f301be280402c84e100120d54016800111e6037c50083f700fe0f4c25785970b3a032413084f701c20264076807b006a240455a405987d6248a027c4e1124a0d7c00480950526013c023891b077a00b42cb859d109e023c0e8887f00b1037e1aa80c905c221f449187b10a8221ac4b94059924a0024270884f0526246c1de802d0b2e1674064892901be17242e080e7124a026408788111042071c1cf856107d60fdc4548058821f14bc3ec850a81cf153449181f909fd037e49285930fb2142a047c9250ad6023c09b8640812b102c494408f8c0626ac41a84fa809f0d7c023891b1252249420584e10012028414980db077a05cc064878d10fe03ac0b089211152228c26c816b0299011e1af84e11252142c48180090fea05fc0c0844b0b2e138401680c91252102c0f38aef011e028425e892511c61f640278925109e167c0238a41037e27f42e08094809f230402740c985061c741d5409f844e119c48e408f924a15ac0168603001213841af809f011e032449182e107d617441e58921128a20ec24a40c986be24942b5802d0c06002404789230ba2167c49084fb019224ec54c409f813e00242e888371289027e4358922811f167c52b402d80120004130835f124e00b44928101095e29dc1e9807f00de07741be814700ba028c0a285b5083a246c490845d11821dcc550847f09ea17343fa8175088100b61af80e70226037c31d802d123a24a425f88da805b24841eb8261013e249c270835f0916046c571892d1182246c4ef885d03b618ec0ad815f123a24a43cf8bb9011e1d940ee817102da0b6c45a802c81bf138404f878d06be044c490848b1246249c4688143021e046c460891b15c6217406f80db0d261a9c2c1819d00c62bec399414385061bec1d5411b92461dec468878d10fe22e2087c10f124d044e1af84e1125203ac1f8892709c218dc43f89a6821f278c39486f90d8d03ae4d4892681cf027c270892706be2bec1f6887f01ce027c1af892709c2000443f878d0ee622fc3a289111096248c494848b097a236c601814714ee20fc36b40e79242122c37882d712461e1448288d10695027e1af84e1013e03ac2858928813f13744908927013e23141af800104c2249408084af07a61de403f806f03ba0df449184cf0146107407340eb89ba24843b987d9124e238c26e89210d021d1404f88c506be09844a2815107c60f3c1e983d9112618940c987530eba14c429989ab03b618c446f88e110f61fac08780eb14d624a40ea811b02be05bc089841d09521b6423c814282a324843a288c50381050e54f82b70c71027e494809f123503c627084ad07b2078a04fc1eb05c2248c3c284e10002095c141870f123a165c26e8921124e098442c815115de237436484610286027c492820b077a078407841eb8816138412b828902e616ac1af83ed096a10e423a846308bd079e33586530fe9078648e863b0dde1b6a0e1c9250cda079c40a89ab0f2e18dc4c541c189f227944a541bb92421dcc090410f80861724087401382fe003c00984df13b506b60aa869483532484623835704aa20020d2c335066e08c20d1c1e516821d8c0d24195934a0d320c9c3db07a605f44924121924a212c0be411f83b2048408f419195722dec05c8ac90cde2e9c3e1418b96f6257430f8afc82fb249c490874515090546173887d054a01dc53a403f96f61d841248b09094a2d0448d8b2d0ec603cc01f402f923609b401d802f01d1052e40c881b0611039e1e980e6826b138c4818a3282131c842374105829e25f2080c92507a6032a00dcb41003502a63108056812b2cfc49140798002241448f40518a2e0142038c89b13e21f2c557888716660ca41a1850300d308640f0405193ae329404a4039979e02145448a9a80030864482810915b200042e88921124e22fc1af877307d601c413286f5087e05c41418929058212f43e7803903aa01440848ad9000217441af892905820fac038826500d202a42764051923a05f4417805100022b641af8109124e17444908773125205f441787cf117e04040ea8ad9021200042e8835f125212f4160807104ca0f4c2e9829700f2030c04c838b068e281c421882f0aaa13ec2e3814a820324943a2810080a30ee41d08397026a026402883d3075a210c41c893111ce14ec0a883470e82)))) (q (q (ReplayFast.packedGroup 6 0x2a943ea8bc9018a246c59681830cae279c0d1887911fa23ec38689fb00c2311c4bc8ab1063e017c3e588cd0e42029204ac00904c224140cf4087923224a2025c00900962414519404b801201ec130806d11fe23440f489050a8e0eac144827b00961054013809503062cec323885d15c6246c0628363013a18544a6809a80970024015807b11a207a44828553171e24741d58bbd028623ec47e800116f62d0415d88ff04c2266435f8637124a324c68280d1010e21fc68a83630b3203dc3c98b9b169a05240308aa5147a0d744908c4707de0ea403e81f104aa12944b38a491102012c5d286a915620d4404280cc810f060c59d891b06ce127203dc07b00120984482854680f705fc0c08407125223fc285406f801201ec48e826100de23fc482845b0a8d01be03d891d012e2494260806d010e0aac48e84c110ce01b40218ae3129601bc01b8949123624a445a80170dba23fc4828509093a21e44cc814304ba0e1c1c78141095a1504188875708ee27ec2044087814201ec48e8097124a0aac3a48c930aa22e440008b7b0f360984260802b10ce01b41a483630726099c5a088d10f1a150415d8905028623fc47e88fb02ba1ed43dc83c7177a23642a980f90442088c5e4891b165a2ae43df831911821b743b1879308fa068c68a8879154a0d0438689fb0cbe091c0b18d05010e311c12780cc814321fc050885d117e2304490891b120a23fc1d5825d1462031430a8a5b129a0a04234809d013502864828094813712b4478409584c2151c3358094812f130447f848880f701ec1a7892911fe085a03dc07b012324941558749192600240008b7b04c200ac66389291a2a0244494800900da053c0458179116a23fc20640919682234415d8ae10f1a241447f8bbd0a8e00441048d0512362cb40c18763054e2a5c117819b042a21e4215849f094a1f5456a813b0316031c4b184590e1a2a942a98921188e2e3c56e804b15620ea4038808506a2278401e809080f70024494840b04c201ec0bf818111fe1032045c90514f101ee482854680db0024482803504c2137c2a38a4711fe0044494403b806a246c4828942806b086447f8035124a24a41a78216806b01ec01588fd11fe23ec10c8905177a0024000826116f6248c68a808b12362cb44608143075628cc2a381750dba21dc43c803b145224745c78253001200045bd82691346259c440892312c20a9c4d988c10dba21dc43c803b049212945e480cf168209843bd8cc713f603dc3c98b4d173628f4552869b1096211c03f86211762311c6498d05006900ee491886b007500d662d89d7164a00d40368070811724a447f8219120a002400888d88077248c3bd89fb007501ee47f8219120a002403d88c1123624a4008820914f101ee525821910fe1f5c3ed89230ef6234459a406f808601044a54035956200d40b1404f957205da01ac0b7165100be37982df04b500ae482802b124d00b648d89950bb500ae00484e113c61e341d58283005a00ac45f89210ba2248c468877b10d6210c5a8402b806a01bc48d800904c2138420d887f005e1e340158095124617444908857006a01bc48d800904c2138420d807b10fe00bc027878d00561d14488877312461744494878b097a17244fe88db06de269c045409591a21dec45c408b94be190203dc08b09c200b400489e307560a0c017806f1236098420d807b0056213c3fa885d117e2b8c078892107ae0b443c483cb05fe1f4405f8095010201dc04d8208812b0024000822d07ae09840768a93012e2f1a045c4e1005a00244f183ab050600bc037891b04c2106c03d802b109e013c2e8887f12421d143b9878b1252172425e88db151e05f203dc92310de1e3449188d10a821dec077890e80df00d4270800906be21fc460802f0056213c36e89230ba2018e490852b0dbd00be1af802e80bf0cfc682898506262abc02f8928805f249c0178921009e138401588bf11fe24a41f88637067a24843b9884b082a20fc0be40399536054c01c405f96662e4c19480690a060d0c1ad86ad103a022c4e6402f801213841d587f504c20f5c02f83cb017e01bc2d185b704de01644938063012e02ac01788ff07e224a2037c92700c6246a017c07d008212ac0fd893508d6066401781b1016a073c156830680c7138443f80351182002436e85d11245017e00483d7006a13843c687f50f0a0b4416b892311a2016448d89271252193411780a080b301044648208809f138449488ff085100ee49188d116a100ae004800104c224941aa84af14ee0f4c03f806f0202051c1be81dd00ba028c0e7802b007600240008261124a01bc257835507a601fc1be805d0202028c0e7802b005a182c53b84e10b3e24143fa83ab00c60a0c59f892307d606543d88099107213ea01dc0ed007a00ec490891b08fe1fd40ba84710b9a1dcc550403580120004130803500be0024027892300b21744490405f924a0d5425783d3164201fc037845d0202017c51c405986be24a4493804f1246016400484e100f624a4075885880f701ec04a87d910b224a204ac2e110b210ac3d9819680f7013c491892908f6102c17084bd07d60b0429e404f924e01ec02c84e1005a013c1af8095052624a44c6850b0fb2034c06b89211096080206bc92700f60164270802d0012013c1af8095052624a44c6850b0fb2) (q (ReplayFast.packedGroup 6 0x6c06340318582247c13088ad090e08ac50a8b4308f60b4c1418155092e150c151832300a60e041f9838d006201f411680b2827f3294493802b198e04fa0a0c4e314f104fe3bf83050846044204bc407012d04ee0d38485124904966928d2709a60d84222899704d6049407c413998ba01c209bcb2d059a246c31081370e9a2b243b1830a826f2dec0224135939a01a2014c029064d00ae0158905123d01a6444835b00d1033e067891a803f2dec05c801e826303fc5c6404d965a09a42d28005009904be558889a80e3275c54d8a9100e104a608a8b6307dd006e00d8350824f0864482843e82430b9457c889a823b0a2426b84b907f9046e5018bbd0162161435940bb923a2e444e04045965a246c1668621017500665118019028e011208ac07504322494494834f01c1044e558805e82232b1c066410f8f620822083c1ed00d904160d6842e80a7248c16980528177259c09d405f924e017c0044023923e23fc0b3401d8046007202dc05b122d01a605d8068820710ac2c483988203214442582fb1242264c17e40f990be245a078c36b032103be0908920809f013c0fb405980b2245a076c127001100d601a891680c7213c03140eb881608ba073c9a7124d01be43f806e81c323fc10b40df903a002206bc91f03da012a069c0f71571000648f800116f6092415d8b711681034625287d5169d033e59681a281632d0433780b0819b221c05d834300d30334034400180020022066c8ff0a05017e47f805e810f23fc043407191fe01c202bc8ff00ad032e47f80cc818f23fc09440c191fe0302024c8ff009102fe47f81cc817b23fc22640bb91fe0ca205bc8ff058902d647f8ac4815723fc239401191fe0042054c8ff1425029e47f83f0814b23fc28540a391fe1b12050c8ff0b01027e47f8508813b23fc206409b91fe253204bc8ff127d025647f8998812323fc226408b91fe10c203dc8ff081901e647f87a880df21d44954067924e248445f81ba80bb1354139405b84c201dc071405388060b2a023c079001100ee43483b4807324944088676806b04444ab402180422ef42d9402192361d8c596826913462d0405c89330c41007e4eb80388033006400f802100a500164828004802b18dc25788f7027e1162002c92711fe24ac01d8035000a24843b98415002a267c10c8a13124a212c3a286d7149621fa01dc005117e248201ac005124223fc4958035095e24943a2803b0ac21d8c48d800904321dcc47e88fb03761e3c419883d038a0c240338b1b125204e408e8011042613ea01ac03b0ec6246c5aa8b530d561ac400289210012098400088bf11fa23ec01a89250e8a2c3c101805b01020dfc200403b91fe24ac3b1891b16a600241308001043218dc00a892908221bd40c28c07041100d647f8a12802b18dc47f821913310016002800904c208644828546800b00d400a800904c2000410c837107822d4c47f892b120a1d8c48d81af036e05b40c28407138e25341d5803b00ee2bec03987ad041606cc48e8005057208d4023806f048602f405f80bb02b2029c0ab8432807700d447f8763123605b410c81cb002224a201ac171133500560048261000223fc495805d0012241410c80150ec6246c5184015812a00d4004800104c2022c47f892b00f623ec48288fd04320dc41e08b5516a606dc0de87fd0d6201042c38763138e00ec03b8a790592249c0c2818914ee082c1018637095a12ac22c854903ba1d0c0e8809f03b200544c982fb10a20f745fb8a7316ee2aa409c828908aa024411e401583b223fc495800904c2000403b800d002a271c015837105d20bac11f877d008d02563b1891a80bb24941ef834f00b902460978131048900ee234803b124d00d604588ff1256241447e800904c2000410c8b5516a6151c3b189c7133e1ac4355891b008206140c48a77124a10ac3e8803511fe24ac004800104c20864482854716a61d8c48d818514ee24940c4804113b2301c493863708b215240ee874306020a6c1958345121100d64938035012218dc47489d30406211c5304091924a1d8c48d84590a9207743a18a1e811724143b1891b04322c3203dc7d1149624941ef805c80eb23fc495406f851a08f4120828e80cf052c03a405d924a12bc03f80cb06fa028c02e81b280732dec01c40618b66151a025c06d00961e8c3d2892900c2157c0aa806702f6022a033c8ff116e241400882370d150186494826100c223fc0088209120a151a030c91b118224a425e806d00961e7447f80110b0224943c7810500da012c3ce802b1236230449484bd11fe1604492878f0f46195c4828bbd045e266425686371926341447d88fd0a12060c43c887700022dec5968269049234543d287a10586331c5a089a3094a1f545e4806107ea02242a98143075624745c78961092e244c347827b01220a444b38155021a1a8465281150bce019c23b875713c229cc51d83b3159211643868c47067e1e4c3e58aa5015101860158905177a00045bd8b2d04d2092448d89a3094a2f243ea8b41125212f42c08c93124a34546638ab913f61e4c4f381a300c22a943868c471562050c2fa88cd101a329402f404b80da0d240158cc700de3294004800116f601ec0258ab90ec2092404a8b41161223fc4688541094a24a468a84bd002216046828925192603444828793177a) (ReplayFast.packedGroup 6 0x151c4948927097a00fc20a8413116a1bdc20388fb15f6236c3d88459013221a4085404d923a00fc0f688b4809312f404e80650e1500fe25e8657124a212c00187d1124e027404a849f00ca005401c870b089d00c6494840b120a247c130854702fe01ea016c92700122bec0364003800624a200bc4c1123e005c125401b9242311c202401783da05fc0c08096800f14cc0714003843200ac02384bd0142324c4928d05120a247c0028011177a0024652892716f6331c68a80571a2a086425e80a1124a241448f88fd11f627644938657118201f449388c10cae345410c8047097a028464989251a0a0024482891f04c200445de89d9194a001c3a2884b0caa005c20a840b01d6244453c82751246000451980c90582000c491835705823174209840b0056011c5bd8a4b06ca126c2038469041200dc2ec8025065a0e0455c8379063a0b2c65a8b09019e00fc42283f305ea0bdc3ea859f03c62b2c09280488007236c05388f90c5607bc00a85331632081c248805500061a7429a897b0209005e482891f097a0864004892701160d940368053124e241448f84bd008e0864045836500da00244ec80a1124a1abc0258095095a027c0038d1500222ef45bd8b4100620aec00b8bc9094a01340a440178036011c5bd8b410232249c10c8905123e00244ec84bd01160d9405089250d5e012c62e8c93177a2b6c57b8a910242249c10c802b120a247c00489d9097a011c045836501422494357804b18ba324c00d8a91177a2dec5a0811915b601b41ab8095002a1d14425849f0b2612b46828261000a23f447d8ca5198e1f2c0638017124e00ac482891f097a0864045836500da0b0405089250d5e127c32b8d050012098400888fd11f6257c0118209050604f42f6806102aa00b413a8ca50056331c0aa84210d2634941ae8110805b24745b4837910c6150c0d589eb0d3a2a0200bcb2d00a20d440168aa507522e3c00b8a29157213245688acf12ea037c0958165009101f6490878f0e8a212c03e802b008e2dec4938219097a02844928063154a0abc1248c451242195c6498011120a2ef448f89d90012329466384150816104c075891114f209d44918a3305822d041f784a501a22f2404388db06ca101c10480270bb200945968381157232d40678112810f105449289211096249c3a288c111f2039c315838280fb022c24f86af06ca1b5c0778b1900da18c445581c9058210ec44f889502be15c43ca405792362cbc134824900fa10542058a790cd608240b4836515f607b403987b116822ae448e8b8f0132169407984a50faa259c05c8bd30e6e212438681210f9601441a880570056011c5bd8269049224145de891f000a2d042d287d5157203cc05c870d124e1bdc47e88fb194a331c48888d1150604346238aa50225015e62e805680fb246c10c84bd120a004404583650291015e03e80c7188a2e5c5cf896b00ad01f6493802b198e248c62e8357018d00b632b89250f32172c0dc802c80a328d409f401b924e241448f84bd0432022c1b2806d058202844928745093e1abc58c884b0b2600440a48b410cae0864015804701422494482891f000a2ef4004892716f62cb4067802104d22ae45b489a307ea17cc2f885e9017602e41d589eb01f618840818aa50b962712003c9271182195c68a82190012241448f80070036311c10c802b008e12f40508c93124a34140088bbd123e0024652892716f6331c20a840b0dba29e44918c5d02d2082400080b506ae06a45a081ed00e62ae41b48b8f094a259c5e48b2502c604843e5813f1592275c54d80b701b603544d980c08037008c0b68140800f311c49388c10cae345410c802b008e12f40508c93124a34144828bbd123e23f447d89d9001232945bd8cc7165a09a41248051082a102c20980eb0dee1b7453c82751246317451983ab05820d5c0d489a3094a2f24592816302421f2c003802b008e2dec59682690492268c2528bc9168231744918d05043232944938cc706ca101c23485d9004a2ae41658381019e32d408980930181001e04d80a7095a001c57d81ed00e62ae45c7813f019e006a003cb4112460b04209840b165a249c015804716f6331c45a84690bb200941968ab905960c7406780f306620cac19783f316de2aa40038b8f00ad01466238219097a02844928905123e2764004892701161abc1b2804b00da31740d48053124e241448f84bd008e0864045836500da0d5c160800913b2028449286af0096317404a84ad093e027c5bd8b2d04d2092468a8c931a0a2ef44d184a517922c940b18121006201440648357043200ac02384bd0142324c4828bbd16f609a412489a3094a2f2459281631682249c4608657124a341448f800511fa23ec4ec8009194a331c13a8477090222e4005830d00fa349c44b86991456220c00389ab10a2213c0468aa51572131c078811280fb00ac6638925192604843e58ca5008e2dec06680bf166602ec557873516b901464828bbd008e2dec59682690492268c2528bc9124e247c10c808b06ca01b41ab800913b2028449286af00960984002842d00a2249c48f806d08d201945f44051824e00ac66387cb19263174592816316822cb468a8ca5124e011c5bd8131085a2ae406780f313ae01440638a9b155e114c05b8b33041e03540668b8f142d014e05680868037))) (q (ReplayFast.packedGroup 6 0x3e62e800f0006249c2118611105a00ea007c0710176033c05888fd02e2063c4ba88b5020200bc0ee808e801b00ac0018905001228cc0948c93125204540038921124e006448e8b8f0036003400788d1055616643af400d920a247c64980190036002448e800d1466098421f802b120a247c13d8289000e311c490800904aa2ef40238b7b0002000c09484a517921aa432b8927118224a468282611a2a04543e88749198e21a407b8a0502662da407483570b5e0f741f285dd06c21b7409c401f801200ac482891f04c204544288a5d154a000c0238a3302522d0432b80051a2a24a45de8749000e2dec48e8b8f12ce00845c7891d0056241448f800904c210fc07280d314ba2a94623892104aa2ef40238b7b000212945e486a9050628cc6828a03006a046c12884d31562007c065896116ca0212010c0f10afe007c4168a8a803f311c490800904aa00ac4828bbd008e2dec00084a517921aa46828927198e248c62e801506ae01c406e8422803700ac0018047120a002448f8a3302522dec5c78967123a2a940038c47124209545de8001094a2f243548b41124e23044948d0504c2001468a81150fa21d2466380c301e221a40998b6906ae16bc2ee86dd18ba005403880d901ba28aa00cc00d154a001c6238921001209540158905177a011c5bd891f0002000c5198129094a2f2435482610a8e10fc6498657124e23044948d051a2a04543e88749198e154c12e8281157221a45028b6911fa16bc2ee86f70dba248c62e8357003201c46928d27087a110c5398a5d01c6108c0408232803300ac08a87d110d22da414181290012241448f8261177a249c0238b7b01760084058820d031a2b44567861b12ea082c2ef861711d202044f58448801b001c6238921001209540158905177a011c5bd891f0002000c5198129094a2f2435482610a8e10fc64989291a0a345408a87d10e92249c663800d0056249c4608003022a1b74155875f10f227ea006c92318ba00645528007188e24840048255005624145de804716f600040018a33025212945e486a9192624a46828d15022a1d244938cc7124631741ab801b02421f2c00f80071242248c1ab8c5d188e002412a802b120a2ef40238b7b123e00040018a33025212945e486a904c2151c21f8c931252341468a81150fa21d244938cc704ba0a044348b69001a01c40108a3102e2101a00fc91d171e003c4eb807115363494693813b14da227455781f5166601a44e6893d00220d9421380c5075d00661ab80a70c6e00e400a825d05020244006841110d201c45b480bb004208440874015805634146638115188e24840048255120a2ef40238b7b123e00042528bc90d52248c62e801b02421f2c1ab8aa514662d04493891d171e003c4eb80711536349469389d5027629b42238aaf03ea048c5998069139a24f4008842706a2013c1d48afb0dd9003e0238b7b12ce248c552891f14662d04130843f000a2ef402280f11592017451880ff023a03f40d280f7091e1154234400d9a4a349c21e844314e6297403582330845001e00189270056011c5bd8cc7120a247c5de8005000e31140c38261001a246c59688c504d2092434682f9001e04543b9865700c61d243e8884b0e8a252c3b689291a2a2a94021890d1a0a12945e486a9002a08645198547003e2d042a984bf042a2ae405c81df0b5e17745888911003209d462e80231926019c0e18ab100be18dc4978071012a0d945438d251a4e0b0401384470051007e5c7891d002a24145de8007188a00ac0238b7b001a2cb413482490d1a0be4493891b001e04540318aa5121a12945e486a9030e1dcc462894b0086000c48f884b1a2a24a44aa874904c200145198b41042a04dc00f8007030e000c482891f001e04543e88773001a246c49388c50dba01bc1b2804a803f317400f80231925007e0158d05124e011c663812f15621f2c00f80cb0276349469389d5142e2abc2238841175a2ccc259813480470db40704015924e003c08a87451096003448d88c5000e241448f892300da1b740ea8704801f241448f84df000e061c130854702fe0604494840b00f500360548929120a247c0038187000604543e882190dea28c40b8800d14621054011400d80ce18dc20380a6800f08640038905123e000c493802b002a241448f800704be000c015800d059e0bb408a81df144e0164030400d800600343e880a91249003600680030056241448f800704be249c054892510960ce449481f9001222fc0ef8a2700c216bc518878d0bba2c4448882750012004416084070412016403b876f05ea003a00ac92300da002405481d514f22c34492866b12221f4442583390bb9003e1ca8326801b241448f800702e21bd40044007920a247c00189270056246c4628015001a074c007806d08d20024130803700620604012811512521dcc3e8884b0e8a2aec0ef85af0bba1b740c18275097a0e4416588db05ea001a018c21914f100560048219015200c401f802b124a212c00187d1124e246c00a887710f22fba00ac929120a247c25e8261124a212c00187d10ee6151c4938745118a060c0248413080e013446d8015007205845b9404d91fe0fc201fc905123e02a451983ab050624a413085471236013401880a9123624144928003123e1f441d582831466195c4f588fd04c2) (q (ReplayFast.packedGroup 5 0xe3c4a883270ef6035a007ca27122d002e48f8261000e0004490800d05a62474494800109be002c00180a500220e3c1b282a3148e0184246400d8002249c482891f09be01b41b280a51251002e0048905123e24a400084df000e2484016803315f6105c04a84ab05a6000c0528011011211ec03d8387148e004c07a83e8800b249403f834f0002001c4908003124a0dec25783890155000610c80a91926001c015890500022cbc0028ab903ca24840048003022a289c48d80411252247c1308d150fa21d244938a330a8e28c40b884070022029c06280590c6e07b442a8039123a00545cd88d1055615040844005808e000400389210012246c0068005095e01fc1ef801d02890016482891f005a324c0068009120a247c00389210002246c02e826112520d5c08e800b005634146638905177a000c000891b00121614094891f000a011c5bd8b2f022a2d0410a80b90e92001c6238269049212945e482550e1a324c0068d150fa2249c427827100e231743bd84e315f6012a005c00f1a4a349c21e800b09a6110c53981b50105003e0158905177a000c000891b00121614094891f000a011c5bd8b2f022a2d0410a80b9000e311c1348249094a2f24558892104aa1c340208d0504c234543e88749124e331c0658071010a317422988670ef6234415585410afe1c842cc811716cd0036003892100562414001891f022a2b7c513400181520864000400b924e3494693899714da03e408f89b101d900060158003022a289c0038c471242002412a802b120a2ef40238b7b123e00040018a33025212945e486a9168209842a3843f192624a40028d15022a1d244938cc7154a0034021803d008200dc4a48b2d042a02e4558800b0aa6097414084bf157221a43c1805f002207b408388b50396027c05e804900f2075c21a87df150e0e1c56684ad015e28ec43b85dd025a27ec2bd400b805624145de804716f6247c0008003001228cc09484a51792001c623800516820454596821501722ac455282550d52098421f82830cae341468a8749124e24745c783a9001625844f0869906a20214065400b805624145de8003008e002448f8a33025200145bd8b41022a2cb410a80b9000e311c4908255000212945e486a904c210fc14185470cae249c4948d051a2a1d24663892318ba0d5c03884d30d3201cc45a8049001500364ec8aa5000e311c490800904aa00ac4828bbd008e2dec48f8001000628cc09484a517921aa41308547087e324c32b89291a0a345408a87d10e92249c663800d10a2213402d8a5d01c6039403680d306ae007c2a984bf001e241448f8009124e000c08a87d10095) (ReplayFast.packedGroup 1 0x1d40048005120a00ac001800f0002247c26f80071242003416980030fa2249c11d800b002e09dc1408929081611ec16080bd0146))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800084008000000000080008000000000000010008000000024000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800084008000000000080008000000000000010008000000024000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800084008000000000080008000000000000010008000000024000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 50, 53, 87, 100, 159, 175, 219, 230, 235, 251] 0x800084008000000000080008000000000000010008000000024000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
