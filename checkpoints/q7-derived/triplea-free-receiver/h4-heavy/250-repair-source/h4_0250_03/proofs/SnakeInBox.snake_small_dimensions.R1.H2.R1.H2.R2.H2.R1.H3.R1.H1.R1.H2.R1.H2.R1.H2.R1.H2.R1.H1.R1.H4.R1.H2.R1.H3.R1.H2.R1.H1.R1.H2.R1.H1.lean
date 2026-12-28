import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x105e04406)) (leaf 0x1101a1)) (.fork (leaf 0xc21642b849) (leaf 0x1e23b458871))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1776e72a2)) (leaf 0x19a31442845)) (.fork (leaf 0x1fa2043e87b) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x12f6574ac)) (leaf 0x1762d459833)) (.fork (leaf 0xf61ac3182b) (leaf 0x60040))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3846f85f)) (.fork (leaf 0x19a2b44888d) (leaf 0xdc5b124a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x11b62f26e)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x10815f) (leaf 0x1fa3ec7a87d))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x14624c42883) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1468dc)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1d2394648a9)) (.fork (leaf 0x1b22644b895) (leaf 0xf15db3b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1348b8)) (leaf 0x15229c51827)) (.fork (leaf 0xfa1742d81d) (leaf 0x2023e47b8f5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x18ff182b0)) (leaf 0x1ba3346584d)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x13b66f280)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x108a0f) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2644a885) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x126645488)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xd219c31827) (leaf 0x2023fc7e8f9))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f236464899)) (.fork (leaf 0x15222443885) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x161ebc296)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xf21dc34839) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1da394668ad)) (.fork (leaf 0x11419b) (leaf 0xfadee25c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 24 4 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 56 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 36 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 30 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 63 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 39 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 33 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 50 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11402803) (leaf 0x10a60d418)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1b21e42c849) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x181efc5f6)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13466127c)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1c2374688a1)) (.fork (leaf 0x1622844888f) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x139842)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1c61ac32863) (leaf 0x1fe3ec7b8df))) (.fork (.fork (leaf 0x720dc14819) (leaf 0x1c23646b8c9)) (.fork (leaf 0x18a25442805) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x156ea6290)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21dc33837) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xf5de43c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x114e2226a)) (leaf 0x1d22a4538a5)) (.fork (leaf 0xc217c2b84f) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc30841) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x145683286)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe21b434831) (leaf 0x620b414825))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13225c49817) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x13c848)) (leaf 0x1622b454831)) (.fork (leaf 0xe21a432829) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x115189) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x16ced229c)) (leaf 0x1822f4588a1)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1822f45c8b5))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xffdf825e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 34, 66] (by decide)),(prev h 25 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 44 [36, 60, 108] (by decide)),(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(prev h 59 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 37 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 12] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 66 [74, 98, 2] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 47 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 28 6 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 42 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 53 7 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(cycle h [90, 92, 94, 96] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x108609264)) (leaf 0x1c62cc558a3)) (.fork (leaf 0xc21642a819) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x17d6f32a6)) (leaf 0x1ce32463847)) (.fork (leaf 0x1021f43685d) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x13165b4b4)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xfa1c43684d) (leaf 0x7f07e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xde5b524c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x11e635270)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1c21842e859) (leaf 0x1fa3745e87d))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be3646b8d3)) (.fork (leaf 0x18a22442883) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x15369f28e)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x108175) (leaf 0xfa1b42e84d))) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x1422644a819) (leaf 0xf3de03be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1358ba)) (leaf 0x1ce2a453827)) (.fork (leaf 0xfa1742681d) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2bf)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021fc3e879) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1428d4)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe21bc34851) (leaf 0x14226410819))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1d638c51863)) (.fork (leaf 0x16a2744a885) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x128e4a276)) (leaf 0x1622bc568a9)) (.fork (leaf 0xf21c434867) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f636c698cb)) (.fork (leaf 0x15222442809) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x14d8ea)) (leaf 0x1171bf)) (.fork (leaf 0x1021e42c839) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xfcdf225c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 25 2 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 58 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 36 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 31 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 66 [65, 68, 98] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 46 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(start h 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 34 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 52 1 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x10ce12266)) (leaf 0x16a2b452885)) (.fork (leaf 0xbe16c2984b) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x188f0a612)) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1ec3785f) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x13766727e)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xfe1c43782f) (leaf 0xd212414809))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x202384688a1)) (.fork (leaf 0x1a62cc4b893) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x13a8c4)) (leaf 0x1da2f4588ad)) (.fork (leaf 0xea1b432863) (leaf 0x1fe37c5f87f))) (.fork (.fork (leaf 0x1721e420839) (leaf 0x1b235464899)) (.fork (leaf 0x14e23c44887) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x14a864)) (leaf 0x1822fc5d83f)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x15229444885))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1762744d81b) (leaf 0xf85e925a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x117e2826c)) (leaf 0x1d22c454889)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1e2384688c9)) (.fork (leaf 0x1021e438861) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x149e8c288)) (leaf 0x1722d44c839)) (.fork (leaf 0x1021c428831) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0xb212423845) (leaf 0x1f23c4748e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x12ce524a2)) (leaf 0x1e230458831)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x118201))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1c237c6d85f)) (.fork (leaf 0x15626c4788b) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1508f0)) (leaf 0x1aa334648c5)) (.fork (leaf 0x104a07) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1e23bc74871)) (.fork (leaf 0x1c23045089d) (leaf 0x1035ff260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 26 4 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 61 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 38 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [32, 60, 92] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 29 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 43 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 35 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(bitC h 63 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x106e0640a)) (leaf 0x1c62cc528a3)) (.fork (leaf 0xb215c24819) (leaf 0x2023c458871))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x17a6ed2a4)) (leaf 0x1131c5)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1306594b0)) (leaf 0x1762dc59833)) (.fork (leaf 0xda1ac2682d) (leaf 0x6604c))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x19a2b446885) (leaf 0xdd5b324a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1388c0)) (leaf 0x15e2b45582b)) (.fork (leaf 0xc217c2e821) (leaf 0x2023f45e87d))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ba35469895)) (.fork (leaf 0x14622c41803) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x150e9a28c)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1e43a855) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1b22644b889) (leaf 0x12c828)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x110e1a268)) (leaf 0x16e2a453887)) (.fork (leaf 0xc21742681d) (leaf 0x2023e47b8e9))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2b7)) (leaf 0x1da3746684d)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x13e6754e8)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe21bc36851) (leaf 0x720dc0c817))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d639471863)) (.fork (leaf 0x16a2644a885) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x13b8c6)) (leaf 0x17e2bc5588f)) (.fork (leaf 0xee19c31847) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15226444885) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012822) (leaf 0x164ec2298)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1f21e43a869) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1422744681d) (leaf 0xfbdf025c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 24 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 57 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 36 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(up h 126 [128, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 45 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 27 5 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(start h 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 40 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 50, 82] (by decide)),(inc h 51 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1338b6)) (leaf 0x16a2a452885)) (.fork (leaf 0x10c159) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1857032aa)) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x13f84e)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xe21bc3384f) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1c2364688a1)) (.fork (leaf 0x1a625449883) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x12263d272)) (leaf 0x17a2b45588d)) (.fork (leaf 0x1c61ac31823) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1f23646b899)) (.fork (leaf 0x3105208c11021441004) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x157ea854e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe1dc33837) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1d638c658ab)) (.fork (leaf 0x13a26c4988b) (leaf 0xf75e725a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13683c)) (leaf 0x1d22a453889)) (.fork (leaf 0xfe1842f84f) (leaf 0x1fe3f47d8eb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021f438861) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1448d8)) (leaf 0x1722d454899)) (.fork (leaf 0x1e21c436831) (leaf 0xe21a418829))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1de39c718c7)) (.fork (leaf 0x16e2644b817) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x12be5049e)) (leaf 0x1e2304588a9)) (.fork (leaf 0xf21c434829) (leaf 0x20238460881))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19623c4688b) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x16fed829e)) (leaf 0x2023045e841)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x114a27)) (.fork (leaf 0x1c23045089f) (leaf 0x1015fb260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 60 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(inc h 32 5 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 47 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 35 3 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 54 6 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x10960b414)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xf21842c849) (leaf 0x3e83f07c0f51e43906a074))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1548f8)) (leaf 0x1d2324638c5)) (.fork (leaf 0x1fa1f43685d) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x13365f27c)) (leaf 0x17a2e45a895)) (.fork (leaf 0xfa1b43282d) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023846f8a1)) (.fork (leaf 0x1422444788d) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x11f637270)) (leaf 0x1d62b45582b)) (.fork (leaf 0x1c21842c821) (leaf 0x2023fc7b87f))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x14a23444885) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1546a128e)) (leaf 0x1fa3045e8b5)) (.fork (leaf 0xfe1e43b857) (leaf 0x1fe37c3f85f))) (.fork (.fork (leaf 0x10714b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xf4de23c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x113e2026a)) (leaf 0x16e29c43827)) (.fork (leaf 0x10315d) (leaf 0x1f23a46c879))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021fc3c871) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x142e7e284)) (leaf 0x1722dc54899)) (.fork (leaf 0x1021c437831) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x105145) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x10f195) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x129e4c276)) (leaf 0x1e2304588af)) (.fork (leaf 0xf21a433829) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x14e86c)) (leaf 0x2023045f8bd)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1be2844f88f) (leaf 0xfddf425e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 25 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 37 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 31 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 46 7 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 28 4 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 41 7 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 34 6 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x10de14266)) (leaf 0x1ca2d452885)) (.fork (leaf 0xf616c2981b) (leaf 0x3ec3f87c0f71e43986b076))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x18c7112ae)) (leaf 0x19a32c4584b)) (.fork (leaf 0xfe1dc3785f) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1408d0)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1de1fc3786b) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x13225449885) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x125643274)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0x10b139) (leaf 0x1c236464859)) (.fork (leaf 0x18e23c43883) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x15eeb6294)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x106a0b) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17626c4981b) (leaf 0xf95eb3d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1378be)) (leaf 0x3a05c0b015229044028)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1b635469853)) (.fork (leaf 0x14621c42883) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14c69128a)) (leaf 0x1722a44c839)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x820fc1c837))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23c4748e5)) (.fork (leaf 0x110197) (leaf 0xf05d93b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x12de544a6)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xda1ac3182b) (leaf 0x54028))) (.fork (.fork (leaf 0x17a1f41e81d) (leaf 0x1c237c6b85f)) (.fork (leaf 0x19a2744688b) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x173ee05be)) (leaf 0x19231442845)) (.fork (leaf 0x10c17b) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c230450899) (leaf 0x104e02262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(inc h 26 6 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 33 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 49 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 44 5 (by decide))⟩,(up h 92 [84, 76, 28] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 35 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(up h 30 [14, 62, 94] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(prev h 55 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x106605408)) (leaf 0x1141a1)) (.fork (leaf 0xc21642b819) (leaf 0x1e23a468871))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1528f4)) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12fe584ae)) (leaf 0x1762dc598a3)) (.fork (leaf 0xe21b43582d) (leaf 0xc3))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x116a2b)) (.fork (leaf 0x19a27446885) (leaf 0xdcdb224a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x11c63126e)) (leaf 0x15e2b4558a3)) (.fork (leaf 0x10aa13) (leaf 0x1fa3ec5e87d))) (.fork (.fork (leaf 0x105133) (leaf 0x1ba354698c5)) (.fork (leaf 0x14621441803) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x14fe9828c)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xa213424845))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1b22844c897) (leaf 0xf1ddc3b6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x10fe18268)) (leaf 0x1ce2bc548a7)) (.fork (leaf 0xc21742a81d) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x2b3)) (leaf 0x1a23346288d)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xbb56f2dc)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x13be704de)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe21bc36869) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1aa2744c895) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x126e4648a)) (leaf 0x1622bc5388f)) (.fork (leaf 0xde19c31847) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x13224444885) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x14c868)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1f21e43b839) (leaf 0x1c236450899))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744d88d) (leaf 0xfb5ef25c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 24 5 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 36 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 30 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 126 [125, 94, 62] (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 45 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 27 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(start h 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(prev h 39 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 33 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05404805) (leaf 0x10ae0e41a)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0x1b21e42c819) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1558fa)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x134e6227c)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1de1c43786b) (leaf 0x11221404805))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x2023846e861)) (.fork (leaf 0x1a625c4a893) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x12163b272)) (leaf 0x1d62ec5582b)) (.fork (leaf 0x1c61ac33863) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1c23646b899)) (.fork (leaf 0x3105209411821441004) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1576a754c)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0x1ee1e43b837) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e2744d893) (leaf 0x12d8aa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x11562326a)) (leaf 0x1d22c4548a7)) (.fork (leaf 0xc217c2b81f) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021f43c861) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x146685286)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xe21b428831) (leaf 0x15229c14827))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1d239c718c7)) (.fork (leaf 0x16e2644b887) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x12b64f278)) (leaf 0x1822c456831)) (.fork (leaf 0xd219424829) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x1fa3846e89d)) (.fork (leaf 0x13623c4688b) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x14f8ee)) (leaf 0x1822f458841)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1fa3d45e8b5))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1c22844f89d) (leaf 0x130830)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 18] (by decide)),(prev h 25 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 44 [60, 12, 108] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(inc h 37 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 32 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 47 6 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 28 7 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 42 7 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 35 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 94] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x108e0a412)) (leaf 0x1c62cc51883)) (.fork (leaf 0xb215424819) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x17e6f52a6)) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xfa1d43685d) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0x13e8cc)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1da1f43886d) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c237c688a1)) (.fork (leaf 0x19e2bc4780f) (leaf 0xdedb636a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x11ee36270)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1c21842e821) (leaf 0x2023fc7d87f))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b235c69897)) (.fork (leaf 0x18a29442883) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x153ea028e)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x10c175) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1161e9)) (.fork (leaf 0x13225444819) (leaf 0xf45e13c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x11361f26a)) (leaf 0x16e29c51827)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x1f23d474879))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021fc3e861) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x141e7c284)) (leaf 0x1822e45b899)) (.fork (leaf 0x1e21c437869) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1aa2d44a885) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x12964b276)) (leaf 0x1822c4578a9)) (.fork (leaf 0xe21a433829) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f636c6989b)) (.fork (leaf 0x1922a448889) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x168eca29a)) (leaf 0x1822fc5e8b1)) (.fork (leaf 0x1f21e434839) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1e23bc7386f)) (.fork (leaf 0x14227c4b88f) (leaf 0x12f82e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 25 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 58 7 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 31 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 48 [46, 16, 112] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 46 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 41 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 34 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 52 6 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x10d613266)) (leaf 0x1ca2b452885)) (.fork (leaf 0xbe16c2981b) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1578fe)) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x13866927e)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1de1c43784f) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1c234450861)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x124e42274)) (leaf 0x1622b44682d)) (.fork (leaf 0xea19431825) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x1f23846c8c9)) (.fork (leaf 0x12e23c43883) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x15deb4294)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x104177) (leaf 0x19a31446885))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x17627c4d81b) (leaf 0xf8dea25a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x118e2a26c)) (leaf 0x1d22c454829)) (.fork (leaf 0x1be1fc2f857) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e238468851)) (.fork (leaf 0x20220438841) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1458da)) (leaf 0x1f23045c8a9)) (.fork (leaf 0x1e220438831) (leaf 0x1021c420831))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0xefdd8256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x12d6534a4)) (leaf 0x1131b1)) (.fork (leaf 0xde1b435863) (leaf 0x4c018))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1736df2a0)) (leaf 0x19a32462885)) (.fork (leaf 0x10817b) (leaf 0x2023c4708d1))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023c477871)) (.fork (leaf 0x1c22844e821) (leaf 0x131832)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 26 5 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 38 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 33 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 49 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 29 7 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(prev h 35 6 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(inc h 55 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 120 [119, 128, 56] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x10760740c)) (leaf 0x1c62cc538a3)) (.fork (leaf 0xc21642a849) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x153876)) (leaf 0x19e32463847)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x130e5a4b2)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xe21b43284d) (leaf 0xf3))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x11de34270)) (leaf 0x15a2ac5188b)) (.fork (leaf 0x1c21842f821) (leaf 0x1fa3d45e87d))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea35469895)) (.fork (leaf 0x110a1f) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1478de)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1d432855) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f23a454869)) (.fork (leaf 0x1422644a889) (leaf 0xf35df258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x111e1c268)) (leaf 0x16e2a453827)) (.fork (leaf 0xba1542681d) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2bb)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x13f6774ec)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1e21c43786d) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1d639c71863)) (.fork (leaf 0x13225442815) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x128649276)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xce18c23827) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13222442809) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x165ec4298)) (leaf 0x10d1bf)) (.fork (leaf 0x1f21e43a859) (leaf 0x202384608a1))) (.fork (.fork (leaf 0x10c151) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1ba2f44e88d) (leaf 0xfc5f125c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 24 7 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(prev h 36 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 31 3 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(start h 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 40 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 34 3 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(inc h 51 7 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x10c611266)) (leaf 0x16a2a452825)) (.fork (leaf 0xf61742d853) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1887092ac)) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x13666527e)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x1de1c437867) (leaf 0x720a40c809))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x2023846c861)) (.fork (leaf 0x1a626c4b893) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x12363f272)) (leaf 0x17a2b45582d)) (.fork (leaf 0xd219431845) (leaf 0x1fe3dc6f87f))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1f23846c8d5)) (.fork (leaf 0x3105209411822042882) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x15aeae55a)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62744d88b) (leaf 0xf7de825a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x116e2626c)) (leaf 0x1d22a452889)) (.fork (leaf 0x1be1fc3085f) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x16210418829) (leaf 0x1c234466891)) (.fork (leaf 0x2022043e871) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x148e8a288)) (leaf 0x1722d454839)) (.fork (leaf 0x1e220438869) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1ee39c718a7)) (.fork (leaf 0x16e25c49887) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x12c6514a0)) (leaf 0x1e22c454891)) (.fork (leaf 0xe21a424829) (leaf 0x10e201))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3846f8db)) (.fork (leaf 0x15623c45883) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x720c414827) (leaf 0x1706d929e)) (leaf 0x20230450841)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1c22844e899) (leaf 0x1025fd260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 26 3 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 38 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [4, 12, 20, 28] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 32 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 48 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 29 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 43 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 56 [52, 64, 120] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 35 4 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(bitC h 63 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 28] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c03803) (leaf 0x109e0c416)) (leaf 0x15229451885)) (.fork (leaf 0xf21842c819) (leaf 0x1111f5))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1816fb5f4)) (leaf 0x1d232462849)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x133e6027c)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xfa1b42682d) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1c23746c8a1)) (.fork (leaf 0x14224447889) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x11fe38270)) (leaf 0x1762ac5188b)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ae34c63897)) (.fork (leaf 0x12a22442805) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x148860)) (leaf 0x1822f45683d)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf55e33c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x11462126a)) (leaf 0x1622a4538a5)) (.fork (leaf 0xc217c2d81f) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021fc38861) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1438d6)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1e21c437851) (leaf 0x1c228430821))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea394718c5)) (.fork (leaf 0x13225c49887) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x12a64d276)) (leaf 0x1622b454891)) (.fork (leaf 0xf21c434865) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1922a444809) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x16bed029c)) (leaf 0x1822fc58841)) (.fork (leaf 0xfe1f43d85b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0xfedf625e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 65] (by decide)),(prev h 25 5 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(bitC h 57 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(prev h 59 6 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(inc h 37 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 31 7 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 66 [68, 74, 2] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 28 5 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 34 7 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 53 5 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x10e615266)) (leaf 0x15e2a4538a3)) (.fork (leaf 0xc21742d81d) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x158880)) (leaf 0x1da344668cb)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x13a66d280)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1de1fc37867) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x18220420821) (leaf 0x400708de1b834050060)) (.fork (leaf 0x16a2744a893) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x125e44486)) (leaf 0x17a2b44682d)) (.fork (leaf 0xee1a433863) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23846c859)) (.fork (leaf 0x18e29c47887) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x14b8e6)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21dc3a839) (leaf 0x1422744c895))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12e8ac)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x11a62d26e)) (leaf 0x3a05c0a914c29044028)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x1141fb))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1b635c69853)) (.fork (leaf 0x12622c42883) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x14d69328a)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1021e420839))) (.fork (.fork (leaf 0x19216428849) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422644b895) (leaf 0xf0dda3b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x13d8ca)) (leaf 0x16e2d459893)) (.fork (leaf 0xde1ac3182b) (leaf 0x5b036))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1c237c6785f)) (.fork (leaf 0x19a24446885) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x1766e52a2)) (leaf 0x1aa33462885)) (.fork (leaf 0x1021f43d86d) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1e23b474871)) (.fork (leaf 0x1c230450891) (leaf 0x105603404)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 26 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 39 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 33 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 30 3 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 44 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(inc h 56 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x106605262)) (leaf 0x1121a1)) (.fork (leaf 0xf21842c857) (leaf 0x2023c474871))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x152874)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x12fe5827a)) (leaf 0x16a2cc51893)) (.fork (leaf 0xfa1c43686b) (leaf 0x43))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1c237c4f85f)) (.fork (leaf 0x15a27446885) (leaf 0xdc5b1360))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x11be3026e)) (leaf 0x2e0580a914c29044028)) (.fork (leaf 0x10915f) (leaf 0x1fa3ec7687d))) (.fork (.fork (leaf 0x103133) (leaf 0x1b235469895)) (.fork (leaf 0x12621441803) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x14f69728c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1021fc2083f))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1422644b889) (leaf 0xf1ddc256)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x10f617268)) (leaf 0x16e2bc548a7)) (.fork (leaf 0xfa1842e855) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x18ff1862e)) (leaf 0x1da344668c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x13be70280)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x10a16f) (leaf 0x420740c815))) (.fork (.fork (leaf 0xca13424845) (leaf 0x400708de1b836068060)) (.fork (leaf 0x16a2744c895) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x126e46274)) (leaf 0x1622bc5588f)) (.fork (leaf 0xee1bc33863) (leaf 0x2023fc7e8e1))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x15226444887) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1626bd296)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1f21e43b859) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1da3945686d)) (.fork (leaf 0x1422744d895) (leaf 0xfadee3da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 24 5 (by decide))⟩,(bitC h 15 1 2 (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 36 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 30 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 45 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 27 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 63 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(inc h 39 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 33 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 50 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x10ae0e264)) (leaf 0x15a2a452885)) (.fork (leaf 0x1b216424819) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x15587a)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x1346614c0)) (leaf 0x1722dc53897)) (.fork (leaf 0xe21bc3582f) (leaf 0x9211404805))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023846e8a1)) (.fork (leaf 0x340580a012223044010) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x120e3a272)) (leaf 0x1762ac4582b)) (.fork (leaf 0x1c619431823) (leaf 0x1fe3ec778df))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3105209411822042804) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1576a7290)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21dc2b837) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12d82a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x114e22442)) (leaf 0x1622a453889)) (.fork (leaf 0xfe1842f857) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021f43c871) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x145e84286)) (leaf 0x1822e45a899)) (.fork (leaf 0x1e21c436869) (leaf 0x720dc14827))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x16e27c4c897) (leaf 0xec5d1254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13c8c8)) (leaf 0x1e2304588ad)) (.fork (leaf 0xf21a432849) (leaf 0x2023e470881))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1c23746689d)) (.fork (leaf 0x11e23445883) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x14f86e)) (leaf 0x2023045e8b1)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1005f925e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 25 7 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(pinD h 60 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(prev h 37 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 32 2 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 47 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 28 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 42 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x108e0a264)) (leaf 0x1c62ac51883)) (.fork (leaf 0xf21642a849) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x17def42a6)) (leaf 0x19231c43847)) (.fork (leaf 0x1fa2043e86d) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c815) (leaf 0x13e84c)) (leaf 0x17a2d459895)) (.fork (leaf 0xfa1c43682d) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c237c6c861)) (.fork (leaf 0x11318d) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x11e635468)) (leaf 0x1762b45582b)) (.fork (leaf 0xc217428821) (leaf 0x2023fc7d8f7))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x11221441805) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x15369f53c)) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x10a175) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1101e9)) (.fork (leaf 0x1b22644a889) (leaf 0xf45e1258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x112e1e26a)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x1ba1f42e84d) (leaf 0x1f23d4748b9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x63e)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021fc3e871) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x14167b284)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe21bc34831) (leaf 0xf21641c819))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13a25442815) (leaf 0xe8dca252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x128e4a492)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xe21a433849) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1b634c6589b)) (.fork (leaf 0x15226448889) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1686c929a)) (leaf 0x118a2f)) (.fork (leaf 0x1f22043c839) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x14227c4d88f) (leaf 0xfcdf23e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 25 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 58 6 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 44] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 31 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 66 [65, 68, 2] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 46 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 28 2 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 46 [38, 62, 110] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(finish h)⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 41 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 34 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 52 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x10ce12422)) (leaf 0x16a2b452825)) (.fork (leaf 0xf617c2d853) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x15787e)) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1ec3783f) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x137e6827e)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1de1fc3886f) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x820e418821) (leaf 0x20238468861)) (.fork (leaf 0x1a62cc49883) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x124641274)) (leaf 0x17a2c45682d)) (.fork (leaf 0xea19431845) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x1f23646a899)) (.fork (leaf 0x18e23c44887) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x14a8e4)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x19231444885))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0xf85e93d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x11862926c)) (leaf 0x1622a444829)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1fe3ec5d87b))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1c234464851)) (.fork (leaf 0x1021e438841) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x14585a)) (leaf 0x1822e454899)) (.fork (leaf 0x1e220438851) (leaf 0xfa1b41e82d))) (.fork (.fork (leaf 0xb214424847) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x12d653278)) (leaf 0x3603c0600b115c2b048030)) (.fork (leaf 0x107169) (leaf 0x42004))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1962ac4788b) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x172ede2a0)) (leaf 0x1ca334648c5)) (.fork (leaf 0x10617b) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023c4778b1)) (.fork (leaf 0x1822844e821) (leaf 0x103e00260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 26 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 38 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 33 2 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 29 6 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 56 [64, 40, 120] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 35 6 (by decide))⟩,(low h 88 [87, 86, 96, 72, 120, 24] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 55 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x107607262)) (leaf 0x1c62ac538a3)) (.fork (leaf 0xf21642b819) (leaf 0x1e234458871))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x17aeee2a4)) (leaf 0x1151c5)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x130e5a27a)) (leaf 0x16e2cc51893)) (.fork (leaf 0xfa1c436865) (leaf 0x73))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1c237c6e861)) (.fork (leaf 0x15a2344280d) (leaf 0xdd5b3364))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x11d633270)) (leaf 0x1762b4558a3)) (.fork (leaf 0xc217c2c821) (leaf 0x1fa3d46e87d))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea354698c5)) (.fork (leaf 0x10ea1b) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x14785e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ea1f43c875) (leaf 0xf21a42c849))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1f23a464869)) (.fork (leaf 0x13225c44819) (leaf 0x12c8a8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x11161b268)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xfa1842e81d) (leaf 0x2023e47b879))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2b9)) (leaf 0x1ba3344684d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x13ee764ea)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe21bc36831) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1ca38c51863)) (.fork (leaf 0x1aa2644a885) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x127e48276)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xee19c31827) (leaf 0x2023fc788e1))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1be36c698cb)) (.fork (leaf 0x19226444885) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1656c3298)) (leaf 0x37c3005f8ba16c2b84f03e)) (.fork (leaf 0xf21d42c839) (leaf 0x1822f45089d))) (.fork (.fork (leaf 0x107151) (leaf 0x10f1ed)) (.fork (leaf 0x17a2844e81d) (leaf 0xfbdf03de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 24 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 57 7 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(inc h 36 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(inc h 31 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 27 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(start h 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 40 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 34 2 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 51 6 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x10be10266)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xbe1742d853) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1568fc)) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13f8ce)) (leaf 0x16e2cc53897)) (.fork (leaf 0xe21bc3382f) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1c236468861)) (.fork (leaf 0x1a62cc4a893) (leaf 0xe1dbc24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x122e3e272)) (leaf 0x1da2f4568ab)) (.fork (leaf 0xea1a432863) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x1721041c829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x15a6ad558)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a26c4981b) (leaf 0xf75e73cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11662526c)) (leaf 0x1d22a453829)) (.fork (leaf 0xfe1842f81f) (leaf 0x1fe3f47d8db))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1e2384688cd)) (.fork (leaf 0x1021f438841) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x148689288)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1021c434831) (leaf 0xf21a41c829))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ae2644b817) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x12c651278)) (leaf 0x1822c454831)) (.fork (leaf 0x1d21e438869) (leaf 0x4004047f0fc1f03c060080))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13623c45883) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x16fed85ae)) (leaf 0x1822c450841)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x1822fc5e8bb))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1822844e899) (leaf 0x101dfc260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(inc h 26 2 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 32 6 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 92] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 48 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 29 2 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 43 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 35 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(low h 128 [127, 126, 124, 120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 54 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x109e0c264)) (leaf 0x16a2a4528a3)) (.fork (leaf 0x1b21842c849) (leaf 0x10f1f5))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1816fb2a8)) (leaf 0x1d2344648c5)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0x13365f4bc)) (leaf 0x17a2d452895)) (.fork (leaf 0xda1942682d) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1c237c50861)) (.fork (leaf 0x1622444788d) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11f63746c)) (leaf 0x1762bc5582b)) (.fork (leaf 0x1c218428821) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be35c69897)) (.fork (leaf 0x18a25444885) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1546a1540)) (leaf 0x1fa3045e8ad)) (.fork (leaf 0xfe1e43b837) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xf55e3258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x113e2043e)) (leaf 0x1ce2dc53827)) (.fork (leaf 0xfe1842f85b) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1be33c6588f)) (.fork (leaf 0x1021fc3c841) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x143856)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe21bc28831) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x107145) (leaf 0x1da394718c5)) (.fork (leaf 0x111195) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x129e4c496)) (leaf 0x1822c4568a9)) (.fork (leaf 0xd219c24829) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c23746d89d)) (.fork (leaf 0x19226444809) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x14e8ec)) (leaf 0x1822fc5e841)) (.fork (leaf 0xfe1f43d86b) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fe3c47786f)) (.fork (leaf 0x13e26c4b88f) (leaf 0xfe5f525e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(bitC h 57 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(prev h 37 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 31 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(prev h 46 7 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 28 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 34 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x10de14426)) (leaf 0x16a29442825)) (.fork (leaf 0xfa1842e85b) (leaf 0x10d1f7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x18c711620)) (leaf 0x1d636c6584b)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x139e6c280)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xfe1bc3384f) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x18210418821) (leaf 0x400708de1b034050060)) (.fork (leaf 0x16a2644a893) (leaf 0xe55c3250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x125e44274)) (leaf 0x17a2b45282d)) (.fork (leaf 0xde1a433863) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23846c899)) (.fork (leaf 0x14e25c47887) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x14b866)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21dc3a869) (leaf 0x1d232454889))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12e82c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x119e2c26e)) (leaf 0x3a05c0b015229844028)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x110a1f))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1aa34c49853)) (.fork (leaf 0x10e21441803) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x14ce9228a)) (leaf 0x1f22e44c839)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xf21dc1c837))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1e23a4728a9)) (.fork (leaf 0x114197) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x13d84a)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf61bc35863) (leaf 0x5602c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x151872)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021f43d875) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1822844c821) (leaf 0x105603262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(prev h 26 6 (by decide))⟩,(up h 82 [90, 66, 18] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(bitC h 58 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 62 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 39 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 33 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 30 2 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 44 6 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x106e06262)) (leaf 0x1c629c528a3)) (.fork (leaf 0xf21642b849) (leaf 0x1e23a458871))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x179eec2a4)) (leaf 0x10e1c5)) (.fork (leaf 0xfa1ec3685d) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x720640b815) (leaf 0x13065927a)) (leaf 0x1762dc59893)) (.fork (leaf 0xfa1b43582d) (leaf 0x64048))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x13a2344280d) (leaf 0xdcdb2362))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x138840)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xc217c2e859) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x14624c45883) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x15069928c)) (leaf 0x1822f45d83d)) (.fork (leaf 0xfa1e43a865) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1422644b819) (leaf 0xf25dd3b8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x110619268)) (leaf 0x15e2a453827)) (.fork (leaf 0xfa1842e84d) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2b5)) (leaf 0x1da3346284d)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13de744e6)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021c43786d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1ce39471863)) (.fork (leaf 0x13a2644a815) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13b846)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xde19c31827) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15224444885) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x14c8e8)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xf21d434839) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1da3345686d)) (.fork (leaf 0x13a26c4a88d) (leaf 0xfb5ef3dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 24 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 57 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 28] (by decide)),(inc h 36 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 65 [69, 73, 81] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 45 6 (by decide))⟩,(up h 94 [93, 96, 30] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 27 4 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(start h 2 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 40 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05406805) (leaf 0x133836)) (leaf 0x15a2a452825)) (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x184f022aa)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x134e624c2)) (leaf 0x17e2dc59897)) (.fork (leaf 0xfe1c437867) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1c237450861)) (.fork (leaf 0x1a626c4a893) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x121e3c272)) (leaf 0x17a2b4558a5)) (.fork (leaf 0x1c619c31823) (leaf 0x1fe3dc778df))) (.fork (.fork (leaf 0x820e414819) (leaf 0x1b235c64899)) (.fork (leaf 0x3105209411021441004) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x157ea8290)) (leaf 0x10f1bd)) (.fork (leaf 0xfe1dc33857) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0xf6de625a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x115623444)) (leaf 0x1622a453829)) (.fork (leaf 0x1be1842f857) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021f43c841) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x144858)) (leaf 0x1822e45a839)) (.fork (leaf 0x1e21c436851) (leaf 0x820e418829))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xecdd23a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x12be50278)) (leaf 0x1822c454891)) (.fork (leaf 0xf21c434849) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba3546689d)) (.fork (leaf 0x15623c4688b) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x16f6d729e)) (leaf 0x1822f450841)) (.fork (leaf 0x1f61f43d83b) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1c22844f899) (leaf 0x1308b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 18] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 60 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 37 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 32 4 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 12] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 47 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 28 7 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 35 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x10960b264)) (leaf 0x2c8550a614828c41022)) (.fork (leaf 0xf21642a819) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x154878)) (leaf 0x1131c7)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x132e5e27c)) (leaf 0x1ea2d459895)) (.fork (leaf 0xe21b42682d) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1c237c68861)) (.fork (leaf 0x12223c46889) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x11ee3646a)) (leaf 0x15a2ac4582b)) (.fork (leaf 0x1c21842c851) (leaf 0x2023fc7b8ef))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be35c698c7)) (.fork (leaf 0x12a23444885) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x153ea053e)) (leaf 0x1822f45a89d)) (.fork (leaf 0xfe1e43b867) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x10614b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xf4de2258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x11361f43c)) (leaf 0x16e2bc53827)) (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x2023e474879))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021fc3e841) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x14267d284)) (leaf 0x1f23045c8b7)) (.fork (leaf 0x1021c437851) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1d2394718c5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x12964b494)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xf21a433849) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1922a44c889) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1696cb29a)) (leaf 0x1822fc5e8a1)) (.fork (leaf 0x1f21e42c839) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x12f8ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 25 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(pinD h 59 0 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 37 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 31 5 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(prev h 46 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(prev h 28 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 41 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(prev h 34 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 52 7 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x10d613424)) (leaf 0x15a29442825)) (.fork (leaf 0xb614c2581b) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x18bf102ae)) (leaf 0x1d63346584b)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x140850)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1de1c43782f) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x20238450861)) (.fork (leaf 0x13a2644a893) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x124e42482)) (leaf 0x1da2c45682d)) (.fork (leaf 0xca18c22825) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1c236464899)) (.fork (leaf 0x14e23c43883) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x15e6b5294)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x105177) (leaf 0x1722a44c889))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17626c4988b) (leaf 0xf8dea3d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x13783e)) (leaf 0x1d22a444829)) (.fork (leaf 0x1be1fc2f84f) (leaf 0x3f43f07d8f21d43685d07a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ae35469853)) (.fork (leaf 0x12621c42883) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x14be9028a)) (leaf 0x1f22e454899)) (.fork (leaf 0x1e21c428831) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xd216424847) (leaf 0x1d239c648a9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x12de54278)) (leaf 0x1171b1)) (.fork (leaf 0xf61b435863) (leaf 0x4e01c))) (.fork (.fork (leaf 0x17a1f41e82d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a23445885) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x173ee02a0)) (leaf 0x19a32462845)) (.fork (leaf 0x10a17b) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1e23bc58871)) (.fork (leaf 0x1c22844c891) (leaf 0x1318b2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 26 5 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 33 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 49 6 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(low h 125 [126, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 44 4 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 23 1 5 (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 30 [22, 62, 94] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(inc h 55 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x132834)) (leaf 0x1c629c51883)) (.fork (leaf 0xf21842c855) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1538f6)) (leaf 0x1ae32463847)) (.fork (leaf 0x1021f43a85d) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13165b27a)) (leaf 0x10f1b3)) (.fork (leaf 0xe21b43282d) (leaf 0x7c078))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023846f8d9)) (.fork (leaf 0x15a2744680d) (leaf 0x12689c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x11de34466)) (leaf 0x15a2ac5182b)) (.fork (leaf 0xc21742c821) (leaf 0x1fa3b45e87d))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12a22442883) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x152e9e28e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1b22844c895) (leaf 0xf3de0258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x13583a)) (leaf 0x1ce2a453887)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023e47a879))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2bd)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x142854)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021c437869) (leaf 0x820e410819))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1ce38c51863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x128649490)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1922a444885) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14d86a)) (leaf 0x1101bf)) (.fork (leaf 0x1f21e43a839) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xfc5f13e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 36 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(filled h 59 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 31 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 46 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(start h 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 34 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 52 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x10c611420)) (leaf 0x1ca2a452885)) (.fork (leaf 0xba16c2981b) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x188f0a2ac)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x136e6627e)) (leaf 0x16e2cc53837)) (.fork (leaf 0xfe1c43784f) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x820f41c831) (leaf 0x1c236450861)) (.fork (leaf 0x1a625c49883) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x13a844)) (leaf 0x17a2c45688d)) (.fork (leaf 0xd219431825) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (leaf 0x1721041c819) (leaf 0x1c23646a899)) (.fork (leaf 0x12e23c44887) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15b6af55c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xee19c2b837) (leaf 0x13225444885))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xf7de83ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x11762726c)) (leaf 0x1d22e4588a9)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1c234466851)) (.fork (leaf 0x1021f430841) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14968b288)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1e21c434831) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xa212423845) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e25c49817) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x12ce52278)) (leaf 0x1e230458891)) (.fork (leaf 0x1d21c434849) (leaf 0x112201))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19623c45883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414827) (leaf 0x1706d95b0)) (leaf 0x400608be1702c050040)) (.fork (leaf 0x10317b) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1422744c821) (leaf 0x102dfe260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 26 3 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 61 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 38 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 24] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 92] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 48 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 29 4 (by decide))⟩,(up h 84 [88, 92, 116] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 43 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 35 5 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(bitC h 63 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 84] (by decide)),(prev h 54 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x10a60d264)) (leaf 0x16a29451885)) (.fork (leaf 0xf216424819) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x181efc2a8)) (leaf 0x1d234464849)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x133e604be)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xfe1c43786b) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x10413f) (leaf 0x1c23746c861)) (.fork (leaf 0x16224447889) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x11fe3846e)) (leaf 0x1762ac5182b)) (.fork (leaf 0x1c619c32863) (leaf 0x2023fc5f87f))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x1ee35c69897)) (.fork (leaf 0x18a29444885) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1566a5290)) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21dc33857) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3605009912c25044018) (leaf 0xf5de4258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x114621440)) (leaf 0x15229c52889)) (.fork (leaf 0x1be1842f85b) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021fc38841) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x144e82286)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1e21c437831) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e2644b893) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x12a64d498)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xe21a432849) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3103205409812022443008) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x16c6d129c)) (leaf 0x2023045f841)) (.fork (leaf 0xfe1f43d83b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1be27c4b88f) (leaf 0xff5f725e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 25 6 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 37 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(prev h 31 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 47 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 28 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 42 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 34 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 68 [67, 72, 76, 84, 100, 4] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 53 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x10e615428)) (leaf 0x16e2a4538a3)) (.fork (leaf 0xba16c2681d) (leaf 0x1181f7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x158900)) (leaf 0x19a32c6284d)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x13ae6e280)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x400708de1b836050060)) (.fork (leaf 0x16a25449885) (leaf 0xe5dc4386))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x126645274)) (leaf 0x1da2f45682d)) (.fork (leaf 0xd219c31847) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c23644c859)) (.fork (leaf 0x13222443885) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1616bb296)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1f22043c877) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0xa213424811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0xfa5ed25c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x11ae2e26e)) (leaf 0x3a0580a914c29044028)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1b634c49853)) (.fork (leaf 0x14622c42883) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x14685c)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfa1ec1e83b))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13225c4a889) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x12f65727a)) (leaf 0x16e2d459833)) (.fork (leaf 0xf61ac3184b) (leaf 0x5d03a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3846f89f)) (.fork (leaf 0x19a2744888d) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x176ee62a2)) (leaf 0x1ca33462885)) (.fork (leaf 0x1021f43d85d) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023c4768b1)) (.fork (leaf 0x3403005089e13826048020) (leaf 0x105e04262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(prev h 26 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 39 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 33 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 50 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 30 4 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(inc h 36 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(inc h 56 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 96, 16] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x536740814d9cde0536733814d9cd205360a6824f8f8e33da082c01b020b08f4082c1ef020b091c082c24b020b0914082c249020b008c082c105049f08d4127ceb7049f391c127ced1049f3974127ceed049f39c4127cecd049f3a0c127ceb3049f3a4c751401b8036093e1248ea48037006c127c2451d29006e125801b80363a12125c2470497092c73a4247848e093e0f78e5e848f08f4123c2471c9908f6126823d847a38c2126ce29049b07b471542359db608d611a8ed8801f003c126c249049b0914126c01b049b092c126c1ef049b091c126ceef049b3bc4126ced9049b3b6c126c023049b3b44126c105049b3adc126cea5049b3a54126ce85049b39d4126ce5f049b392c11ace3d046b34bc71f41059db6041676c81059d5204166a28eaa80473b6c011ced900473afc011cd4b1d81003e011800f8496003e00d800f8492003e122800f83de003e11e800f9daa003e76b800f9d7e003e760800f846a003e72f800f9cea003e742800f9d2a003e752800f9d6e003e75c800f9d52003e755800f9d46003e749800f9d06003e738800f9cba003e00781059c62041672381059c7a041671f8105820a09363bf8cf4801f38a4007c00f1c5508d61238235847a08d672582359c9a08d671f82359c6208d606f8e2a804708d4011c24900470914011c01b0047092c011c1ef0047091c011c23d004708cc011cebb00473af4011cea900473a94011ce9500473a14011ce73004739d4011ce670047397c011ce4b00473934011ce3d004738cc011c023049b385470d424b83de092e1258e6083df39540f7c1ef1cad08d61248235846a3a9a124ce990493000c74d4235848a08d611a8e96848b3a24122c1f31d1508d600d8235846a3a1a00dc24f0037092c00dce77003739e400dce670037398400dce550037006c72b4235846a09161278e7a846b091411ac2351cc909161248245848a394a124c24d0493092471d424d84a209361268e2684a34944128d24f1c25093e11a824f8496398a11ac245046b08d47284245849209161228e3884930934124c2491c490936927824da49a3842125c2350497091c7274235848a08d611a8e36848b0924122c2451c4509269268249a496383a123c235048f08f471a4235848a08d611a8e20848b492c122d2491c1908f611a823d8466387a11ad249046b491c7054233a48e08ce9228e08845b4804116cd0b23f5002e00590ac8457002c8554229801642a210fc00b214d087600590a48433428c005cd0321410026004800b9b3e002a10bc009042f367400540078012001e6cd800a800b0014003cd97000d085600282159b2a001a109c0050427364c00341fd801207f66af800a80070014001cd41000d000600080039a7a000a0fdc00103f734ec00141f9800207e669c800283e700040f9cd37000507be00081ef9a66000a0f6c00103db34ac00141e99a1a07a66828d1c83cf342c0f3cd031a35079668281e59a1a34620f1cd0303c7342c68b41dd9752002a0eccba30015075e5cf800a83ab2e7400541d39736002a0e8cb6d0015073e5b5800a839b2d9c00541cb96c6002a0e4cb5d0015071e5ad800a83832d5400541bf801606fe5a88008836b002c0dacb4d001106c600581b1969600220d7c00b035f2d2400441ad801606b65a3800883572b4c00341a9959e001a0d3cacd000d0696565800683472b2400341a1958a001a0cfcac3000d066654f8006832f2a7400341939536001a0c6ca99000d06265488006830f2a3400341839516001a0bfca89000d05ee543800682f32a0c0034177800e05de53f800482eb001c0baca7d000905ce003817394f600120b8c00702e329e4002416b800e05ae53b800482bf297c001415b94ba000a0acca5b0005055e4668002829f231c0014141918a000a099c8c3000504ae405800a824b201c00541238fbe000a090c7db0005047e3ec8002823b1f54001411b8e5e001a08bc72d000d044e395800682231ca4003410f8e4e001a086c725000d042e3908002820f1c7400141018e32000a07fc717000503f600180fd8e2a000207dc6ed000503e6374800281ef1b9c00140f58dca000a079c6e3000503b635d800281cf1adc00140e58d6a000a071c6b10005037e357800281b7140400440d989fa002206bc4fb0011033627c8008818f13dc00440c589ea0022061c4cb001103062638008817f131400440bd8986002205dc4c1001102e625f8008816f12f400440b589760022059c4b5001102be2598008815b12bc00440ab895a0022054c4ab0011029e00480a7894e002a052c009014b129400540a38012028e251800a81430024050c49f0015027e21c8004812b10bc002408f88560012045c3f9000902261f98004810f0fbc002408387d60012040c3e1000901fe002807f87b2001a03ec00500fb0f5c003407b800a01ee1e7800680f30ed40004077875a000203ac3ab000101ce1d4800080e3092c000406f848e0002033c1b1001101660d78008809b06b4004404983520022023c1a7001101160d280088087068c00440418342002201fc19f001100f60ba8000807705cc000403981820012018c0bf000900ae05c8004805302d4002402781520002012c07f0001008603e8000803f01e4000401b80ea000200cc0730001004e037800080230124000400f808e0002006c0430001) (q (ReplayFast.packedGroup 6 0x2f668780bd8c9202f632380bd864202f605e827c87830c141e0ccfd07830c141e0c30107830c341e0ccff078323e44a3437d86fa45e21dfc37d22f50eee1be917c876f462c1dbc46d23190ed68f183b58a664792054c579015315f4054c0a907510ece2ee861e876334041d8cd110763098c1d7c301067d0eb628986228757001c25c43a98a4e0ea628f81e6874f2ba41d3c4531a110e8610983a18b120fa21b5cd1106d719141b5c36b0743149c0f3439f8cd60e56288861e827b1ec409ec13d19fd0abe1578d00872719ac1c8cc0f0723305430d438f8bbe187a1c2c3851a0d0e363dc83878f7a07921c1cd0707070e0c1c3cd89070d0e2e1c18d06871310541c4c40903c5021e175808798b6021e0e5808796f207a2041cd110107020c043c0870c910df68b9837d800a45d2036c89f00d90dd627184b8818b03141bac0d9047d031e063837581b608fa1b5c64506d7035c324436998c2343a1b2caf903c90d7e47a835f97d220121aec88b03d1096e47c825b99fe096e180825a86af033c1abc74906af1d0c1aac16306a3024467943498b12186a19ec007067b2edc19e4343860234421a0c05d06831b44679433d93fe2d7a19dc26b19f10ce6066833981b2160219ac191066b1fbc67b4331821a0792197c19303c90cb647d832d8256252217cc2f90657212c0f443298a260ca612e8578864330bc190ccfd064316b4688431b88aa0c6e228831b96720c665338d08862f13a418bc4eb062f33e418ac6d710f107160e28236862717846884311847e0c3e102830f841a079a183c0cf12410c0e67a83038ebe0c0e39d879c85ff192c688406d914a01b6104806d83d201b610b81e680bf33d402fc05f00db01b417fccf305fb1d243cb42fb8c92344217cccfd05f320fc17cc8fb12910bb614d8cfc85d7343c175cc6105d737f462f42df8552340216bd24124a50006000913485ab000489942d3800244c2167c001225d04160828fe2859b04147f042cb820a3f7a164c1051fb90b1e0828fda858704147ec400f801e3dba081c1031eb50b060818f58857f040c7ab42bd82063d5215dc1031ea507e60fc8f32857307e479842b783f23cba15ac1f91e590ace0fc8f2a8037006c79042b180363c7a06ac0d51e050aae06a8f00829b053476542a5829a3b22068c0d11d5d0a860688eac8493092474f429784923a72122c2451d1d0a561228e8c828f051c73f409d813a39b2149c09d1cd507be0f78e5a852307bc72c424d849a38ba147c24d1c5908ce1198e1c851b08cc70d428ba48a381a144cd0d18710a1e6868c18850b341450a42819a0a280a13fcd0b0bd909f668585b284f7342c2c742779a060e5213acd03072509c6681835684df342c140417f82fe09be56c81e484db2ce4136cb3b04db05fc136cdf903c9099e6798267805a099e68f802e84bf1b2412fc6d9006f00dc679425b99fe096e2ef825b840a096e13e82dc84af0f0c12bc51304af098c2bc424b8602092e4c58cfe848f2104123c85103d108f612c8236800344a4000c001225504167ea810583f63f5a00dc0d500373c1c00dc01b020903be077823d81e208f667e823d83c608f63b9823d8426079206ac14d01ab035411e401b81aa006e00d8ed2829b03440a6c14d1d6103560a680d5848e3ad2068cea901a33aac067c0cf01a333dc068c74701a31d4c068ccf501a3034467940cf81aa033e067824b99e6092e3a68cf4847b3b3c11ecee7047b3ba411ec0231d9105360a6823d84923a820a6c14d047b0914748414d828e053611e8e80828f02740a3c14d1cdd0276733809d9cd2026604e809999ee0266383809999e60262007c103001f003c7ae41039e9e040e0fe8f50801f003c081c01b0207091c081cf4b02073cdc081cf3902070954081c14702073bac081ced102073b4c081cebf02073b04081ceb302073aa4081ceab0207040c125c77d19e9051e0fc8147801e051e0a68147847a051e1228147848e051e12481479e96051e12a81479e9a051e799814784a2051e78f81479e0a051e12581479cde051e7408147828e095e74882579d423ad212acf3904ab3cdc12aced904ab354476d42519e72094679b82519e1a09466ad8f0e828f05340a3c23d028f09140a3c249028f3ce40a3cf37028f3c140a3cf07028f3bcc0a3cef5028f3b9c0a3cecf028f092c0a3ce6f028f3a040a3ce91028f3a840a3ceb1028f3aa40a3ceab028f051c128c7c319ed092e77a824b9de6092e79c824b9e6e092e733824b9cd2092e0a4824b8f8a33da007c1f9001f003c79a41f99e4e07e60fc8f28801f003c125c2470497006c125cf2304973c94125cf0d04973c3c125c24b04a33acc128ced304a30414128cf05049f3bcc127cd571de904160828eea84973c3c125cf0d04973aa4125cd471d55006e123801b80363ae2123c247049709247514247848e092e1228e92848f08f4123c24b1d05003e0a6800e847b053411ec2471ce105360a6823d83de39720a6c23d029b09340a6c233029b391c0a6ce49029b38f40a6ce3f029b38bc0a6ce1b029b38540a6cd251c2d003e007814d848e0536125814d80360536124814d848a0536785814d820a0536775814d9e12053677a814d9de60536738814d9d060536749814d9d46053675c814d9da60536759814d9d6a0536754814d9d560536750814d9d22) (ReplayFast.packedGroup 6 0x12448e644bd891a475a25dc2651fe512e624f908488e711cc914401b80363db222fc45f241511862309214801f003c7c3431599f20c564b4831486431674190c3211a1d12de2ef84b78a2612de3298622896b343c25acabb096b257463044b3813612ce28e8236838b20a40e2c821038b33cc0e2c091038912c641c84b1903e07a2257c185095f2adc67a44ad905a12b641484ad86a20f5a255c6d309571b0c68a44a9970a12a65c68578894f04ac0f444a5931a129667f84a58bbe344211cc8290473208411cc82d047333cc11cc0910471128e1958882856308ec158c2370563070c036428d91f62482126cd11049b177c67f423581b6079a019c1b7006708e4019c059006508ce3538cf283df0aa46874191832207be3fa8cf6827333d409cc79b02731e6409cc0cf02730cd409ccdbd07d10426537810994d60f72081c13903c5027619589488047008c771400f801e006e081801b8466006e0a6801b81a2006e124801b848a006e0a3801b813a006e0f7801b83f2006e721801b9c7e006e084801b99f2006e00d823599e608d60308e3c803708cc00dc14d0037034400dc2490037091400dc1470037027400dc1ef003707e400dce43003738fc00dc01b046b33d411ac6cd1c7904261198109829a04260688109849204261228109828e042604e810983de04260fc81099c86042671f81099c7a042600d81098db233d200dc2330037053400dc0d10037092400dc2450037051c00dc09d003707bc00dc1f90037390c00dce3d0037006c084cf4702133cdc084c2a50213042475f4233846608d606a8235803608d67a3823584aa3b8a119c01b04673d24119c2b904673d1c119c2511e35008e1198023804608d61528ee4846708d4119c1f90467390c119c1ef04670274119c14704670914119c24904670344119c0231d8907e612681f9846607e614581f99c0a07e670181f9851a07e670a81f99a42385a00dc1f90037006c158c2ab05633bd4158cef305630ac4251cf0d0947355c78742659fca09961328fe689431284251ccf5094725c482044a1855e410217bc2f720d1127e688849fa0f2127e0b190768937453c24dc21322a1126624c849b99ee126e8bf849b88aa460224cd18109330e9c8bf4497a362125e00391b28923471c248c43b238912368e7848d80124742239d22508e70c4c91144619a221186230847388e6343a245c1e709170ea4245c4d50af5121e1d482fe81cf03ec073c0e71a29116e04d845a88cf0fbc233448390b23452240c32105f511fe857847f93ee42c223ec94719f911ee3678cf288f31b2c3cd44679916186a19fc33f1a011096212846688ef00140f2427991fe09e613c8cfc88e74834239c59d241d11c6679846d836e11b60e183a888cf144c20d4465a46a48e2230d20d08c30c84907445fa406117e1f7920485bb0b7467f445d8f3633d222dc51d0475114e28c81e6889b33f4226cc45089b1e144a3444584c61116289823e88873afc221c7691d8102d62be80b5816a15e221fcf71087f21347b9443d9092345220dc41b047d10ee275843b89de10ee687843b9716341a21ccd090873294421ccded149d10de3518cf2886b33e421acb851a1d10ce0f7809c86db42bc1b6ca0121610d868638361a1920d861b0836d86da344a172c2e51a01109e21384228863112c218c5130c3d10be3af842f8ece0792214c429084510b611c842d9ae20902215c0990857026c211426584ca3402214c42719e509a613484298a2608ea213cd09084f36d452b4425914a10961078cfe88472944684441f8f3233d206bc57d01af15e406bc0d7083f02d40f3441d94e22ce220dcd290475105e5c68417970a160220ac45b082b118c0f144138122104e0db8236862f33e418bc6d7062f2e2443c413589ce04d618b8d06825f04bc09ac13503c510466878411957610461908c60881f28ac207ca351a29017e3cb805f80be103e36d8d06861b2b64186caf11679058e1868d00827b026c0b1413b827604f609e81e283132cf40c4c18916710b6e67f82db85ce0b6a0b3ccf702cf05940b3cd4302cd07ae0f581e6881b33d4206c6d7081b2b043cb440b8122102e225816286eb161c1bac34d06e90e961d28d08880b318c687416d82da33da201c7a119e910066798401805210060188401806e100612f840180ba33d21fecc5b1a1d0fee47c83fb91fe0fe616d8cfe847b06e411e43f7837208da1fac45507eb112c1fac45107eb2ce41f9ca6b1a110fc617983f18896186a1f7c58b07df305468743ed83720e8e04883d6868b0d141d140cd846e033612080cd808e033606681e687d7343c1f5cb8318b50fa60b18cf687cf145c11b43e599fa0f9647c83e5937e25221bfc37f1a0d0cae41f832a87c729c41f1ca730af10f8631183e19b2218821efcdfd07bf2e241efcb8d07bf341c1efc51707bf098c1efc67507bf0ef42bc41bd837a0f7e4168cf887bb098c1eec51307bb19ac2bc41f5836607d60fa83db8752160217cccfd05f30be44a443d99a1e0f6660783d999a6316a1ebc2f107af098c1ebc513046d0f5668383d593ea0f5636783d597120f565338a2084e33424138cd0704e327dc13843cb879645821aec35d23810f4e1e5916287a30f2c8b243cf86ba470a1e5d15b079708548ae435da3760d7610b91bc84fb22441ae40bd9a22))) (q (ReplayFast.packedGroup 6 0xe6a1e6c323079912161918594828712140a144f38a8213ca1ccc541073108862a0822086b715041ad43598b720d622d8c5f10bdd11662f88458850717c414140d598f230ea011c02301a916be0118efc854b0a942d743cb87963be2068c0d11df116be0688efe829b03440a6447388e648ba116d1ef045914b68f6822c89ff47b427f435d86ba478227ec4fd23c10b96172852c8b5b0b948cc44fb89f64662000d111000113e688884f88b57443c27c45a9a1be43da2d3d0dd21ed169686f90f889cb1394862400b8016430a264c4e521850b2626482c889b3132426c44c7898e13622d1d00d204514de80590228937402c81241059f7204121e8cfb90935003e0078fa08573003c7cf42ab85560ae206ac0d507a114d615583d087970f2c76f40d181a23b7a145ce15051514ce70b828a86fb38541be45019c2e0df217bc2f723bd0b3616685008a5b0b348cd4525859a4652165c2cb23211406165919681a30344762402381a2008a1e5c0d1079511ce90f8472845b47e411644ffa3ee08b21aed1a906b913f68d3835c85cb451417244fba2860b92000d127000113e6892800085ab448c16a44f7a2420b52169d11f05a513d688e82d2859f446c16744efa2320b3a275c4eb219d051e0a390b689d7051c859400ba13e002a272d09d001508ae84d822a89b742641154229a12a08a210fd091043d087626d821c8433423410e4147828e086226dc147211d0b2683382c889b3419416442c7a0c20b1a161d05f0585133682e82c28577416c15d44cba0b20aea159c4cb05650a8682a82b2828f051c15044cb828e415a264d03f09d5131e81e84ea898b40ec27744c3a07213ba260d03709e912fe81a84f4897b40cc29644bba06214b2250c4bb09410a5e81684a0828f051c14b44bba05e051e0a39010897340540a3c1471ff1127e0a38ffc820b3f44082449b9fa6041214acfcf052912667e6829485273f2c14944979f920a4a148cfc7052112467e28290851f124414742659f820a3a0a3c14704c912467e18147828e3e9a246cfab028f051c7c644619f22051e0a38f7488bf3de40a3c1471ec510ce0a38f6685833d1416043d39e860b0215fcf41057d0af61e982bc84933cf415e4147828e09221e9c1471e7d0ae678e82b887a33c6c15c42b79e320ada1e7cf17056d0ad61e782b4848b3c4c15a4147848a051a1e7cf15048b091477b414d848a3bea011c14d00450a961528022848b3b74122c2451d850f2e1228ec683f307e421943bf8a6e10ca16bd23d05ad0eee91f82d68517380c145437d9c0a0a2a116c461045b08b422f435d86ba12f217bc2f709190d761ae84be85ef0bdc248435d86fa0f3a17bc2f706b90df68d784c085ef46b424b42e585ca130a166c2cd09890b2e165849885cb0b941dd42cd859a0efa165c2cb06f90b961729170859b0b348b742cb859645b2172c2e507a10b3616683d285970b2c1e542e5a29a131a166d14b09910b2e8a4849a8433422c10c42c989b212e2163c4db09950b0e27284cc8577140427e42b385ee127a150c4fb0543414c27f4297a0561492082c10509750a5616684f685270b2c27c4291859214ca147c2c70a690996132828f9f7e0b0a124cf3b0575051e78882b281a3051c0684245848a0a820a3c147049109161478296828f051c122428f852a0a3e73e828f85260a3e720829085170a3c145c28b1c310abe55c8d0685470b94151ccff0547264c151ccf705470bcc68041f5855e07d667a81f592be07d667e81f592f607d668781f592f207d61518cf883e307c40fa444d9b8e113202fc05f19e9021e0438d0e84b70bc412d431b88960c6a256c82109590dd600383748763338c1d845a1819e1d5a278c43b09e1095e04c871083db19bc12b40e7829e039a025c1ed00950b6616c8cfe85330a6467e459d8c8a34420fdc1fb119d166e4c18cfe87030e04683402f805e33ca100c20119f1163e4a18cfc8b1b3174687458b98ca343a2c4c94b19f9160e4a48cfc8aef29546844575800a2b5a2b9c009175507f60fe88168ae3000c39a40ef81c203ba1ffc21507fd15be3238d108adb1934688456b94a634222b3ca571a1115965138d068513001c5af41f386420a22058c1f30161158e4408cf88ac31764687455d98be343a2adc88319f1156643c8cf88aaf21f467c45558fa233da2a9c6ab19e5049e0938cf48a9f1e5c67a454b8f3e33d22a4c87f19f105a60b48cf682cb059467b45478f3a33d201ac03519e500b60168cf28a8b07cc39145439446341a29fca211a0d073e0ec81ce80db0844036453d84c614f628782368a7708ec29dc2370a77083429dc2050a7702b40f3406980d214ee3668cf4894f2934684421384262a3a0e7c1cf094d14e667c8539929e14e6195888086430c8468844cf842e133a0fcc1f91c8914de0fc8e4284cb09947f4453584ca3faa299c2651fd9128625090448a5b128482345258942410a17bc2f720d9140617b906e89ff0bdc835449f893e41f227ec49f20fd13ee24f907a8937126c8aa44998932461224bc497236d124624891ca891b12348ea44f984ca3fba27bc2651fe113d6250904889df128482544eb89424132272c2f720e1136e17b907289b30bdc83a44cd893e4202265c49f2105132624d9156898f126c8ac44c58932461a261c4992311130624b91b8897f) (q (ReplayFast.packedGroup 6 0x186c32cc6230cb3114432cc6330cb3342432cc3d50cab15f432acd890b01190e32185788c9f3bd4327c7b91de5136668384d994ce1362326d1390c9b29bc89b464b88a23422324c1631a21191e1958647920a160a322c6cf0a7d12a621d84a8827b114409e44a9895219161478643897a2ce2320c18d07811426284820d841a08ea307ccf90c1f183c2b14615816a18562be861589ba036217cc61505f100ce67980328a2f0ef428bc5170af1037606e81e28c7f44e431fca73226d14a61f285288c77432431dcd87218d18e6857863986a642c2300c4cb0c0118de77a86378f623bca23acfa508eb01b47d1446fa31611be8c6846f88ea11be23781e28c5f43f4317cd8d21f51896857862593f242c21c0c3810c4b36141c5426f84f209ba251c4a319f1185e5b9861796f607a2123cf73048f091c7b84367a1920d9e1b390c68c2b253c67e461199f218464a786118a721846195860f9b76156a251c94f094503be3b780ee8a9333e42a4c5490c1f374c2ac40d981b2079a306ccf90c1b156c306c5590c1b2dec195435f8ab60d7e6ea8556821703840f1406582160196479806586be1ffa029c06500a5182e0d2860b95e2182e87e860ba31616fa304cebf0c131dbc7604601843e42e22d6c2a10b5b43c42d6d10d0b5b13dc2d6c48d0b5b43b42d6d1090b59044e08781138226166a2ffc21503c917f609d83f888ef1dcc23bc47703c517ee42d85fa8027008c009c3d300273dac009c5bb00270f3c009c2bf00273da4009cf8100273e5c009cfb10027125c009d0030027406c009c4bf00271334009c229002742ec009d0d50027435c009c361002742e4009c0130bfb087c2fec28b0bfb132c2fec3cb0bfb12ec2fec21d0bfb405c2fec2450bfb3ffc2fecf930bfb3eb4248429983520a622fdc85503d117e653385f9956a2ce2294c30119fd148629485218a42079a2fbc7b30bef1eac0f2405380a6344a2f8c5f11a010d5639f83548beb145c68445efa20e17ba1a3d0af068f0d1c858420f9f4a083e1078fa28be7353c19f45f184c617c632f833e887b210c21e45ef89ea17be8d185efa27e14921abc3570bdf1d0c67b45ed99fa17b621785ed83ca17b648385888bd722942f5c89f03d1179e55d83f48b5f34242d7c3bd0b5d179660985e595be17964fe82128bc709742f1c4ed0b09046608c85e38db2153a136c19304d917862768d06865319a4194c4ed06530f0c19445d994d613aa2e9c7430ba71d242e9c35119ed174671e85d180c238fa2e6cff50b9b09e47fb4553a1fa154e87d85538aa617365168d1481cb33cc072c6bf01cb100c072c0e50465076e7b981db83b63dc22e5c74919e516c63a485b18d96153a262c3ef09890a3e5c4828f851e12a22d7cd090b5f025c19745a39a1e168e60885a396fe0ff22a2c7010a8b29b42a241379dea04de09b8ef28aa743f42a9ca3921f50d1659f83459be62cea197c3451a1107ae01f81ea8533045c197427f853209fa119ccf3046708cc2a9cdb50aa514d62178535985a11f226ccd0709b31b2c26cc9f50a7d1316646861a89833044260cb7d098327cc144446189a2118626e81e6886f33e421bcb87062910ce5d681e8856b026415ac09b056b024415a41cb87fa072e0e58368856b10dc15ac9f51a110a3e1e18d0683f32dc40f4414d856a05360fc814d879e053615f814d9ed205360a6828f848a0a3e7c9828f85660a3e248828f8a6a0a3e1e9828f9ed60a3e7bf828f9f320a3e00d828f85720a3e7c2828f9f360a3e082828f9f6a0a3e24c828f8b460a3e219828f9f620a3e24b828fa0120a3e802828f851e118680f8461a036118680b846189b2118626284618982118623085af899216be16385af899a16be26585af8b4e16ba19ecc11067b2de419e45af89b616be11485af843e16be85f85afa17616be85c85afa1b216be86a85afa1a216be87985afa1de16be87585af89f216be88685afa21216ba18fc34d07550a662d8831e807300e414cc02b0531171687e85c5946643ea2dfd0db0b7f435c2dfc5ab0b7d170e04885c38136170e68485c399e6170e5d684b08b7f43cc2dfd0ef0b7f442c2dfd1070b5f13dc2d6c4f50b5b45042d6d13f0b5b16b42d7c5250b5f468c27e40d3808e034e0f380d389aa034e060858080d3177c688406180c201a60348cf281930324069c0d303c5074e2bb81d383a6129a275cb3b09d706341364421884213ae55e8d0e897b0f8c1e3c3c71a0d12e667a84b992b212e636b841e8943439c882449fa1ce43fa246d0b521990a8685a90d284330a8410c4461a02612f214bd013052d09961328ffa851f0a3c800445f9f1e3ea215ec2bd1f5d0ace7c78fae84933d947bb42459eca3df210ec2450491051e2758147828e087610e82b38566117e250845f897210ce24f828f851e0efe24682bd88c20ad622f82b5829a10ca0f8c1bb03e1053615e814d829a0ad20fcc1f90b5d03461df80d0854b0efc1524023877e008a2ddc3bf0b5d13ae1df84ea828f0efc0a3421d877e0872159c3bf056512861df84a089730efc25c449f877e127a147c3bf051d12361df848c88c30efc230445f877e117a219c3bf08650af61df82bc856b0efc15a43cb877e0f2a0a6c3bf029916e64e98cf08b6f2c1450545b397d2285a2cacbe90e25150661e875a873731ec3ac43238646) (ReplayFast.packedGroup 6 0x197c051c2d701471194051c51301470ed4051c263014748ac051ccdb014747c4051d08901472cdc051c19101472c64051d19d01473cdc051c3b1014717c4051d18d01470f4c051ccff0147413c051c305014718cc051c65901473dac051ccfd0147409c051c61f01470fbc051c5cf014710fc051c8f901471104051c15d01470584051c1510147485c051cf7f01473fdc051c92101473c3c051cef3014711cc051cf97014714dc051c749014716ec051c4ff01473edc051c4c7014733d4051cedb01470f3c051c49901471324051c05301470afc051d00701473da4051d01f01473dec051c4c301473e4c051c2c701473ecc051c4db0147125c051d0bf0147400c051d0d90147406c051c5a5014712fc051c4cd014708a4051d0bb01474354051d0f5014713e4051c01d01470ea4051c05901470824051c28b01473e94051c3cb01473eb4051c21d01471244051c24901473ffc051c45f0147405c051c265014712ec051c2970147132c051c2190147087c051d0b90b590076035801d801e0076011801d8ba20076312801d8cca0076889801d99e60076684801d86da0076827801d860a0076813801d99fe007667e801d91f200767fb801d9f120076006801d9f36007679b801d87a600767b5801d99f2007621f801d9efe00767cb801d9f6e007624c801da00e007680f801d89860076163801d89b6007685f801d820a007629b801d898e0076264801da1b200762d2801d8b7600761e7801d857e00767b4801d9ef600767c9801d9f66007624b801da006007680d801d897e0076266801d8452007685d801da1aa007687a801d89f20076003801d8146007600e80eb8aba03ae61580eb8bd603ae7d280eb843603ae7d680eb844603ae24880eb864603ae7ff80eb84ee03ae80b80eba1f603ae25d80eba21603ae26580eb89ee03ae10f80eba28203ae85c80eb89f603ae86880eb89fa03ae87885ee803b189400ec06b003b199400ec5d1003b3b6c00eccf5003b33e400ec305003b33f400ec43f003b3cdc00ecf89003b2e2400ecb75003b312400ed0e3003b17ac00ec3c1003b3e9400ec0eb003b3afc00ec127003b053400ec389003b0df400ec01d051519d668086759bee19d633a867b99ea19ee17e867b866a19da338cd010ce333e4338ccd30ce33444338c5af0ce314bc338c5310ce30bc4338c17d0ce3144c338c65f0ce3098c338cdf70ce30244338c2370ce3090c338c6710cf719d433dc6770cf7062c33dc1910cf70bf433dc67b041733fc105c2050417177c105c20b0cfb0ea433ec61f0cfb344c33ec0af0cfb054c133467b9a0219ee131867b8a2619ee178867b812219ee4c4823683272d040c9c4230327064c33dc1a503c919e60c98679824619e60f2867995d6345233bcd010cef0bc433bc3b10cef262467f46759a0219d61788675830a19d61d88675931233fa338ccd30ce3144c338cd010ce30bc4338c2630ce30244338c2370ce33444338c4b70ce3262467f431f89be0c7a17eccf505fb1b2417e45f588aa17d612a85f5897217d614c8b408b5f33e42d7c5130b5f34042d7c2f10b5f34442d7c65f0b5f098c2d7cdf70b5f336c2d7c6550b5f105c2d7c5af0beb33d42fac1850beb0ec42faccff0beb07d42fac4ad0beb17d4338ccf30ce30244338c989046d17d668385f599f217d61ea85f58d9e17d668485f58ab217d645984b28b5f34042d7c2630b5f34442d7c65f0b5f336c2d7c5130b5f19542d7cd070b5f33e42d7c4170b5f0bc42d7cdf70b5f17d42d7ccf30b5f13642d7cd090b5f16bc25945f59a0217d613185f59a2217d632f85f599b617d628985f58caa17d668385f59a0217d613185f58a2617d617885f5812217d611b85af99f216be4bb85af916616be45d8316893f0fbc24fc3210ab906ee4fb853e82fb05f40ddc30b0be106ce0d981bb8376079a18cc513063319ac18cc2f10633097418cc61b0633188c18cc4b7063318cc18cccff06330cfc18cc1f10633055418cc989046d084e68882138a26084e335821384ba084e66d821387c6084e178821399ea084e560821399ee084e18c82138a9e084e2a382138d96084e679821383e2084e109849f87de127e25b849f931633fa109ccf70427267c109c3d704270264109c09704273424109cae304271554109cb4104270a64109c9f104250c663a18cf4857318bc24f42ab86260aae642861e84ab114418c42518bea16ba006c01b001b3e14006c5d1001b3dac006c24f001b3afc006cf83001b00347b8424f849e09460358251804609461e9825184aa0a92127c023049f0b04127c3d3049f09441e7400f8036003e15c800f9f16003e7c4800f801e093e7b8824f9aca3dca011c06b0047008c127cf0f049f3c34127c24f055518be889862f8c5e4452332d1670ccb1994338cd070ce310848b44665a2ce199655c91688c4b476c312c51523b1006e00d85d19ebe17460de8f6080d738fc035c06b0ba3341c2e8c5d10c4b33e4312c6dd1c7901ae71f806b8c4a01ae67a806b80d638f2312ce3f0c4b38f4312c5d10c4b1b6467c400f9f06003a155c5bb05550d1e1a386258c4a341a331c6d70a9d11d6107847588ea33fa1dec3130c450cbe1de832f865e3422330d0af0cc30d3c858432f81260cba243c4510c3503662438d10816b02d406cc0d90af91976779814c8cb3)))) (q (q (ReplayFast.packedGroup 6 0x176220805d889e0176010805d88fe01768ce805da17e01762d4805d8012017629f805d8f2a017602e80738daa01ce76d8073854a01ce1e78073857e01ce7b480739ef601ce7c980739f6601ce24b8073a00601ce80d8073897e01ce2668073845201ce85d8073a1b601ce879807389f201ce03980ab8c46029613d80a58b2202962c980a5844202961ad80a589e602960a180a584e2029627880a5806a029605280ab806202ae10d80ab92fa04fa039c62500e71994039d11300e73424039ccff00e74384039c5db00e718d4039c1e700e7462c039c0b900e7431c039d0d500e743bc039d10d00e713dc039d14100e713ec039c4fd00e7468c039c52500e744fc039c4f500e7441c039d0fb00e7154c039c07301571ed4055c27701570e5c055c32301570d64055c145015709c4055c13f015700c401a40098042002667f800991f200264f8800993e60026195800980da002600480ab843602ae11180ab890a02ae13d80ab877a02ae2cd80ab82260e1a03ac03900eb340403ac26300eb344403ac65f00eb336c03accd300eb144c03ac65500eb341c03accf900eb105c03ac58100eb001403ac1f500eb003403ac1bd00eb0bc403acdf700eb0f5403ac6cf00eb196403acd0900eb155c03ac3ef00eb172403ac09b00eb114403ac01f00eb157403ac13900eb24b403ac18500eb248403ac0cf00eb370409e40399a0200e613180399a2200e632f803999b600e666980398a2600e632a80399a0e00e62be803994e600e667c8039882e00e62c08039800a00e60fa8039801a00e60de803985e200e66fb8039867e00e62ea8039831e00e60c88039830a00e6206803999ea00e625c80398dae00e618b8039803e00e629f80398aae00e61f78039830e00e60e48039925600e649b80398c3600e62438039877a00e625b8039865600e62fa80399a1200e62cd803987aa00e64598039884a33ca012c1bd004b33e4012c1f5004b144c012cd01004b0bc4012cd11004b197c012c263004b37dc012ccdb004b0c14012c33f004b0a74012c191004b33d4012c2fd004b33cc012c1c3004b06dc012c3a9004b1954012c417004b341c012c6d7004b12e4012c93d0aad001667c800583ea00160068005837a001668080059a220016669800585e200160be80058a26001632f800584c600166fb800599b6001667e8005860a001619f8005853a00160c780058322001667a800585fa00166798005812200160e18005836e00161d480058b02001632a80058afa001620b80059a0e001653980058dae001620680058a86001620f80058a7e00162ab8005819e00163a180058e9e001639d8005832e00160f28005800a0096055802580ea009657880259682009622a802582fe00960d080258346009630f802582ca009668480258bbe00962ed80258c5600961a9802583d6009601c8025874a009601280b184ea02c609f80b186460512055cd1101571674055c56f015702dc051c5db03cd007e2ab801f9276157200ecd01003b344400ec2f1003b05f400ec531003b14bc00eccf3003b024400ec513003b098c00ec243003b197c00ec633003b0cfc00ec18b003b015c00ec18f003b177c00ecdf7003b336c00ec605003b114400ecd09003b007c00ec01d006d007e684801f8a5e007e298801f8a3e007e289801f80b2007e00f80a38752028e10d80a3863e028e05580a38446028e1ee80a38212028e1e683c880af00bc02bc26700af007c689401d84be0076691801d9a0e00765c4801d94ce06ea009c3c50027015c058400d801e0036011800d80d600362e8800d8cca0036312800d9a2200362d7800d8a5e0036298800d8a3e00367c4800d99f20036680800d99a60036178800d82fa003632f800d85ae0036232800d8a2600361da800d84c60036915800d99b600368f8800da11200366fb800da01e0036256800d8ce20036679800d8cea00367de800d87ae0036222800d89660036042800d811a0036684800da2260036689800d8c9a00361ea800d86da0036006801386c2004e7cd8013820a004e05180139e72004e17e801387a6004e0c2801380a6004e7b580138762004e2f8801399fe004e8278013853a004e15680138c66004e31e80138cb2004e67e8013a04e004e90b80138c3e004e2188013a316004e1f78013887e004e47c801388e6004e04080138882004e0ae801382c2004e0a88013a33a004e7bf80139fee004e490801389fe004e78780139de6004e7cb80138a6e004e3a48013803a004e2dd80139f6e004e26380139db6004e1d4801384f6004e1e780138932004e264801380b2004e10480138b22004e15f8013a00e004e14580139f4a004e1cc80139ed2004e80f80138796004e00980eb84ee03ae7bd80eb898603ae10e80eba1f603ae7c980eb858e03ae12480eb9f5a03ae26d80eb88be03ae24880eba17e03ae13280eb9ffe03ae86c80eb852e03ae80b80eb8b4a03ae87a80eb843203ae25d80eb8b5603ae30085ac8147003c051c023014701ac051c5d101471994051c625014733e4051ccf3014719d4051cfbd01473e24051cd0101473444051ccd301470bc4051c17d014714c4051c08d014714bc051c0850147344c051c00d01473e6c051c105014737dc051cd0901470f54051c36101470db4051c64d0147444c051c4ad0147403c051c51f0147) (q (ReplayFast.packedGroup 6 0x98c012c551004b1384012c48b004b13b4012cd07004b0614012ccf5004b2574012c513004b0bc4012c263004b16c4012ccf3004b0244012c3ed004b090c012c205004b262467f401f9a02007e0c2801f99ea007e4ae801f8a26007e178801f9a22007e32f801f84c6007e2c0801f8caa007e21d801f89d2007e683801f864e007e2d8801f99e6007e1f6801f803a007e2ef801f931233fa00ec623003b127c17f400d85363402004cd0100130014004ccd300130024006ccf3001b0fb4006c677001b062c006c513001b06e4006c2f1001b098c006c091001b090c006cd11001b05f4006c65f001b336c006c1ff001b0f74006c581001b01dc006c531001b003400ec98904150036680800d800a0036669800d80120036679800d87da003633b800d830a003667a800d8a2600360dc800d85e20036131800d81220036121800d9ade0036688800d8cbe003630d800d8c4600360a9801c80133404004ccd3001312b4004c1f500130014004c51300130bc4004cd110013197c004c263001337dc004ccdb0013007c004c3b1001317c4004ccff00130a9c004c29b00131964004ccf5001333f4004c3ef00131d24004c8f91241001666980058a260016680800585e2001668880058cbe001613180059bee001666d800599f200160fa8005801a0016004800588da00166798005800a00961d480258166009632c8025867e007e0c8801f830a0bf2002cd11000b33e4002c1f5000b0034002c009000b11b4002ccf3000b14bc002c531000b001400fc1bd003f340400fccd3003f0bc400fc17d003f144c00fc65f003f098c00fcdf7003f336c00fc041003f00fc00fc045003f19d400fc25b003f08ec00fc085003f026c00fc08d003f342400fcd13003f0f5400fc01f004b2484012c0cf004b1d24012ccf5004b0614012c053004b17c4012c633004b187c012c025007303a401cc4410073113c06e4025824e0096025802586e600961bb8578803f0fbc00fc391003f196400fc155067d002600d8009801e002601180098ba2002631280098cca002667c800983ea00260068009800a00260128009a04e00267c48009887e00267c180099f3600260de80099a020026688800999a60026178800982fa002632f800985ae002623280098a2600261da800984c60026915800999b600268f88009a11200266fb80098b02002632a80098afa002620b8009815a00266838009a1c2002653980098c7e002601c80098c92002618080098612002667f8009a09e002603a800999e600260db8009a01e002647c80099fee0026004801f80ba007e90b801f88e6007e27f801f803e01961f7806598820196609806587220196608806587e2019624380658c4601961de80658b06019622a806588ea01961958065a33a01966848065a22601962ed80658c6a01967da806588fe01960f38065a31601961e880659312019605c80658a6e01967de8065884a01968638065898e019624c80658b3601962648065a00e019614c80658b4e019680f80659682019626180658322019616380659e6e019626d806587a6019685f80659ed6019686c80659efe019687980659f2e019627c80659f62019624b8065a006019680d8065897e019626680658452019685d8065a1aa01968778065a21a019627b8065a282019627d806589fa01968d180658a4a019689f806589ea01968838021a1fa008651b90fa803f33fc00fc8f9003f33cc00fc091003f341c00fccf9003f340400fc2f1003f007c010c55d00432624010c92100431dfc010c0df00431b74010c6d5004330b4010cc2b004324ec010c41b0043033c010cdc1004333d4010c56300430614010c16d004304f4010c3e900430254010c02100cb3424032c44b00cb1154032c44f00cb0294032c10d00cb33cc032cd0100cb0bc4032c41b00cb341c032c62300cb0ef4032c5db00cb079c032c0b900cb01cc032cb4100cb0474032c7ff00cb0194051c80501472004051c0fd014716cc051c39b01470a14051c5a1014727c42b2407399ea01ce67f80739a0e01ce091807380e6028e2cd80a38532028e0d480a393e2028e07780a38aca028e3bb80a382b6028e3bd80a38b660a12039cd0700e701b4039c8a300e7226c039c9f300e73454039c15b0ac901762e4805d89a20176051862280133444004cd0100130c04004ccff001323e4004ccf300130244004c30900131924004cd070013409c004ccf9001307d4004c2d700131194004ccd300130bc4004d22b0013336c004d1f100134224004cdf700133b04004c3c100131624004cc4b00133104004cc2d0013485c004c98900132484004c47300133ef4004c41b0013033c004cdc1001313fc004c05d001333d4004c4b900131b5c004c191001314fc004c139001304f4004c16d0013113c004c0091a110176007805d80360176035805d8ba20176180805da09e0176807805d99fe017647c805d9fee01767c4805d99f2017621f805d9f0601767cd805d820a017629b805d898e0176127805d9ed601767bf805d9f2e01767db805d89320176803805da03e0176261805d858e017626d805d89ca01766e0805d9e1e0176067805d90920176421805d99e60176048805d86120176324805da1c20176683805d85e201760c2805d9e6e017609e805d87d201760b6805d9a120176889805d8896) (ReplayFast.packedGroup 6 0x3401fc009007f00fc02eccff00bb177c02ec30100bb12dc02ec3b100bb07d402ec2a700bb0aa402ec1f100bb187c02ec19100bb33d402ec3a700bb020402ec49500bb1d0c02ec05f00bb267c02ec3d700bb111402ec31100bb026402ec02700bb081402ec4e100bb02bc02ec55500bb02a402ec21300bb0e7402ec04500bb0bec02ec05300bb02f402ec13b00bb16d402ec3f900bb0a0c02ec45900bb09bc02ec07f08ad014e041805381160e2a022ccf7008b0e9c022c03b008b023c022c19b008b115c022c459033900fe002803f931633da01cc09900731c3411b401f94ce007e2f081088013149c004c4d50b01001666980058a260016680800585e2001668880058cbe001613180059bee001666d8005800a002600f8009876200262f88009854e00260f8800999ea002601c80098136002604880099a1200266798009801200fe1f7803f989a00fe311803f89b200fe319865480133404004cd110013098c004c65f0013144c004c00500130034004ccfd00130bc4004c01f00130ec4004c5f1001307d4004ccdb001307c4004c2a7001333d4004c0390013026c004cd09001337dc004c091001333cc004c5d300131794004c08d00130214004c099001333fc004c8f900130c24004c2a90013002401fc17d007f248401fc03f008b10bc022cad9008b0114029c55d00a70f94029c43b00a70734029c3dd00a71604029c10900a712c4029c07700a728bc029cd1300a715dc029c1df00a727d4029c20100a7015468340458c4a011603580458cca01162e8804599a6011668080459a22011613180458cbe01162898045800a0116006804599fa01161788045803e01161d880458be201160fa804599b601160f88045854e011667a80458072011604d80459a1201166fb80458122011667980458ba601162f280458132011667f804591f201164908045807e0116217804595b201164c48045888a01167de80459072011612580459e1e01161b680458c9a01168898045811a01160428045a3e201161da8045a456011616b804588ca01161548045a42e0116239804589fe011622180459db201168078045861201163248045a09e011679b8045801201167c5804582fa011684480459892011661580459276011626c80458bd6011625880459ee6011627680458652011632a804586c201167d28045945e011663a8045821201168ce80458c7a01162bb80458b3601168c5804593ea011634a80458f7a0116871804586fa197201fcd11007f340401fcdf7007f0f0401fc45d007f151c01fcc2b007f1a7c01fcb31007f2c8c01fc1d3096100e667f803985e200e64c48236804b10bc012c1e5004b30b41e0401f800a007e006801f99fa007e680801f9a22007e669801f85e2007e0be801f8a26007e32f801f84c6007e6fb801f99b6007e0c7801f8316007e0c8801f830a007e67a801f92ba007e00f80258a3e00962938025836600960128039887600e6626803987ba00e625e8039864e00e601c803f807e011611b8045808a014e029805d8c3e01762ef805d931233fa029c51300a708dc029c52f00a714c4029c15300a7015c029c04f00a7262467f404f840a013e25b804f815e0ea2022c749008b20c4022c989008b2484022ccff008b09e4022c5df008b0b6c022c14b0c3d00fe67a803f92ba00fe04c803f813600fe048803f82aa00fe2e9803f9a1200fe679803f8c3e00fe2a3803f8a9e00fe2f2803f8bbe00fe217803f99fe00fe56c803f91f200fe5a0803f924200fe0d2803f8d3e15da01cc51300730bc401cc65f0073098c01cc4450073090c01cc1550073187c01cc5df0073262467f4025800a0096688802599b600966fb802599a60096006802599fa009668080258322009600f80258a4e009628f8025836600960c280258a26009617880258cbe00961318025804a00e61ee8039897a00e61548039807e00e612180399bee00e668880399a0200e632f803999a600e617880398a2600e60028039801a00e667e8039832200e60c2803999b600e60048039803e00e6012803984c600e61ee8039897a00e667a803992ba00e61548039807e00e629380398a3e00e60d980398a5e00e62988039831600e60be8039807201161d4804581a60116103804584020116689804580be011602785ca807f33d401fc95d007f026401fc09b007f024401fc155007f174c01fcd09007f33cc01fc391007f151c01fc54f007f179401fc55d007f24c401fc42f007f30ac01fc921007f2b6401fc4b1007f1a7c01fca2f0aed00e66808039800a00e666d80399bee00e666980399a2200e60c88039801a00e667e8039803e00e629380398a3e00e60d9803985e200e628980398cbe00e61318039846e00e601c803f8c3e00fe2ef803f931233fa01ccd010073098c01cc0050073344401cccdb007337dc01cccd30073003401cccfd0073064401cc01f0073149c01cc51f007306cc01cc51300730bc401cc1850073009401cc32700730aa401cc65f00730f7401cc4bd007314bc01cc5310073062c01cc18f007305f401cc4510073115401cc1530073342401ccb41007300e401fc605063100e667a803992ba00e6311803987de00e605780398aba00e602b8039890200e63a4803995e200e62a380398bca10ba012c527004b147c012c1b3004b3404012c65f004b))) (q (ReplayFast.packedGroup 6 0x3a404b4195832a340216dc3351a01003632b800c81cb039467a406580ca33da09ec2f502790b5655685e4828f0fbc0a342d385363402069c0d31a1d0aae15182aa859b0a8c26242cb90720cf2160c58d058324ec2ab400d84c60036289800c857f09e416e42bd99fe0af618082bd8bbe0b7215ac35f19f1099e27a8266854b00141fe428594ce0a161428d0685172edc219428589ce0422137d0eb04df43b4137c26f21c50a0e6878283a42e0a0e6078283a45611ca13fcaf106c909ee0dc8cf284ef081c13bc47f1a1109ce1398d0084eb0c842b6419b99ea066e36b819b92d2066a105c20b0a9d09c613885788333066413ac3310b1109c66d2857e84df4384137c63b091909b60d1826d8c7e099e89f80b6820704c4081425f85aa097e05b825fa27e095627a825585a609563179102849f10bc2c741998b0606660cc8588849307d4124c2a907f909161538cf4824733d4091c9770a9d034e2c580d39bc61632061c0c301a7030417f405199e6014609680518062014609480519a2601460288036817b16ac05ed10b017b13dc05ed141017b441c05ec4f5017b44fc05ec0d3017b440c05ec4ef017b44f405ec123017b02f4122d1a3048b4694122d19d048b0edc0524223a342088605891e8802f33cc00bc533002f005c28040e19d7e03860708ec081470afc051421b9f4a086e4498fa2816f450405bc0d3016f02ac05b42139546084e55681e48417370c2a542078c72081e1a38cf2816f468c05b41ff864211f20f8cf7303e317ec7b8414d8a9e05360a6841e83d73fd40f5cff703d717340f5c90119fd064679c819183223cda0beca6702f9074e28e861a839b210c0e6c849039b103c19541bb838a0bba0d1d1f103470ed427f41a1a192068650790c6833b28bc2ba416199fa058647c8588815b343c056cb8907b10236056808d99ea02364b4808d94e60236179808d8cd60236538808d94ce0236684808d8a2202366f2808d93420236644808d82c20236131808c833733d40cdc74303371fb42a740d7931a33fa056c66b015b0954056c2f3015b29cc056ca71015b299c056cd09015b0e7c056c511015b066c056c09b015b0f74056c263015b0f5c056c0ad01af08ec06bc04101ad066e179819b84aa066e533819b9a12066e1cf819b9312066e67f819b8bbe34420cbc091032f33cc0cbc8290569023604d808c83170cac2ab418788920fa20bec5111a11058668781619712058656083fc82bb141c22941518af605462bc81518a1a0ea2046c3e7011b08ec046c04101190536086814d84da2cea0a3c43b028f17241fe41458b6233d20a1c625028719942d6413f8c4a04fe33285be8277199409dc6250c15048e33282cc80d71744035c06b028d041603581058ba20efa011c0230581003e00781048227003c1e840d180d6034207ec06b054903be03580ef8ba20af2075c5d1048903a601183d281bb01ac2dd40d38cca0b9205ec62506b902ee2e88248816f189427e40b18c4a0bda055c6650a49029633282ca814717447b440978ba23daa00dc01b1f09025600d8f82811f045c047c1a303c9023630a857881170d04045c06119f1020e1f780839902020e189862080ff341c03fc9f50c8901de5338b4080eb343c03acaa900eb257403acc2d05d501ce13f831c80cb024c032c45107d1017621d805d980a190a029c32105fd013e2138045946201165148d14807f0ef42cd401d8182007605d8584801b0ea432a40059a0200166888005801a0016180800599fe0016002801d931633da006c005001b33dc006ccd3001b144c006cd01001b0bc4006cd11001b197c006c263001b0cfc006c191001b0074006c61b001b12dc006c3a7001b33fc006c00d007f026401fc03f008b37242aa403f800a00fe67b803f9a0200fe131803f85e200fe688803f8cbe00fe19f803f9a9e00fe3a18cf4801b0014006ccf7001b3404006c263001b0bc4006cd11001b197c006c33f001b353c006ccf5001b1d0c006cdf7001b0014006ccf7001b003401fccf9007f07d401fcd01007f098c01fccd3007f0bc401fcd11007f197c01fc33f007f064401fcd4f007f00fc022ccf3008b0074022c4b7008b33fc022c513008b336c022c40d008b341c022c655008b11b4022c98f07ad00fe67a803f8e8200fa00ecd11003b001400eccf7003b0074022c5df008b262c67f401d9a020076669801d85e20076688801d8cbe0076131801d867e00760c8801d801a007667c801d83ea0076002801d99ee0076289801d9bee007630f801d892a007600e8045931633fa01fc6c90a9d0076131801d9a22007632f801d85e20076289801d8b9e007600e803f8c3e00fe040803f99ee00fe6a7803f807e01164cf804585fa0116679804588da01161eb8045804e011604b8044803b105c00e403f9a2200fe32f803f8b9e00fe1f7803f8ade00fe17d803f864200fe2ae803f971200fe1ef803f9a1200fe21d803f8a2600fe178803f9a2200fe32f803f8c3e00fe040803f99ee00fe1d3803f9a9e00fe67a803f84c600fe17e803f8e8600fe679803f8a9e00fe4cf803f823200fe236803f90da00fe222803f807200fe490803f809e00fe2aa803f84f200fe4c5803f80a617f2006c005001b33dc006ccd3001b144c006cd01001b0bc4006cd11001b197c006c263001b37dc006ccdb001b) (q (ReplayFast.packedGroup 6 0xa7c07ac2ad01eb33d407ac6d701eb35f407ac1f501eb0e5c07ac0f5029b0534127c24f06432adc22e424f99ea093e48d824f981210da0a6ccf9029b33d40a6c6d7029b05ec0a6c08d029b0a8c0a6ccfd029b093c0a6c913029b246c0a6c73b029b1d3c0a6c357029b10dc0a6c2b5029b09cc0a6c8d7029b23b40a6c84b029b20fc0a6c33f029b19240a6c47d029b0534190c28b0c950536324814d9092053618f814d99ea053636b814d8896053655b814d829a0c865a183218fce0c860c683219a220c860f2832186020c860d3832195d60c860d2832183520c8668a83218b360c86228832181ee10e2127ccf9049f33d4127c6d7049f2adc22e40f5855203d667c80f5855a03d61cb80f5811a03d607a824f99ea093e36b824f853e093e67e824f83ea093e190824f83a6093e1cc824f8736093e256824e87370a8c1cdc44b06ad0e6667a839999f20e6604683998dae0e6655b8399829a0e663be8399895a093a190c2a9064333e4190cb8706430ab4190ccf506431b5c190c1f506430c841ccc8ed07330c541ccc91b06e733d41b9cab706e71fdc2a7432185520c86156832199ea0c861908373981210da190c39706430aa4190c2ad064333d4190c37306430e64190c09b06430a8c190c1bd06410e66154839999f20e6614f839999fa0e661cd8399855a0e6667a8399872e0e66046839981ea0e661b9839983ea0e661cc839d837a0e76414839d874633ca1ccccf9073320fc1ccc84b073334241ccc28b073324ac1ccc84307331d941ccc76307331d7c1ccc767073310dc1ccc92107332fcc1ccc74f07331df41ccc781073310bc1ccc04507330e741ccc17f073310e41ccc567073301dc1ccc9f30733069c1ccc67907330e64195439d85460e760c7839d88960d5a1cdc2ad073733d41cdc2a9073733e41cdc39707372e1c1cdc6d7073707d41cdc4ad0aad0e5e1548397855a0e5e67c8397833633da127ccf9049f1b5c127c437049f0ad4127c85d049d088e0558223814a088e8d1822283a706541ce40f5855203d615680f583ea03d607a81d399ea074e67c81d38dae074e48f81d3956e11720bdc19502f712bc20f40f5855a03d667a80f5853e03d667e80f581ea05ee0bd81d3885e074e0e9839795b234220e9c0f503a70c7c0e9c39b03a733dc0e9c2ef03a70fbc0e9cd7d03a737940e940f5855203d667c80f5855a03d61cd80f599ee03d604680f585de03d61cb80f587de03d614f80f599fa03d66be80f583ea03d66f280f581ea095e28e848681eb33dc07accf901eb20fc07ac84b01eb33d407acd0901eb0a2c07ac0f504af313c12bc257074b20ac1d2c1d7074b23b421b425799f2095e67a8257970e095e12b83a591da0e9648e831484af33e412bc32b04af33dc12bc0f504af212c12bc83f04af342412bc28b04af33d412bc37304af1d8c12bc3ef04af2e1c12bc1cd04af109c12bc56704af10e412bc9f104af0a1c12bcc1f04af165412bc257074b03dc1d2c3a5074f2fcc1d3c91d06290e9617783a587de0e962b983a58a260ef207accf901eb212c07ac83f01eb342407ac28b01eb33d407ac37301eb0bbc07ac93701eb24ac07ac76501eb1d8c07ac3ef01eb1b5c07ac4ad01eb10dc07ac27301eb23b407ac3a501eb075c07ac1cd01eb03d421441d79a12075e3b181d78392075e60b81d78ace075e21781d79462075e514843c81eb212c07ac83f01eb342407ac28b01eb210c07ac32b01eb073407ac1d701eb03d421c43a585de0e9667a83a587220e9619f83a58efa0e963c083a5831e10720ebc51303af10940ebc3bd0ae503d60e780f5979e03d60eb80f59a2203d668a80f5860203d607a859a873b063c1cec4af02990e6e154839b99f20e6e156819a873303dc2b94397855a0e5e67a839785520e5e67c8397970e0e5e36b839783ea0e5e48e855687230bbc1c8c33f071706541c5c4af0a9d0e1e5e78572833733d40cdcab703350df6207842286ef146c187437399f20dce5c3837391be0dce4108314867744e419dc329226d02b668380ad956a02b65c480ad800a02b64b580ad815a0cee1fe833b87de0cee335833b8a260cee30d833b86760dce0cd837399ee0dce688837386360dce0ca85f0867719ac19dc2630677353c19f424f925624820bacb89067505ae67e816b985a05ae0ba816b82d6093e4ae824e86ab33dc1aac0cf06a90d96868836589ea0d96878910686c3177c1b0c2e30c450d7e67b835f81960d7e17983e886bb0c1429442f79ba22482012c305004b009467e41b599fa06d60da82f686b706541adccdb06b729ac59c4359830a0d6655d8cf486a70c0468843479a1e0d1e002834795760ff201bc037068f348c01743418772344a19ec4ed067b0f0c19ec5130b090cd6289865482fb05f41f143318cd210c2194ca73078d0c8e04d83e682a30544191c3a90647363c2c0432184c60f9a18fc3a7063f115467b431d99ea0c76217854686332ce418cc17d0c850c5e18782408613438c184c63b21c10be6288848685b7145416dcc7f077906560ca82db85b633d217bcc2b05f10b96324833e845b19bc1f8418b99ea062e554818b8ece151a028ccf900a3108c028c57700a32edc028cbad00a31a6c0c540298052014202ec05d167102c6058822c8037006c7ce409780363e6a04ac0951f35008e011809681d3) (ReplayFast.packedGroup 6 0x25636b809599ee0256046809583a6025609c80959312025667f809482730ab409ccd7d02730aa409cccf9027333d409cc6d7027303d409cc023027307d409cc13902a333dc0a8c08d02a3074c0a8c151034306840d1c749034733cc0d1c2a303470e8c0d1c5130347188c0d1c5c7034716040d1c46d1a21068667a81a18e92068667981a199ee068615181a18342068e1d181a38a26068e0db81a38836068e0c881a381b60d720d0c2a3034326240d0ccff012906463a4819199e606461d181918e920646679819188da34420a8c1f502a30ab40a8c2a902a333e40a8ccf502a31b5c0a8ccf702a3008c0a8c08d02a3074c0a8c0f502a335f40a8c29f02a333f40a8c13902a312b40a8c2a302a305440c8ccff032323e40c8c989032324840c8c3ef0323098c0c8c5130323065c0c8c33f0323188c0c8c3d7032308ec0c8c0db032301040c8c461032316040c8c6331a210546154815199f20546156815199ea05460fa81518dae054667b815180460546046815183a605466be815082f7068c2394151854605461318151867e05461808d1082730a8c09cccf9027333d409cc6d70273268c09cc98d027333dc09cccff0273023409cc2630273074c04a40ef8c920cfa06acc810779025619f809586023442011c2a9004733e4011c2ad0047008c04ac19b19ed01de4c58cfe804703d4011c29f004733f4011c2ad004733d4011c44300470aa4011ccf900471b5c011d00f00473b64011cf89004735f4011c1f500470704011c0cf00471cec011c74300471d3c011c74900473c3c011ccf300473224011c2f300472adc011c19100470c54011c26300470244011c00500470dcc011d19d004701dc011c17b0047107c011c13900470194011c2e5004705b4011c7e700471fdc011c44f00471104011cd090047444c011c33f004707ac011ccfd004710fc011c095004703f4011c3cf0047008c06acf7f01ab3e5c06acfb701ab028c06acf7b01ab3e4c06acfb301ab0a5406ad00701ab407c06ac11301ab14dc06ad02701ab130c06ac2c901ab09dc06ad08901ab132406ad21901ab48ac06ac2d701ab344406ac46501ab33ac06ac30101ab0f0406ac47301ab33b406accff01ab413c06ac0d501df0584077c2c701df210c077c84b01df2124077c4db01df07cc077c55301df42fc077c21501df0684077c1e301df4364077c01701df04c4077c5a501df3bd4077c0ef02a304140a8c29302a30a440a8d00302a33ffc0a8d01b02a3405c0a8c4bf02a312ec0a8c4cd02a3132c0a8c22902a3087c0a8d0bb02a342e41364077855a01de67a8077838201de644807786e601de07a80778a2601de3a4807799e601de048807784c601de55b807785e601de3a780778e7601de14f807799fa01de6be80778ece01de3be8077864201de11b8077882601de20d8077838601de0a880779a1201de0bf807780ee08d613f82359a2208d61d482358b0208d62e0823589a208d611a856c86e70bcc1b9c18f06e7112c1ab4151855a054667a8151838205463a4815199e60546644815185e6054607a81518a2605461318151812205461908151846e05460e18151882605466be815185f205462e3815182a23442190c2ad064333d4190c74f06430a7c190ccfd064310bc190c77d06431d94190c76306431d9c190c2a9064333e4190c4ad06430bcc190c73b06430234190c6d7064307d4190c989064333fc190c32106e711441b9c39f06e7177c688432186e60c8667c83219a120c860bf832187160c861cb8321916a0c8646e8320872f34241cbc38b072f0dcc1cbc545072f01141cbc8bd08710e2e5d9838b916e0e2e5e0861086e733e41b9c84306e723442ad4321808a108a136c33b04db075c136d10b04db13dc136c4f904db435c136c3b504db47c4136c4ff04db09b4190c13f064313d4190d0e10643441c190c63b064343448784315a3160c5613f918c85c31ef467f424f8b3e15820e0c2630383093c0e0c1f503830ab40e0c2a9038333e40e0ccf503831b5c0e0c38b038303d40e0c29f038333f40e0cd7d03830704170c8f905c333fc170c2e1062b0cfc18ac3011a21075e86d81d7a1e6075e87a81d7a1c2075e31d90d483830c540e0ccf9038333f40e0ccf503831b5c0e0c38b038302340e0c2a303830cfc0e0cab7038311740e0c76303830c840e0c3ef038337940e0c91d03830dcc0e0cb230383144c0e0c6230383121c0e0c1c103af075c1cbc197072f0f5c1cbc23b072f01041cbc0db072f34441cbc63306bb11842c041d78546075e24381d79a12075e59181d799f2075e67e81d7917a075e45981d78846075e0e6860e838333e40e0c1c103af075c2ab4321895a248218accf9062b33d418ac6d7062b2adc2a7424f83ea093e156824f8552093e67c824f99ea093e36b824f8716093e07a824f9afa093e14f824f84c6093e67c824f99ea093e36b824f849e0c5655b845c849f33e4127c515049f0534127ccf5049f1b5c127ccfd049f093c18ac3ef062b321c18acc4f062b0bcc18ac373062b188c18ac33f062b0c8418ac31506bb155c1aec14106bb22c41aec8f306bb23dc1aec5b919d50c8628a832188760c862c083218c663442127ccf9049f1454127c14d049f2484127c2a3049f24ac127c931049f0cfc127c35d1a21053613181ba81eb0aa407accf901eb))))) (q (q (q (ReplayFast.packedGroup 6 0x85e1a7821799e6085e45e8217842e086e311821b8a0e086e28c821b83ce086e00a821b836e00ba10bc98d042f186410bccff042f0b6410bc237042f070c187421594d608560678215867e08561f48215863e085610a82178f1e085e5a1821784fe085e2af856e842b29ac10acb3d042b09fc10ac55f0add030e0618200840f3444103c215040f1664103c1e5040f0c3417d41c5967a07160c481c5834e07920dfc18f037f0d641ad41b184fe0bea021c0410087010c16e413f9a2204fe0ca813f94d604fe5a0813f86b604fe13f813f9a1e04fe2cb82fa816f0cec05bd0db016f435c05bd0f5016f442c05bc4f7016f000405bc0b7027f04fc0d8d13f03630c241b2419b8ca60e3a0b7cab507d504c687580e9867603a6884825e813b027467e40978702341a007c01b001f03a4007c097001f33fc007c00f0263086c7de40978036025e074820e803701cc00dc01b012f3dfc04bc131012f33f404bc09702df076c7c4413180e604c600d81319efe04c604b8113887e3e2a019c2770067341c019c207006700cc68440e99f6a044a04fc1bf013f06c404fccf9013f0cac15a4089846e022611d8089808202d2039c0e900af3ce402bc1951e6d00a62898028807b33d401ec1e5007b10bc01ecaa5083d00a6014803d99fe00f62ef8d1080670db4019c66119e500a600280299a1e00a614f802999fa00a6156802999ea00a6154802999f200a60fa802991f200a64c5802999ee00a60198029805200f6168803d847200f64c4803d924200f62e9803d84c608ea019ccf700671104019c09f006712b4019c9210067033c019c5d302c900a60148033800a00ce6878033853e00ce154803399fa00ce156803399ea00ce4c5803399ee00ce47c8033894a00ce0a880339a0e00ce0fa8033806600f64c4803d924200f63a4803d8ba600f6679803d80e600f6131803d80ae00f611b803d882600f60e1803d807a02266888089832a022600280899a1e0226683808981b602260f38089855a022667a80898e7602263a7808984fe02260198089853e0226154808999fa02263a4808984c602262e9808983ea022600680898c56022631880899bea022626b808999e60226067808999f202266018089981202262c280898a9202262b1808980c602263c98089909a02265a08089899e022618f8089811204c61b78131869204c60b28131806a04c601881e280e70014039cd0f00e70ab4039ccf500e71d24039ccf300e7098c20d405782a2015e6838057800a015e6878057855a015e67a805783ea015e14f805799fa015e47c80579316015e01980579242015e3a4805799e6015e15480579312015e2e9805799ee015e1318057846e015e20980578386015e01e80579a22015e1938057800a015e687805781b6015e67980578386015e0f380578b2e0daa01ecd0f007b036c01ec1e7007b135c01ec217007b1d2401eccf3007b174c01ec0cf007b33dc01eccfd007b23e401eccf9007b0c4c01ec357007b019401ec16d007b0cfc01ec2e5007b181401ec44f007b342401ec03d00af01bc02bc07300af003402bc59700af18cc02bc56100af101c02bc1e300af04c402bc03100af166c02bc89f00af17ac02bc8a500af185c02bc28b00af0a2402bc34f00af00d402bc06300af0de402bc2b500af21342674033800a00ce6878033855200ce67c8033829a33da014cd110053015c014c0050053343c014c4a500530544014cd070053177c014c5dd0053176c014ccff0053262c014c1bd00530aa4014ccf9005320a4014ccf300530dd4014c82100530a7c014ccfd00530ab4014ccf500531064014c1f5005333dc014c1c50053063c014c22d0053112c014c37300530244014c25300530984014c5bd00530fa4014c02900670324019c49d00672cdc019cb2d0067153c019c5470067018c019c76900670ffc019c36300670dbc019c03303cd015e00280579a1e015e14f805799fa015e156805799ea015e0fa80579a22015e2ef805799fe015e47c80579242015e4c5819a8053118c014c469005311ac014c1bd005320a4014c239005333cc014c22700530324014c057005305bc014c34b005300a420a41f39262151a0e0c43b03832e1428b41a3863e068e570825081af0d0c06b415183ea0546011815182a2068e67a81a3854e068a065ccf70197032c20541a39a1e068e67c81a39712068668781a1956a0a920a8c151034333fc0d0c0230343343c0d0c1f5034306840d1c1a3038333f40e0c29b038333e40e0cb89068d068e68781a391f2068e4c481a39242068e4c581a38e92068e67b81a399e6068e1a381a39712068e1f68cf88343246c0d0c151034333fc0d0c1a1034733e40d1c29b034733f40d1c98b034733dc0d1c8f90347008c0d1cd0f034707d40d1c2a70347098c0d1c2f70347068c0e0c43b03832e0c0e0c3ed0383144c0e0ccf3038316040e0c6cb03830e440e0c6331a21068e0fa81a380460d1a0d0c0230343343c0d0c1f503432e241a3419b86e633da0b7c44b02dd05462ef8d1082730fbc09ccc0f0c4502e60ca833e812b0cec04ac217012b02e404ac1e9012b431c04ac021012b435404ad10b012b43bc04ac4f7012b441c13340238552008e156802399f2008e0cd802384c6008e151802383ea008e1548023855a008e6be80238046025667c809599ea) (q (ReplayFast.packedGroup 6 0x2e141a340a3802a028e68080a3864e028e39d80a38e9e028e3a180a38e92028e67980a38122028e68880a3802a028e0b280a38bb6028e18980a3819e028e6df80a39a02028e18080a399fe028e4c480a3860a028e67e80a39b06028e0b180a39226028e48d80a394d6028e1f480a382da028e03280a3863e028e30280a38c0e028e051818d886e0636683818d827e0636192818d84760636209818d83ce06360c8818d8f1e06363c6818d8efa06365a1818d8c1a063623e818d831a07fe45281ff83ca07ae0d4859a8323179c0c8c3f503232afc10a4165802a05966808165864e059639d81658e9e05963a181658e9205966798165812205966888165802a059606781659b7e059668081658602059667f81659312059618281659b0605960b18165922605961f481658322059618f816594d605960b281eb8f1e07ae3be81eb968607ae23e81eb84fe09d20b2ca6b02cb05940f5c3f503d715b40f5c78103fd028e67e80a399fe028e68080a39226028e48d80a394d6028e6df80a38e9e028e39d80a39baa028e47680a3855a028e05181eb90c607ae41f81eb909607ae14581eb84de07ae3c781eb8efa07ae3f381eb968607ae23e81eb831a07ae0f281eb8f7a07ae57581eb834a07ae0d381ea84df33fc137c1c504df2cf4137c03d04df1ef4137caef04df2bac137c1a503d7166c0f5c43d03d703dc21140a39b7e028e2ab80a38efe0582019c03304dd015e02b80a2817b0cec05e41438066050e19d814282770cec09d406b83d601ae02b806b806601aa082c0570209087602b821c801700cc005427780661232136c0330541099e01984c884cb07ac132400f801e099e0f5853684c307ac130c00f0935097e0f58ffe84a700cc85c4251867644f200dc01b1f6901ce0398f808487006c7db423583d6400a113c1eb200d086e01990ba837700cc85f4131867644fa097c33b228100a60398f7e802b174c00ac0150053033c014c7430053112c014c3e90053063c6804015802a00a6014812f9a2204be6d4812f825e04c60ca8131867e04c61318d00825f343c097cabb025f336c097cdbf025f1cec097c5d9025f247c17540298052174a07ad0ef01eb4344017d10d026100a600a8029805e00a668880299a0200a632d8029923e00a2017c73b005f1d3c017c0cf005f1d0c017c02f01eb0fa407ac19501eb005407aca6b01eb1d2407ac16501eb340407ac4a501eb344407acda901eb33cc07ac0f5025f144c30d40f5866603d668880f58bbe03d667f80f59b5203d62de80f58c0603d64c480f58b3a03d62368236805f0054017c02f01eb340407acd7d01eb247c014402f863e00be535802f802a00be3a4802f99e600be6df802f8e9e00be39d802f819e00be688802f9b5200be2ed802f8c0a00be303802f88a200be097802f99fa00be680802f855200be07a802f99f200be683802f827e00be10d802f832a00be199802f837e00be59c802f967a00be0c4802f837600be55f802f8f2600be0f2802f856a00be04f802f834a00be425802f851600be2b3802f869e00be10a802f83ce00be0db802f848600be02c802e843734442f8412f853e340200ac0cf002b1d0c00ac015025f174c097cd01025f063c097c44b07d100562e98015825e005666d80159a1e005666b80159a2200563288015802a086e310821b8c3e086e2de821b8a9a0bfa09bcef5026f04dc17042158b2e085626b8560802b1d3c00ac73b002b033c00ac749002b04bc00accd7002b336c00acd0f002b340400ac0f5002b341c00ac31f002b113c00ac441002b085400accf3002b04fc00ac01504371e4c10dc2a9043736fc10dc91b0437302410dcc030ab104fe2c3813f89c604fe1a6813f8a3204fe0e183aa802b065400acd11002b194400aca6b002b33cc00acb41002b04fc00ac27f002b0bec00ac5bd002b166400ac623002b078c00ac507002b079c00ac1b7002b005401b4217975a085e5db821797fe085e5fc8538842b04bc10acd01042b336c10acd0f042b344410ac651042b098c19f420787de0a1a097cd01025f04bc103c18f040f112c1ab412f9a0204be6df812f8e7604be535812f825e081e68782079576081e1038215842a085e10b821b867e086e0ca821b837e086e275821b95c2086e175821b87de188210bcd0f042f359c10bccf9042f2e1410bc3fd042f15a41c942158cae3442103c12f040f343c103cabb040f29ac103cd01040f36fc103c74f040f1cec103c31f040f2d0c103cd11040f09fc103c657040f0bec103c91f082104be09785d282cb0c340b2c27f02cb07940b2caa5167504be680812f9afa04be07a812f9a0e04be535812f8e9204be679812f8e8604be3a7812f8e7604be067812f842a04be0ca812f840e04be10b812f82ca04be097821b8c3e144a097cae1025f2634097cb39025f33fc097cabf025f04bc10dc34b0741085e39d82178e9e085e3a182179b7e085e68082179afa085e1548217853e085e67e82179236085e10a8217832a085e688821794d6085e10382178666085e07a82179a0e085e67c82178e92085e6798217819e085e18f821788a2085e22782178882085e0a5821787ea085e59e82178312085e0f182178f26085e13f821783ca085e15a8217813e085e17d8217834a085e42582178b7a085e2cb82178516085e21182178ace) (ReplayFast.packedGroup 6 0x5600a80259a1200963a4802599e6009604980258546009668080258092009655d8025923e00966df80258e760096002802586d200961fe802588760096228802580ca009633580258a220096012806d832a01b6683806d89d601b60ba817c80cf1ef4033c5ff0205016615f8cfe8093063c0c340439a02010e3a4804399e6010e00a80439a12010e22880438a22010e01280438046341a01fc273067d00de0c28037811a00de36b81d2804b0cbc68440158e92005667980159b7e00563a180158e9e005639d8015819e005600a80259a02009617980258cd6009601b80259a1e009655d8025808600960ca8025809200963248025864a00966bc802599fa00966888025804a00fe180803f99fe00fe47c803f80b200fe1f6803f874600fe048803f8a2600fe002803f99f200fe236803f838600fe0b6803f832200fe20d803f8b4600fe20b803f8f7a00fe0a3803f80da00fe1ec803e80b3262467f40499a0201261798049808601260ca80498cd6012619f826280873404021c263008700dc021cd0f00873444021cabb00870054021cd01008719ac021c2f300871d24021ccf30087010c024c3270093012402cc3a300b30d5c02cc00500b311b402cc31b00b30cd468340499a02012602180499a2201261808049931233fa021c01500873404021c03700873444021c749008733cc021c04300932624024cd01009333fc024c73b00931d3c024c26f009300dc024cd0f00933444024c5df009319ac024cdbf0093247c024c0050093343c07b402d815e00b2021cd0f00870bcc021c3ed00870e8c021ccf9008706dc021c1c30087003405640379a0200de13180379a0200de13f8037864e00de680803784fe00de1078037802a00de335803785e600de3a4803799e600de06780379a2200de01180379a0e00de2738037806e010e4c48048806f139c01bcd11006f19ac01bc2f3006f33fc01bc5df006f09d401bc04d006f010c01bc149006f00dc02cc06700b3016415e42759a2209d613a8287850e189a13fc20f04ff340413fc2f306ad083e680820f84c6083e107827f9a0209fe4c4827f802a09fe3a4827f99e609fe1d1827f838609fe0db827f804609fe683827f801a3442107c27f041f3404107c327041f1d24107ccf3041f0054107cd01041f09fc107c14b041f008c107cd07041f139c10742878b0e0f6a107ccff041f19ac107c2f3041f3444107c5df041f0134107c2d9041f09d4107c339041f0644107c20f050f2684143c58706c109fe00a827f9a0209fe335827f85e609fe3a4827f99e609fe011827f9a0e09fe273827f84fe0a1e4c482878a260a1e0c88d1084ff340413fc2f304ff19ac13fccff04ff0cfc13fc3011a2109d668882758a1609d6281820e809b0b64026c04d07f109be680837284bf06dc12fc2050859094e048822881d309b4074d0f101d300cc074d10d01d1050e67e81438a6a0792074c00101d104de7798137828604de09b85fe83ff04dc0f24007800e079a024c5130321011e023804980920b720c8c091032306440ff422984ba0fda0e8c4ef04a1058623e816183a205820bdc17b08c9086e114821a84433e94110c5eb1f45050e77a814382063bca017c143005f09b4017c309005f43c4017421f8922097a107c0d9041f165c0f341ff88260f6a0dcc21f04a506c618781b183ce06c6282823a834f0acc0d3c491034f097c0d3d017034f12ec0d3c2c3034f08a40d3c21b034f02dc0d3c253034f087c0d3c4cb034f0aec0d3d04f034f0a5c0d3c20f033b117c1324037806e33ca0c8c1c3046d05fe20880d881ef104407bcabb01ef06c41a2401585460052058c26d016343c4058c0330163441c058c2550163440c058c131016313bc058c0ab01630944058d1a301630294058d1a100eb02c403ac3b50441005600a80759a020dca00ac075002b336c00acd01002b343c00ac01501ef344407bc30501ef246c07bc0f702ff1e340bfc2a902ff33f40bfcc0902ff300c2a440f780ea03de68080f799b603de68780f7855203de68080f7802a03de19380f78e9203de67980f780ea03de68080f7802a03de68880f7860203de67f80f7812203de48d80f7860a03de67e80f799b603de68780f79b7e03de3a180f78e9e03de39d80f7819e03de1f480f782da03de03280f7863e03de0bf80f7855a03de07b8191954a06463c98191961e06460f281918c1a06463de819198ea067207bcd0101ef344407bc30501ef33f407bc21701ef33e407bc30101ef33fc07bc8f901ef192407bca6b01ef36fc07bc74f01ef1cec07bcb4101ef063407bc7bd01ef2bac07bc1a501ef069c07bcaef01ef108c07bc59b01ef03dc0c8c19103731dfc0dccc030a91064667e819182c2064620f81918da610f20c6c305031b33f40c6c1e5031b10bc320417f981201d2051cad901472d0c051c1a5084501d648f8075922601d65358075802a01d63a4807599e601d66df80758e9e01d639d8075812201d6688807582c601d66808075860201d6182807599fe01d667e8075931201d6051807599f201d60dc807584b201d611e8075848201d628c8075831a01d66878075868e01d603a817f804a05fe55d817f96f205fe0bf8191968606460368191834e07aa0c6cd01031b0aa467c40a39b7e028e68080a3923e028e0b280a38552028a0b2cd0f02cb))) (q (ReplayFast.packedGroup 6 0x1b6648806d991e01b6644806d80da03a667980e99bca03a64c680e999fe03a615180e981d2074e0f681d39a22074e18081d384f2074e13881d3867e074e2c081d38046074e19481d3832a074e01e81d38a4e074e68381d3967a074e16d81d283db34040f6cd0f03db01b40f6ccf303db0bbc0f6cde503db008c0f6cd0703db06c40f6428d92a20a320d8c2a9036109e668782799a0209e615f81b199f206c641481b183ea06c614f81b1855a06c667e81b199ea06c600a81b18d9206c612081b1924206c6495829082fb33fc0bec1bd02fb06dc0bec92102fb09e40be406d9a1e01b6688806d931a01b667f806d854601b64d0806d85de01b603681b1812206c668081b184c606c617f81b183620bde33982f7894a0bde2cb82f685ff070c29e42f79a020bde4c682f799fe0bde18082f787520bfa01bc185006f00dc67a42ef934633da164cab5059109064ac82418d920ad2104cd090413444c120406180c2082608c8cf8831733d40c5c95d0315001e104800685d30ba425b427b865a33f20cdc2e90335091e8788247a1de091e18490d0807300e4123c70504f504ee085813ba1ae04ee877813ba21a04ee097813b83ca04ee18a813b8b8a04ee09d80b0828f051c30d41f1808a159a0edc1f103b7091c0edccfd03b7076c67c4131899604c610c8131837204c2085d0db0215032e67f80cb9316032a107c267041d018e364806380c633ca173c3ef05ed08e6225823885cb1d9c12f4243894e090e0c18192848317140584239863e08e6228823987e62cf2111c0d100150836289820d85ea186a0f9c3c5068106ce0d981f385ce08320d9c1b30481065e048819788f6065a0ddccf503772adc331413585ce04d60de8135905204d61a8824281d3139c074cd0701d31b5c074c01501d3065c074c4dd01d31344074c2e701d30c3c074c53b01d308e4074c273026902de0f9836880cb0374032c0fd00cb088c0ff400b8036002e80f800b8986002e163800b843a002e7d8800b85a2002e80d800b897e002e266800b8376002e007800b898e002e00580658436019686d80658b4a019607580659f2601967d68065843e019680b80658976019626580658372019686b8065816e019687a806581d201960108065843201960f8806484830b9c172409b85ce026e04d82418a1209060d9824085cb08dc172c50f04850b860db82e18386079a16ec2e7062d033617a80cd846e033628c80cc85ab342416ac69f05ab1afc16a424185ce090604d824184820b761bb823681af340406bc2ef01af098c06b42db81360b6e29d851685af340416bc33f05af0d0c16bc98d19fd035e68080d781ae0cfa16ac40f0ad5083e14a820e81ef03dc16a422f88ca0b52112ccf5044b2b0423c40b5845e02d611280b4800f001c2f542d585ae0b5633683ba80e73dec03942cf9a120b3e25382cf93fa064a15cc7b902850abe12f8b3885270c7c149cae10c3503d667e80f58c8e07a203ec07d01eb11bc07a426d863e09b62288422818f09ac063c22d018f186c063c31f018f0c6c063417b88820eca063cd07018f13b432140c5818e031606282fe806709b401940f782f6344201ec185007b33d401ec6c9007b256401ec195007b00f407bc74b01ed00f60c2803d99ea00f64ac803d8d9200f60ca803d830a00f6149803c809f3424027ca6b009d09de6838277a1c609de1b3827784ee1282113cd09044f29ac1be41d183a2089e15c822685271ce407b425188420aba0e0cb890383070468341d78a42075e68981d78a56075a121c30f0859089e16782508037006c113422b8486089a039c0731f3108760398f96805300a47cb40eb843a03aa0ddc22b0375089e24c8226846b0a4c11a42d1892e08d2028c0511a110b2620e831882fb05f467f403792d200da161c25d067909be1378cf4857f0aa46804215842a343a15ec73d06a906d60d681b485770bd41984119832a046215bc1950ffd0a461488cf4827b04f467b42a58eaa0b52150c31f08cd0a6e1f782da81eb341c07ad0e301eb0d9c07a41d78a46079a0b2cd0f02cb25dc0b240f799ea03de14880f78a9e03de557842e81773eb405dc2b301773e9405dc0bb01ef25f407b410ba1e6042e0eb90e281e3042c078ccf501e310240784123832a048e0c2812282d705ac2f6412f89ee04ba14ac4db0375082e1058cf485231174148cdc508050a1e7b982879ee20a1e42b848284ff197c688405580aa0dfa13ac19504eb06142a341ff9de607fe32781fe84df1f9c137c7630a8d09562db8c20800313e4000c00104ab18bc88542239d7e088e3b98ec0826309b4098c033026343c4098d1090263440c098c255026313bc098c1310447094411140f181e2049a12fcad904bf2b7c0f2420f8b52069a088c111041f1cfc28041d3834a109a0cec66b1a01061e34b81878d36129a0bec30f02fb079c0bec5e905b9019610e806482eb193c09b4057879e015a0b7cae106b5051e6d4861c81273afc049cec1012703c404940a381463422081c2f508b503de10e80f79dea0342070c16f1a1d02b618f80ad88962d0a049cebf01273b04049c6090127038423b408d88de0236001831480db024412f4065817601960ce82968093015c024c3cf00930adc024cf0f009318dc068404389ea04c2012c21d0175005602180159a1e005606780158e86) (q (ReplayFast.packedGroup 6 0x1fe827807fa04e01fe807807f931201fe7de807f99fa01fe4c5807f9e1e01fe02e807f8a2601fe166807f889e01fe687807f982601fe0ba807f81ba01fe02b807f80e601fe115807fa03e01fe261807f858e01fe14a807f87de01fe002807f982201fe90b807f801e01fe263807f84ce01fe116807fa33a01fe179807f85f201fe889807f9a1201fe311807f854201fe131807fa45601fe47c807f92fa01fe688807f9f4a01fe2ed807f8c6601fe046807f9f6201fe2c0807f866a01fe2be807f81ee01fe168807f9a0e01fe870807f865201fe80d807f956a01fe2d4807f968601fe25f807f853201fe266807f8b1201fe10d807f821601fe000807f80fe025667c809584a602561538095844a33ca03fd0e100ff341c03fc43b00ff065c03fc07f012b20fc04ac3d7012b33cc04ac09505c1048e3358d00817f008c680406f80de02fe2568d0080df02fc037c06f000902fe67c80bf9a0202fe1548d0e810f0654043c185010f082c042c01519e901be680806f99f201be0de806f99fa01be4a9806f9ba201be48d806f824a01be0378085832a02160c28085831e0216181808583160512037ccf900df048c037cd0100df2474037c05d00df0bcc037c26b00df0cfc037cd1100df01bc042c2bb010b18cc042c151010b02fc683406f99f201be680806f84d601be179806f99fe01be091806f867e01be48e806f824a01be67e806f9ba201be154806f9a2201be185806f92a601be1b4806f985a01be1f6806f99e601be41c806f837a01be222806f839601be2f5806f903e01be0f4806f849201be21d806f854e01be67a806f80de021606b808587ae021604280878646021e68480878a26021e48d808791f2021e00f8087854a021e0a1808782ee021e3af80878bda021e112808788ba021e68380878d9a021e043814984020526138814983be07ca0a1ccff0287050c0a4c25f029331d40a4c1eb16850516179814584d6051619181459a12051600f82ae824b2aec12241238cd63402089c9510227005417340d79ace03ba066d0d7048d021e092808799fa021e4a9808785ea021e67c808784b2021e09180879856021e0a28087837a021e08980878966021e22e8087800a021e1a3808784de021e04380cd8876033610080cd83c2033642b80cd819a035e06b8350828b06f40a2c515028b170c11b41238226048e67e812392a6048e48e82ea82270aa467c40d581aa049a07ec45107e503c60e1817c81af1a6406b40e999e603a668380e9869e0a0206bc6c505a903560788cf480fb09740d9407b80f601f2061c24119f102d655d81ee8083010405a40bf8cd20b0a033c7b900cd026e1f780d4809303f40244097854e025e156843480e70874039c11300e501b600a828c800f0844003406199f2018646f8061904214e200ac743002b005467b405d931a0176680805d99fe0176177805d9bca0176036805d868601760fa805d833a017602e806181360186668806181ae01860ca8061831e01860c2806186b201861998061866e01860b780618a9e018667a8061894a0186684806180c2025e04b80bf87fa02fe0b280bf887602fe67c80bf81d2030a04bc1f5012f0aa404bc5d5012f175c04bc023012f33e404bc097017f2e1405fc0bf0247014c63340d79a02035e15180d781ae048e13182d681af340413f409b931a026e67f809b9a02026e1a1809b8546026e131809b8136035e335833e813701b404dcd0101370bbc04dc98d013733fc04dc3430137334c04dc05d0137029c04dc0a1013707d404dcde50137061404dc337013733d404dc4a50137026c06bccf901af0aa40bf409b9a02026e177809b831e026e19b809b80da026e1ac809b830a026e0ca809b84c6026e669809b80ba026e0fa809b806e026e17e809b9a0e026e679809b89a6026e0d1809b8a2e026e59c809b8212342202ec19d00bb01b402ec2ef00bb268402ecd0100bb0a8c02ec14900bb017404dc2a9013735f404dc2ad013733e404dccf50137098c04dc1ed01370b5c04dccf301370d6404dc6c9024501760ce805d829201760fa805d80da0176177805d9bca01764c6805d99fe01764d0805d9a0201760e9805d81ae01760ca805d831e01760c2805d86b20176199805d866e01761ec805d80ba026e0b7809b82ca026e684809b813633e202ec06d00bb340402ec2a300bb0bbc02ec98d00bb33fc02eccd300bb07d402ec9a100bb143c02ec1ed00bb01740a2ccf3028b2b840a2c14504f3342413cc2db1a0d035e17780d79a02035e33580d683db024417f41d399ea074e68081d385de074e0c281d38cd6035a0cec2ef033b34040cec015033b06740e9ccf503a7061406b41499a0205261318149931a052667f814993420526187814983a6052617781499a0205261a181498546052616e814986220526252814985b205260a481ed8c260cfa0e9c1f503a726340e9ccff03a734040e9c34303a737940e9c2a303a706f40e9c92103a7016425240e9832a03a668080e985de03a60c280e980da03a61ac80e999ea03a64b780e9802a03a60de80e99bca03a649080e999a603a605b82ec80db3404036cd0f00db01b4074c2ad19e901b6687806d9a0201b603680e9853e33f2036cd0f00db01b4074c2df19f101b6177806d92a201b64d0806d8a2601b6680806d84c601b6687806d8cce) (ReplayFast.packedGroup 6 0x11617a804591f2011619f804582c601160da804584fa01162f580459a0201160fb8444807f003c01fccdb007f33f401fccff007f003c01fc007007f33e401fcb85007f018401fc06f007f017401fc123007f019401fc2f5007f254c01fc8f9007f01ec01fc133007f00fc022cd01008b1924022c1b5008b17ac022c103008b3424022c07f008b07a4022c09d008b0cac022c89d008b027c022c589008b29ac022c04500db113c036c44100db0204036c92100db01b4045c0cf011733d4045c08b01270ab4049c3fd01270384049c25101270354683408191da020667e808192a6020667f808191f202062c4808181be020618f808185ea0206622808187ea02060568081823a020668a808182b202066008051885609a2022c05d008b048c022c00f008b33f4022c953008b0bd4022ccf9008b2e14022ccff008b01bc022c007008b0194022c07b008b00fc022c061008b23e4022cd01008b1924022c1b5008b17ac022c103008b3424022c07f008b07a4022ca6b008b0cac022c8ed008b04cc022c04500a30fbc10640458c92011667e804599fe011647c80458b1201160378045801e011604f804581be0116684804585ea0116490804580da01164c58045819e011667a804587d201160458045855a011604c8045812201161fe804599e60116128804582f201160938045833201163b88045808a014656c805080ff019403fccf900ff2e1403fc06100ff040c03fcd0900ff0bd403fc07b00ff254c03fc8f900ff075403fc1dd00ff29ac03fc51300ff09a403fc09900ff10ac03fc26d00ff0a8403fc20d00ff248403fc5cf00ff0af403fc3fd00ff2a8c12f407b99f201ee5c2807b80c201ee29c807b83aa01ee452807b83b201ee081807b981a01ee5358d0880cb098c680406191220182003ccfd000f003c003c06f000f33fc003c00700b7340402dc2f300b7304402dc95300b723e402dc98900b7248402dc98b00b7033c02dc13d00b7342402dc2cb00b733cc02dc09100b7098c02dc5130475001e6088007801e001e5bc8007835a001e67e800792a6001e037800799fe001e47c800785ea001e003805b9a02016e490805b9316016e067805b802a016e09e805b99ea016e684805b8596016e5db805b99e6016e260805b8512016e048805b86be016e683805b869e016e0b6805b889e016e220805b80b6019601a8065806201960f18065871201961b18382801f3404007c1f5001f01fc007c91f001f144c007c07f001f0054007ccf5001f003c032c2ad1a1d003e131800f80fe003e00a800f99ea003e0078065854e33e2007ccfd001f10fc007c2f3001f048c007ccff001f03bc007c07f001f0054007cedb001f33d4007c0cf001f4224007c33f001f0ab4007c2a7001f2624007d00f001f485c007cf89001f3ef4007c98b001f3c3c007c13d001f3424007d113001f0254007c005001f003c032cfbd00cb33f4032ccff00cb23e4032c1b500cb0054032cedb00cb33d4032c05d00cb48ac032d04f00cb409c032c43b00cb2dfc032c28f00cb105c032cd1100cb0644032c22100cb4674032c63300cb18f4032ccf300cb187c032c0f700cb462c032c73f00cb1d54032c08100cb04dc032c06500f7024c03dc0570445003e827800fa04e003e014800f8456003e80f800f8986003e163800f852a003e007807b898e01ee133807ba42e01ee02e807ba45601ee67f807b99fa01ee202807b834201ee1fe807b985a01ee683807ba1c601ee556807b83fe01ee688807b81ee01ee19a807b8b5201ee032807b82f601ee31e807b8c6601ee02b807ba31601ee15d807b8c3e01ee7bd807ba33a01ee040807b9f2601ee049807b9f6601ee068807b85a201ee012807ba03601ee159807b897e01ee10f807b899a01ee107807ba02e01ee10d807b8b8a01ee25d807b821601ee0f2807b899601ee000807b800601ee0dc807b83c601ee86b807a812b017404ac2f3012b188c04ac151012b341c04ac335012b18cc688407f85e601fe091807f80de01fe67e807f99fe01fe47c807f83ea01fe131807f81de01fe19f807f924201fe02e807f8a2601fe131807f85e601fe1f7807f8c4601fe03f8095804602566838095866a02563198d1080ff403c03fc05d00ff0bcc03fccff00ff262403fc51300ff0fbc03fc62300ff026c03fc2cd00ff098c03fc98b00ff3c3c03fccfd00ff23e403fcd0f00ff485c03fcc1100ff304c03fc07f012b166c04ac095018f06d4063c5eb018f08ec063c197018f341c063c335018f18cc6884095a11202568278095a04e02567de809599fa025667f809580ba0256227809582ea025606e809580ae025603980958456025680f8095898602561638095852a02562898095800a02560078095898e02561338095845a02568ce809585e6025617c8095a22602566848095a4560256037809599f202567c58095824a02561298095854e025600f8095818e02561378095815a025667a80959db2025622180958fee0256068809581d602567c980959f6602561688095a036025625f8095899a025610d8095a1b602562d28095812a03ee3af80fb885e03ee3c180fb862a03ee2e280fb95d603ee11980fb81ee03ee0d380fb81f6050e1438024812b33f404ac8f9012b409c04ac161012b344404ac0f7012b088404ac08d001501fe67f807fa112)))) (q (q (ReplayFast.packedGroup 6 0x114010c0ef004323e4010c00b00430a9c010ccf9004306d4010c2ad00430184010cd09004329ac010c0970043262c010cc1300433044010c953004330b4010cc4500430084028c93b00a30b04028c0df00a3158c028c8ed00a3235c028c05100db07a4036c1fd00db046c036c25f00db0794036c03f00db112c036c0ad00db028c036c0f30cf100fe17a803f99fe00fe041803f8b3600fe3de803f835600fa028c2f500a333fc028c06500a3166c028c29900a3045c028c12100a3023c028c0ad00a30794028c40f00a31ef401fc42b02cd008602e8021824600861f7802199fa008667f8021800e00860308021a22600868448021a09e008681380219f4a008601f80219f7a008600d80219a1200868078021a03e00862618021858e008614a802185ea008602280219a0200860058021854e00867c4802199f2008621f8021805200867d8802185a2008680d8021897e0086266802184360086085802193160086787802198260086616802183fe008606e802180ae00867bd80219f2600867d68021843e008680b8021897600862658021837200860668021a21a00860978021a1ae00861568021845e008614180219a2200861308021898e00861338021a1b600862d2802181de0086608802192a6008647c80219d8200862c4802186560086010805180a201b676d806d81a201b6012806d88be01b6132806d852e01b610c806d806601b605e806d8a2601b6106806d845a01b6227806da33a01b604680b080a3001c028c05d00a333f4028ccff00a3048c028c00f00a30fbc028c2f500a33404028c04500a303bc028c8f900a3002c028c06100a3336c028c2a700a333e4028cc1100a30cac028c06500a3166c028c84900a3210c028c98b00a3304c028c95300a30454028c05100db05a4036c16d00db0c7c036c5e700db0264036c7f700db1f9c11340658a26026a005ccfd001733fc005c1230017001c005c2f500170114005c0ef001723e4005c00b00cb166c032c5130135002e67a800b80ba002e032800b8896002e007800b99b6002e2f3800b8fee002e67f800b9db2002e67e800b8886002e024800b8246002e003800b87de002e030800b9a12002e4c5800b9e1e002e609800b889e002e0ba800b81a2002e075800b92a6002e48f800b9576002e137800b81fa002e056800ba33a002e18f800ba112002e827800ba04e002e7d2800b807e002e7de800b8036002e807800ba03e002e261800b858e002e14a800b80e6002e7d8800b85a2002e80d800b897e002e266800b8436002e085800b85ea002e680800b808a002e077800b867e002e889800b9822002e47c800b9a22002e14c800b8352002e0c6800b811a002e23e800b8b12002e0b0800b88ba002e3db800b9886002e623800b845e002e071800b8506002e036800b8a2a002e5d6800b8516002e09c800b83b6002e195800b90a6002e319800b804a002e7c5800b9a2a002e2a9800ba3c6002e7ca800b8566002e22f800b801601ee0ad807ba21601ee10f807b84ca01ee296807ba19201ee097807ba02e01ee14b807ba1aa01ee25d813080db038c036c2f500db01b403dcd1500f7057c03dc15900f7303403dc42700f710ac03dc86300f7144c03dccf300f708a467c406d82ae01b60a08c0c80cb0174032c12300cb0fbc10640518f7a0ae2022c2631a0100fe4c48cfe800f33f4003c953000f01bc003ccff000f23e4003c03f000f001c022c921008b01fc04240078246001e17a8007807e001e0228007801e001e66d8006808b035c680400799fe001e67e8007801e001e0038045982601166888045808a01467c5805180ba0146091805187de014603080519a12014601f805180ca014617a8051a01e01460368051985a01466158051988601466238051988a01460ff8051845e0146141805181ba014648f80519316014603d8051a112014619f805192fa0146787805199ea014676c805194d6014602b8051888601460688051841a01468898051a09e0146813805199fe014613e80519f7a014611080518036014680f8051898601461638051852a014667e805180e601467d8805185a2014680d8051897e0146266805184360146085805181d601467c980519f5a014610f8051a02e014625d8051899601460dc8051819a01468868051825e014686b80519a0201462f580519a12014617a805192a6014647c8051863e01462258051889e01462f38051815a01468ce8051811a01463fb8051823e01460058051810201462178051831a01460b580518ae201460958051839e0146073805185160146606805182b20142040d04f010333fc040d027010333f4040caeb01030824040c21901030a5c040c2650103117c040c0250103076c040c8a1050d01b601f806d80f601b203fc2a71a0101ee1538d0080db33f4036ccff00db23e4036c00f00db33d4036c06d00f701ec03fc0fd00ff179c03fc44d015901ee02e807b824601ee1f7820c80db0174036cd0100db00fc036c2a900db048c036c00f00db001c036ccf500db0fbc036c20d00db33f4036c95300db33fc036c8f900db11f4036c75f00db160c036c0ed00db053c036c27b00db304c036c5e700db1134036c7f700db19e4036c0d300db22840fc4045808a3442030c2f504ad011601f804599fa011667f804582460116003804580ca) (q (ReplayFast.packedGroup 6 0x4e064801383c6004e0b680138802004e1708013842a3442007ccf3001f04fc007c091001f0bd4007c407001f362c007c0c9001f078c007c16d001f00ac007c129001f04b4007c401001f00c4007c1b7001f0b84007c035001f0dec007c371001f098c007c513001f004c007c01d001f1614007c04b03ad002e02e800b800e002e680800b8002002e687800b8552002e67c800b99ea002e00a800b801e002e091800b8006002e1f7800b80c2002e684800b94d6002e037800b99fa002e04f800b856a002e425800b9086002e424800b8516002e00580218a9200864768021804a0086010832a804b003c012c05d004b001c012cd01004b0004012cd0f004b0aa4012ccf9004b01bc012ccfd004b002c012c549004b23b4012c09f004b048c012c003004b0fbc012c061004b3424012c2b5004b212c012c28b004b2124012c843004b33d4012c015004b29ac012c1c9004b305c012c291004b1d7c012c763004b1d9c012c42f004b097c0f84021835e008667a80219a12008614880218ebe00863b180218ece0082005c05d0017001c005cd0100170004005cd0f00170aa4005ccfd001701bc005c00f0017027c005c1230017000c005c3ef00170184005cd09001733e4005c2b50017212c005c28b00172124005c843001733d4005c015001729ac005c43b00172dec005c6170017002c012c561004b0944012c45d004b082c012c75f004b1d8c012c767004b1fdc010c25f0043103c010c4270043159c010c183003703a400dc255040d002e001800b80ba002e091800b87de002e17a800b8016006e19f801b9a22006e31683ac8017098c68040078002001e6878007855a3402001c0010007343c001c06f000733f4001ccff000723e4001c92100073404001c01500070ab467a400182460006037800199fa000667f800192a6000600580018546000600180019a12000600080079a02001e13180ee800723e4001c3070007262c09e400199fa000667f800191f20006037800192a6000600580018002000e67a8003802a2482000ccfd000333fc000c8f9000301bc000c9530003002c000c2a30003001c000c00f00030c1c000ca6b00030004001c98b000701fc001cd01000704f4001ccf900072e14001c1b500072484001c01500070434001ccdb0007000c00dccf30037024400dc0cb00370fa400dc16d00370c7c00dc44f003700fc00dc0670037168400dc59b0037150400dc1c50037200c00dc11d00370adc00dc8ed0037041c2a4400399b6000e086800399f2000e5c28003855a000e2028003985a000e49d800384be000e15a8003830e000e347800383fa0a2a000ccfd000333fc000c8f90003254c000c22f00033444000c47d000330b4000c16100031624000cec10003003c000c00b0003001c000c06f00030114000cef50003166c000c05d0003002c000ccfd0003254c000cd010003003c000d22b00030ab4000d217000311cc000c03f0003002c000ccfd0003254c000c06f000333fc000c8f900033404000c9210003003c000c123000301fc000ccf900032e14000c43f00033e24000c98900030c1c000c98b000304f4000cf0f00033ef4000d0890003001c000cfa50003413c000d02700030004001c2ab00070fa4001c2bd000708c4001c1e50007016c001cc75065500068898001805200067d8800185a2000606e800180ae00067bd80019f2600067d68001843e000680e8001897e00062668001843600068078001a02e000625d8001899600060dc8001819a000600a80019db600060688001804a000622f800184ca000614b8001843200060198001a21200060218001803600068108001898600061638001852a00060858001a21a00060978001a1ae0006156800184c20006263800184ce000686d80018b4a000600080038896000e22780038882000e8ce8003811a000e66d80038342000e01780038156000e0108003a1c6000e1048003a346000e109800380ea000e0018051822201468d0805183c601460358051814a014613b81d0808b29ac022c953008b33fc022c8f9008b0c1c022c98b008b00fc022c38d008b05a4022c16d008b0c7c022c091008b33cc022c2cb008b01fc022ccf9008b20fc022c32b008b0a2c022c42b008b28bc022c1e5008b043c490403f82e200fe0b9803f9a0200fe66d803f8426008604b8021855a0ff2005c05d0017048c005c3ef001733f4005ccff001701bc005c00f0017001c005c06100173424005c2f50017304c005cc110017254c005c8f900173404005c045001703bc005c00b00430a9c010ca6b004333e4010c1b50043008401fc515007f085c01fcbad007f0a6c01fc61b007f03d401fc32b007f166c01fcc45007f162401fc2990159008602e802199fa008667f8021824600860078021800e00861f7802185ea008602280219a0200860058021854e008667c8021855a008603080219a1200865358021812e00860778021867e00864c5802198260086608802192a6008647c802199b60086010803f8b1a00fe1f2803f813a00fe23e803f954600fe032803f8b3600fe14c803f822e00fe090803f811e00fe0f2803f945e00fe01f80518f7601461368051870e014611c8051820210f2010c00f0043336c010c05d004333f4010ccff004301bc010c1230043001c010c3ef00430bd4010cd010043) (ReplayFast.packedGroup 6 0x5e00a801792a2005e0058017803a005e6848017801e005e6878017827e005e33380178c46005e00380178132005e11d80178826005e06d801783ce005e10a8d10802733fc009c001002733f4009c19500273404009c18500273b64009ccf50027110c009c0490027262c009cf0f00270174009c8f9002701bc009c01500272544009c00b00270a8c009c98900270074009cd090027003c009cd0f0027199c009c61b0027052c009cef300270344009c0eb00271104009c44f0027063c009c2930027188c009c28500274864009c07300273ef4009c22b00274224009d19d0027001c009c099002748ac009d04f0027021c009c27500270c0c009c26f00270094009cb4100271d9c009cd11002708bc009c5db002711cc009c021002733cc009c23d002733e4009cf890027006c009c43f002706ec009cf930027004c00bcd07002f438c00bcfb3002f08d400bc21f002f04fc00bc333002f08dc00bc413002f0b8400bc00d002f085400bc407002f078c00bc01700530414014c265005303fc014d02700530984014c4c70053099c014d11300533424014c015005333f4014c95100530264014c8f90053403c014c9210053407c014c4c300530b1c014c295005316a4014d01b0053405c014c4bf005312ec014c4cd0053132c014c21b005306e4014c29700530864014c13b0053060c014cc170053159c014c2b1005303e4014c15900530734014c4ab00533024014cbf5005326ec0fd40219a1e008617e8021855233e2003c001000f01bc003ccfd000f33fc003c8f9000f3404003c185000f33d4003c951000f0054003c00700170fbc49040078002001e00580079a02001e02e800799fa001e00e80079a12001e00780079a1e001e33380078042001e28980078c36001e311800782aa001e00380298552006e000801b9a1e006e333801b830a006e67a801b802a006e67e801b92a2006e0ca801b80de006e67c801b842e006e0dd801b9a0e006e131801b87ae006e32a801b803600a617e802988e2344200dcd0f003733f400dc0010037061400dccf50037254400dc1950037005400dc1bb0037341c00dc4e70037199c00dc2510037158400dc6291a21001e000800780ba001e67f80078016001e680800799fa001e00e80079a12001e00780079a1e001e33380078a26001e30d800782aa001e14980078c46001e1428007830a001e67a8007802a001e4a88007832a001e037800791f2001e1368007894e001e014800799f2001e0dd8007800e006e557801b8056006e148801b8d92006e490801b8392006a015c00100570614015ccf500572abc015c251005733f4015c95100570654015c015005733e4015c1bb0057341c015cd0f0057199c015c06f005733fc015c8f900571e24015c42f005728bc015c02b005f0724490402b99f200ae67e802b894600ae195802b84e600ae15a802b8aae00ae32a802b887600ae2b0802b8c523442003c185000f33d4003c951000f0654003c18f000f0054003c275000f0c0c003c007032500a66848029831e00a61498029830a00a667a8029802a00a64a88029832a00a611e8029816a00a6679802984ea00a618182ce800f0614003ccf5000f0054003c951000f2abc003c0071241008600580218a260082012c185004b33d4012c015004b2544012c18f004b0654012c275004b0c0c012c2e5167100866808021803a00866848021800200860c7802180ba008667e8021801e00866878021850a00863338021830a008667a8021832a008630d80218c4600861498021967200860c48021967a00861288021895e008605a80219a0e008667c8021804200960bb8025807a009667980259a2200966878025827e009633380258bb6009610a802583ce009619984128043343c010c00100430614010ccf5004302d4010c4af0043341c010caaf00430944010c15500433424010c285004333f4010c06f00430794010c1a500433444010c26d004315dc010c1c70043343c010c66700430854010c5db004333e4010c2630043139c010c3d700431584010c2e1004318a4010ccf300431604010c0c300432eb4195400f830a003e67a800f802a003e4a8800f831e003e0ca800f86b2003e0c5800f800a003e181800f84be003e59c800f86b6003e2fc800f8652003e084800f9a0e003e335800f841a003e289800f84c6003a00ec05d003b114400ec51d003b051c68840079a12001e0c2800799ea001e00a800792a2001e0ca800784ea001e181800785ca001a001c0030639003e26f800f82aa0222005c98919fd001e0c2800799ea001e00a800792a2001e0c78007832a001e13a80078606090a001cb390007067c59d400183ea000600080039a1e000e05f80039a0e000e68080038002000e68780038046000e003800399ea000e00580038006003e02e800f9a02003e000800f9a1e003e154800f99f2003e364800f99e6003e67f800f9312003e091800f87de003e17a800f801e0076283801d8c46007606d801d84c6106a007c05d001f048c007c3ef001f33fc007cd01001f0004007cd0f001f0aa4007ccf9001f2624007c6c9001f018c007c98b001d004e02480139ef6004e7c980ba801f33cc007c091001f0bd4007cd0f001f0834007c44f001f1104007c00f0027004c00ec3d7003b139c00ec24f05c1004e67980138122))) (q (ReplayFast.packedGroup 6 0xe1eb800385e2000e289800385a6000e11f800399fa000e00c80038036000e48e800399fe000e0cd800385d2000e0088003840a000e10180038006001e01380078912001e2498007891e001e0c08007800e0026054800985d6002656080099a0e002627680098bc600262978009875200266898009815e0152000cd11000333e4000c0130003005c000c05d0003343c000ccf5000325bc000c01500033404000c66b000309ac000c2f10003144c000c2d3000333f4000c18b0003008c000ccff00030c04000c19b00030ba4000c5df00030044000c02f00030c7c000c00b00030fec000c00f0003096c000c00300031224000c4930003111c000c007000302a4000cd0900030bac000c00900032acc000c0290001005e67c801780fe005e00b8cf4802733e4009c2a91a0100360068d0080233404008c2e3075d001e0038011864e004667f801180d21202001c00500070964001c2a900070bc4001c1f500070a9c001ccf500070054001c01700072aec001c05f0007004c001c0030023001c008c4b500230d1c008c411002302dc008ccff00233444008c353002310ec008c05d00232484008c65700230cfc008c1bd00230bec008c05300230314008c201002300ec008c079002301c4008c0c10023011c008c15d0023079c008c61f0023188c008c237002308fc008c0af00230c7c008c0190023009c008cb3900230b24008cd1300230ca4008c0110709000e00280038026000e153800399ea000e55d8003802e000e00a800383ea000e178800387de000e60780039826000e001801f9a22007e00f802b8cae00aa009c0070499000600980008063098c680402f87de00be60782e8805b17cc680402b87c23422003c98b000d00a62fb8006804b01dc00340239316001a010cae3000d007612580068037262c00340178fda001a009cdc1000d003e4cf8006800300042aa40098072001e67b80019a22000668080018002001e0068d0e8003194c000c001000f33e4003c01b000f1144003cd09000f112c003c009000f181c003c31f000f177c003ccff000f0a8c003c989000f3404003c007001f17c4007c263001f0014007c195001f0554007c1bf001f0d64007c037001f2ce4007c643001f0f5c007c23b001f341c007c329001f137c0204001801200062ef800180020b4a004c009001f001c680400983ea00266808009802e00260c2800999ea002600a8009832a002602e80098ca6002600e80099a1200261518009801e002667c800985a6002616f800984d6002667e8009800200266878009831600261ac80098606002612f8009837e002628980098c46002630f80098012004e0aa80138296004e03e801387f6044a007cd01001f003c009c00d1a1d003e680800f802e003e0ca800f830a003e009800f9a0e003e02e800f8ca6003e00d800f8296003e0a9800f82aa003e18f800f895a003e67a800f802a003e00e800f9a12003e151800f86b2003e0df800f8232003e17e800f8042003e011800f8a26003e311800f8caa003e0078025809a0ea2011cd0104c5008602e80218546008628580218c460086059802c803b017400ec2a3003b11441ca401b8546006e00d801d9a1e00760068d008037144c00dc05d0037187c00dc01b003b33fc00ec5df1a21006e02e801b8c3e006e00d801d9a0200760c2801d803a00860008021858a0086131833e803b006c00ec29d1a01006e02e801b8c36006e4b5801b99ea006e00a801b9a02006e256800f9bbe002a006c29f001b0034007ccff001f0004007c98b19ed0036688800d801a003e02e82e8801b161c006cd11001b177c006c301001b0b8c006c2ad001b33d4006c015001b07d4006c00f001b0c3c006c00d00370b9c00dc98900b100362c3800d9a220036156800d99ea003600a800d8552003667c800d80460036683800d853e003667e800d83ea003600d800d99ee003600e800d801a00862898021829a008612d800a803b0a7c00eccfd003b0aa400eccf9003b0ab400ec01b003b33dc00eccf5003b161c00ecd11003b003c00ec30f003b07d400ec015003b0fbc00ec1b1003b33cc00ec01d004323e4010c135001500761f7801d86020076171801d81e2111200dc5870037344400dc3010037003c00dc30f0037177c00dc1f500370ab400dccf50037005400dc2e30037262c00dc0590037002c00dc1bd0889005e680801785e217c2009ccf500270054009c9690375003e688800f8b2e003e32d800f8026003e0078cfe80273444009c5970027196c009c013002f0a7c00bc00f0001004e4c58cf6801f3444007c0a7001f0284007c301001f177c06c4007860a001e18080018a26000667e800199fe00060008007832a001e680800780ba001e15180079312001e47c800780de001e0c2800799ea001e00a800792a2001e0058007803a001e6848007801e001e68780078cce001e00380138c46004e14980138026005e1288017895e005e05a80179a0e005e67c8017802e006e679801b81ca006e37e801b8d92006e01e801b8806006e3b1801b80360086131802189ce008632a80218ac200863148d10803733e400dc6c90037342400dc0c30037027c00dc84b0037210c00dc28b009d005e680801784c6005e02e801799fa005e000801799fe005e15180179a02005e47c801780de005e0c2801799ea) (q (ReplayFast.packedGroup 2 0x1e0e080079a12001e01080078952001e00e80b880073404001cd0f000719ac001c03100070bc4001cabb000733d4001c02d00070c04001c01b19fd000667c80019a02000615380019a020006335800180260006687800199f20006135800199ea00064b7800180ba000668880018002000e0de8003801e) (ReplayFast.packedGroup 1 0x34000c00100073444001cd0f0007000c002c02f0049000e68080038006001668780058a260016335800592d600160188005800a001e178800787fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000000200000001202000000000000020020000000000000210200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000200000001202000000000000020020000000000000210200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000000200000001202000000000000020020000000000000210200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 57, 113, 125, 181, 189, 192, 225, 254] 0x4000000200000001202000000000000020020000000000000210200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 96 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 127 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
